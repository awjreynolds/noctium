"""Interrupt an owned Chrome process and recover from its disposable profile."""

import queue
import re
import secrets
import signal
import subprocess

REPORT_TIMEOUT = 160
EXIT_TIMEOUT = 5


def launch(chrome, origin, profile, phase, run_id):
    url = f"{origin}/browser-process.html?phase={phase}&runId={run_id}"
    return subprocess.Popen(
        [chrome, "--headless", "--no-first-run", "--disable-background-networking",
         f"--user-data-dir={profile}", url],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        start_new_session=True,
    )


class ReportError(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise ReportError(reason)


def receive(process, results, phase):
    require(process.poll() is None, "exited before report")
    try:
        reported_phase, report = results.get(timeout=REPORT_TIMEOUT)
    except queue.Empty:
        raise ReportError("timeout") from None
    require(reported_phase == phase, "phase")
    require(isinstance(report, dict), "report object")
    require(process.poll() is None, "exited after report")
    return report


def stop(process):
    try:
        if process is None or process.poll() is not None:
            return
        process.terminate()
        try:
            process.wait(timeout=EXIT_TIMEOUT)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait(timeout=EXIT_TIMEOUT)
    except Exception:
        raise RuntimeError("browser process cleanup failed") from None


def drive(chrome, origin, profile, results, transition):
    """Require the server to advance phase only after the writer is killed and reaped."""
    writer = recovered = None
    stage = "browser writer launch failed"
    try:
        run_id = secrets.token_hex(16)
        writer = launch(chrome, origin, profile, "write", run_id)

        stage = "browser writer report rejected"
        marker = receive(writer, results, "write")
        transaction_id = marker.get("transactionId")
        require(marker.keys() == {"stage", "transactionId"}, "marker fields")
        require(marker["stage"] == "durableUncertain", "marker stage")
        require(isinstance(transaction_id, str) and re.fullmatch(r"[0-9a-f]{64}", transaction_id), "transaction id")

        stage = "browser writer kill failed"
        writer_pid = writer.pid
        writer.kill()
        if writer.wait(timeout=EXIT_TIMEOUT) != -signal.SIGKILL:
            raise ValueError
        writer = None

        stage = "browser server phase transition failed"
        transition()

        stage = "browser recovery launch failed"
        recovered = launch(chrome, origin, profile, "recover", run_id)
        if recovered.pid == writer_pid or recovered.poll() is not None:
            raise ValueError

        stage = "browser recovery report rejected"
        report = receive(recovered, results, "recover")
        for flag in ("passed", "workerRestarted", "writerLockAvailableOnRestart"):
            require(report.get(flag) is True, flag)
        finality = report.get("finality")
        require(type(finality) is dict and type(finality.get("call")) is dict, "call receipt")
        require(finality["call"].get("transactionId") == transaction_id, "call transaction")
        return {**report, "browserMainProcessKilled": True, "freshBrowserProcess": True}
    except ReportError as error:
        raise RuntimeError(f"{stage}: {error}") from None
    except Exception:
        raise RuntimeError(stage) from None
    finally:
        try:
            stop(recovered)
        finally:
            stop(writer)
