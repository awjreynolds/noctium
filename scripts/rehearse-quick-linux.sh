#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
logs=$1
mkdir -p "$logs" build/experiments
work=$(mktemp -d "$PWD/build/experiments/quick-linux.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
git archive HEAD scripts/code_rules/{pyproject.toml,uv.lock} scripts/preview/package{,-lock}.json sdk/typescript/package{,-lock}.json | tar -xf - -C "$work"
docker build --iidfile "$work/image" -f - "$work" <<'DOCKERFILE'
FROM rust:1.100.0-bookworm AS rust
FROM node:24.14.1-bookworm-slim AS node
FROM ubuntu:24.04
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends bash build-essential ca-certificates curl git jq python3 python3-venv ruby zsh && rm -rf /var/lib/apt/lists/*
COPY --from=rust /usr/local/rustup /usr/local/rustup
COPY --from=rust /usr/local/cargo/bin /usr/local/cargo/bin
COPY --from=node /usr/local/ /usr/local/
ENV RUSTUP_HOME=/usr/local/rustup CARGO_HOME=/usr/local/cargo PATH=/usr/local/cargo/bin:/opt/tools/bin:$PATH
RUN python3 -m venv /opt/tools && /opt/tools/bin/pip install uv==0.14.0 && rustup default 1.100.0 && node -v && npm -v
COPY scripts/code_rules/pyproject.toml scripts/code_rules/uv.lock /deps/rules/
COPY scripts/preview/package*.json /deps/preview/
COPY sdk/typescript/package*.json /deps/typescript/
RUN uv tool run --from uv==0.14.0 uv --version && uv sync --project /deps/rules --locked --python 3.12 && rm -rf /deps/rules/.venv
RUN for dir in preview typescript; do npm ci --prefix /deps/$dir --ignore-scripts --no-audit --no-fund || exit 1; rm -rf /deps/$dir/node_modules; done
RUN mkdir /work && chown ubuntu /work && cp -a /root/.cache /root/.npm /home/ubuntu/ && chown -R ubuntu /home/ubuntu/.cache /home/ubuntu/.npm
ENV HOME=/home/ubuntu
USER ubuntu
WORKDIR /work
DOCKERFILE
git bundle create "$work/source.bundle" HEAD refs/remotes/origin/main
docker run --rm --network none --mount "type=bind,src=$work/source.bundle,dst=/source.bundle,readonly" \
  --mount "type=bind,src=$logs,dst=/logs" \
  -e GIT_AUTHOR_NAME=Rehearsal -e GIT_COMMITTER_NAME=Rehearsal \
  -e GIT_AUTHOR_EMAIL=local@example.invalid -e GIT_COMMITTER_EMAIL=local@example.invalid \
  "$(cat "$work/image")" bash -euc '
    git clone -q /source.bundle /work/source
    git -C /work/source fetch -q /source.bundle refs/remotes/origin/main:refs/remotes/origin/main
    cd /work/source
    python3 -B scripts/rehearse-quick.py --full /logs
  '
