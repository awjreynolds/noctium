#!/usr/bin/env bash
# Source this file to use Noctium's local toolchains and build caches. Worktrees
# share the Lake cache and the toolchains. Each checkout has its own Cargo target.

if [[ -n ${ZSH_VERSION:-} ]]; then
  _noctium_env_source=${(%):-%x}
else
  _noctium_env_source=${BASH_SOURCE[0]:-$0}
fi
_noctium_env_script_dir=$(cd "$(dirname "$_noctium_env_source")" && pwd)
_noctium_env_local_root=$(cd "$_noctium_env_script_dir/.." && pwd)

if [[ -z ${NOCTIUM_CHECKOUT:-} ]]; then
  _noctium_env_common_git_dir=$(
    git -C "$_noctium_env_local_root" rev-parse --path-format=absolute --git-common-dir 2>/dev/null ||
      git -C "$_noctium_env_local_root" rev-parse --git-common-dir 2>/dev/null || true
  )
  if [[ -n $_noctium_env_common_git_dir ]]; then
    case $_noctium_env_common_git_dir in
      /*) ;;
      *) _noctium_env_common_git_dir="$_noctium_env_local_root/$_noctium_env_common_git_dir" ;;
    esac
    if [[ -d "$_noctium_env_common_git_dir" && -f "$_noctium_env_common_git_dir/../runtime/Cargo.toml" ]]; then
      NOCTIUM_CHECKOUT=$(cd "$_noctium_env_common_git_dir/.." && pwd)
    fi
  fi
  NOCTIUM_CHECKOUT=${NOCTIUM_CHECKOUT:-$_noctium_env_local_root}
fi
export NOCTIUM_CHECKOUT

# shellcheck source=scripts/cargo-target.sh
source "$_noctium_env_script_dir/cargo-target.sh" "$_noctium_env_local_root"
# Standalone tool and experiment manifests do not inherit runtime/Cargo.toml.
# Keep dependency reuse without per-workspace incremental graphs and symbols.
export CARGO_INCREMENTAL=${CARGO_INCREMENTAL:-0}
export CARGO_PROFILE_DEV_DEBUG=${CARGO_PROFILE_DEV_DEBUG:-0}
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$NOCTIUM_CHECKOUT/.lake/artifact-cache}
export LAKE_ARTIFACT_CACHE=${LAKE_ARTIFACT_CACHE:-true}
export LAKE_RESTORE_ARTIFACTS=${LAKE_RESTORE_ARTIFACTS:-true}

if [[ -z ${CARGO_HOME:-} && -x $NOCTIUM_CHECKOUT/build/toolchains/cargo/bin/cargo ]]; then
  CARGO_HOME=$NOCTIUM_CHECKOUT/build/toolchains/cargo
fi
if [[ -z ${RUSTUP_HOME:-} ]]; then
  _noctium_env_toolchain=$(find "$NOCTIUM_CHECKOUT/build/toolchains/rustup/toolchains" \
    -type d -name '1.100.0-*' -prune -print -quit 2>/dev/null || true)
  if [[ -n $_noctium_env_toolchain ]]; then
    RUSTUP_HOME=$NOCTIUM_CHECKOUT/build/toolchains/rustup
  fi
fi
if [[ -n ${CARGO_HOME:-} && -x $CARGO_HOME/bin/cargo ]]; then
  case :$PATH: in
    *:$CARGO_HOME/bin:*) ;;
    *) PATH=$CARGO_HOME/bin:$PATH ;;
  esac
fi
export CARGO_HOME RUSTUP_HOME PATH

unset _noctium_env_source _noctium_env_script_dir _noctium_env_local_root
unset _noctium_env_common_git_dir _noctium_env_toolchain
