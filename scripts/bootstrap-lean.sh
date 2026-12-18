#!/usr/bin/env bash
set -euo pipefail
project_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$project_root"
command -v elan >/dev/null 2>&1 || { echo "error: elan is required" >&2; exit 1; }
toolchain=$(tr -d '[:space:]' < lean-toolchain)
elan toolchain list | grep -Fxq "$toolchain" || elan toolchain install "$toolchain"
elan run "$toolchain" lake exe cache get
