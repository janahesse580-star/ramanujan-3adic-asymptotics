#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 || ! -d "$1/.lake/build/lib/lean/Mathlib" ]]; then
  printf 'Usage: bash verify-local.sh /path/to/built/mathlib4\n' >&2
  exit 1
fi
mathlib_root="$(cd "$1" && pwd -P)"
cd "$(dirname "$0")"
export LEAN_PATH="$mathlib_root/.lake/build/lib/lean"
for dep in "$mathlib_root"/.lake/packages/*; do
  if [[ -d "$dep/.lake/build/lib/lean" ]]; then
    LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
  fi
done
exec bash ./verify.sh --prepared
