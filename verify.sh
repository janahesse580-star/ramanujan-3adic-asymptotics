#!/usr/bin/env bash
# Run from a checkout with the requested dependencies available.
set -euo pipefail
cd "$(dirname "$0")"
if [ "${1:-}" != "--prepared" ]; then
  exec lake env bash ./verify.sh --prepared
fi
root="$PWD"
# Lake may give paths relative to the checkout. Keep them valid after cd.
IFS=: read -r -a search_dirs <<< "${LEAN_PATH:-}"
LEAN_PATH=""
for dir in "${search_dirs[@]}"; do
  [[ -n "$dir" ]] || continue
  if [[ "$dir" != /* ]]; then dir="$root/$dir"; fi
  LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$dir"
done
lean_bin="$(lean --print-prefix)/bin/lean"
"$lean_bin" --version
"$lean_bin" --version | grep -F 'version 4.19.0,' >/dev/null
fresh="$(mktemp -d)"
trap 'rm -rf -- "$fresh"' EXIT
mkdir -p "$fresh/Ramanujan"
cp Ramanujan/*.lean "$fresh/Ramanujan/"
cp Ramanujan.lean Audit.lean Replay.lean "$fresh/"
cd "$fresh"
export LEAN_PATH="$fresh:${LEAN_PATH:-}"
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|sorryAx|axiom|native_decide|unsafe|partial)([^[:alnum:]_]|$)' Ramanujan/*.lean Ramanujan.lean; then
  echo 'Unexpected keyword in proof sources.' >&2
  exit 1
fi
printf 'Source check passed. Starting with an empty project olean directory.\n'
for module in Roots Family Model Kernel Embedding Seed Interpolation Jet Flow Order QSum Arithmetic \
  Approx Balance Point SqrtError Fifth Diagonal IntApprox RawMoments Moment Taylor Transfer Bridge \
  TimeDefs TimeCalc TimeUnique ExpFormal ExpEstimate Original Transport Normalize Decay \
  EtaTail ThetaTail TinyCalc ShiftDecay Inputs WatsonDefs Alternating Euler Lattice Watson \
  Explicit LinearTerm PentStep Pentagonal EtaRegroup Gauss GaussPair GaussFive Eta \
  RogersDefs RogersStep RogersLimit RogersSpecial ThetaEnd Identities Reduction; do
  file="Ramanujan/$module"
  "$lean_bin" -DwarningAsError=true -o "$file.olean" "$file.lean"
  printf 'Compiled %s.lean\n' "$file"
done
for src in Ramanujan/*.lean; do
  if [[ ! -f "${src%.lean}.olean" ]]; then
    printf 'Missing compiled module %s.\n' "$src" >&2
    exit 1
  fi
done
"$lean_bin" -DwarningAsError=true -o Ramanujan.olean Ramanujan.lean
printf 'Compiled Ramanujan.lean\n'
"$lean_bin" -DwarningAsError=true Audit.lean
"$lean_bin" --run Replay.lean | tee replay.log
source_list=(Ramanujan/*.lean Ramanujan.lean)
grep -F "PASS: ${#source_list[@]} project modules," replay.log >/dev/null
printf 'PASS: build, axiom audit and project replay.\n'
