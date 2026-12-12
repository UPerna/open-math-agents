#!/usr/bin/env bash
# Run from a compatible Lean environment. Does not install or download anything.
set -euo pipefail
base=$(cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir -p "$build/HSBridge" "$build/FormalConjecturesForMathlib/Geometry/Manifold"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean --version | grep -F 'version 4.35.0-rc3'
check() {
  local name=$1
  lean -j "${HS_BRIDGE_THREADS:-2}" --root="$base" -o "$build/HSBridge/$name.olean" "$base/HSBridge/$name.lean"
}
for mod in InvariantHull EffectiveQuotient Smoke ManifoldNeighborhoods Newman ChartSmallTorsion ChartControl CompactElimination CompactAction NoSmallSubgroups; do
  check "$mod"
done
if [[ "${1:-}" == "--bridge-only" ]]; then exit 0; fi
lean -j "${HS_BRIDGE_THREADS:-2}" --root="$base" \
  -o "$build/FormalConjecturesForMathlib/Geometry/Manifold/LieGroupPresentation.olean" \
  "$base/FormalConjecturesForMathlib/Geometry/Manifold/LieGroupPresentation.lean"
check GeneralAssembly
check Audit
if [[ "${1:-}" == '--full' ]]; then
  check AnalyticNSS
  check VerifiedInputs
  check DeskTarget
fi
