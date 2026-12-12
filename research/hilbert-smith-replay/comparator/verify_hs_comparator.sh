#!/usr/bin/env bash
# Replay the exact unrestricted theorem from the public Hilbert–Smith source tree.
# Usage: bash verify_hs_comparator.sh REPLAY_SOURCE_DIR CLEAN_HS_PROOF [OUTPUT_PARENT]
# Requires Lean 4.35.0-rc3, Linux bubblewrap and a completed "lake build FCSolution".
set -euo pipefail
umask 077
if (( $# < 2 || $# > 3 )); then
  echo "Usage: $0 REPLAY_SOURCE_DIR CLEAN_HS_PROOF [OUTPUT_PARENT]" >&2
  exit 2
fi
kit=$(realpath -- "$1")
repo=$(realpath -- "$2")
parent=$(realpath -- "${3:-$PWD}")
work=$(mktemp -d -- "$parent/hs-comparator.XXXXXXXX")
echo "Replay evidence: $work"
exec > >(tee "$work/run.log") 2>&1
trap 'rc=$?; echo "REPLAY_EXIT=$rc"' EXIT
(cd "$kit"; sha256sum -c SHA256SUMS)
pin() {
  local dir=$1 expected=$2
  test "$(git -C "$dir" rev-parse HEAD)" = "$expected"
  git -C "$dir" diff --quiet HEAD --
  printf '%s: %s\n' "$(basename "$dir")" "$expected"
}
pin "$repo" c51a2d5da2d2264372908b1284bb6b655948a38f
pin "$repo/.lake/packages/mathlib" 1a547d8a48a8fa7877d2decb69d7294723bb0187
pin "$repo/.lake/packages/TauCeti" c7af81f021f76fa11afcd61c894e5fc861ab6e78
cd "$repo"
lean --version | grep -F 'commit 470d5ce1400764999581fd26d5d72b00d990b0f4'
lean_bin="$(lean --print-prefix)/bin"
[[ -x "$lean_bin/nanoda_bin" ]] || { echo "nanoda_bin missing from $lean_bin" >&2; exit 2; }
export PATH="$lean_bin:$PATH"
bwrap --unshare-net --ro-bind / / /bin/true
lake --no-build build FCSolution
fc=https://raw.githubusercontent.com/google-deepmind/formal-conjectures/9097e2f90e66d2f6244209cb1c07f7120d17ec53
lie=FormalConjecturesForMathlib/Geometry/Manifold/LieGroupPresentation
curl -fLsS --retry 2 "$fc/FormalConjectures/HilbertProblems/5.lean" -o "$work/upstream.lean"
curl -fLsS --retry 2 "$fc/$lie.lean" -o "$work/upstream-presentation.lean"
cmp -- "$work/upstream-presentation.lean" "$kit/$lie.lean"
python3 "$kit/comparator/extract_challenge.py" "$work/upstream.lean" > "$work/ReviewChallenge.lean"
cmp -- "$work/ReviewChallenge.lean" "$kit/comparator/ReviewChallenge.lean"
mkdir -p "$work/challenge/$(dirname "$lie")" "$work/solution/$(dirname "$lie")" "$work/solution/HSBridge"
lake env bash -s -- "$kit" "$work" "$lie" <<'BUILD'
set -euo pipefail
kit=$1; work=$2; lie=$3
base_path=$LEAN_PATH
target=Hilbert5.hilbert_smith_conjecture
# Pinned Lake Check.lean: quotient roots, target, allowed axioms, primitiveTargets.
roots=(Quot Quot.mk Quot.lift Quot.ind "$target" propext Quot.sound Classical.choice
       Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
       Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
       List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
export LEAN_PATH="$work/challenge:$base_path"
lean -j 2 --root="$kit" -o "$work/challenge/$lie.olean" "$kit/$lie.lean"
# The upstream placeholder intentionally belongs only to the reference challenge.
lean -j 2 --root="$work" -o "$work/challenge/ReviewChallenge.olean" "$work/ReviewChallenge.lean"
leanexport ReviewChallenge -- "${roots[@]}" > "$work/challenge.ndjson"
export LEAN_PATH="$work/solution:$base_path"
lean -j 2 --root="$kit" -o "$work/solution/$lie.olean" "$kit/$lie.lean"
for name in InvariantHull EffectiveQuotient Smoke ManifoldNeighborhoods Newman ChartSmallTorsion ChartControl CompactElimination CompactAction NoSmallSubgroups GeneralAssembly Audit AnalyticNSS VerifiedInputs DeskTarget; do
  echo "Compiling $name"
  lean -j 2 --root="$kit" -o "$work/solution/HSBridge/$name.olean" "$kit/HSBridge/$name.lean"
done
leanexport HSBridge.DeskTarget -- "${roots[@]}" > "$work/solution.ndjson"
BUILD
(cd "$work"; sha256sum challenge.ndjson solution.ndjson | tee EXPORT_SHA256SUMS)
python3 - "$kit/comparator/review.json" > "$work/comparator+nano.json" <<'PY'
import json, sys
with open(sys.argv[1]) as source:
    config = json.load(source)
assert config["theorem_names"] == ["Hilbert5.hilbert_smith_conjecture"]
assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
config["external_kernels"] = {"nanoda": ["nanoda_bin"]}
print(json.dumps(config, indent=2))
PY
# Run only two kernels here (bundled Lean, plus nanoda). Never bypass the sandbox.
lake comparator --config="$work/comparator+nano.json" \
  --challenge-from-export="$work/challenge.ndjson" \
  --solution-from-export="$work/solution.ndjson" 2>&1 | tee "$work/comparator.log"
grep -Fx 'nanoda kernel accepts the solution' "$work/comparator.log"
grep -Fx 'Lean default kernel accepts the solution' "$work/comparator.log"
grep -Fx 'Your solution is okay!' "$work/comparator.log"
echo EXACT_UNRESTRICTED_COMPARATOR_AND_NANODA_PASS
