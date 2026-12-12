"""Extract the challenge from the pinned original, independently of the solution."""
from hashlib import sha256
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_bytes()
expected = "28776aa06bbb68fc12f4f1ceb353c9c2ffb66813c4b7326952c9b6a4ed935623"
if sha256(source).hexdigest() != expected:
    raise SystemExit("Incorrect Formal Conjectures source bytes")
text = source.decode()
section_vars = "variable {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}"
assert section_vars in text
start = text.index("theorem hilbert_smith_conjecture {X : Type*}")
end = text.index("\n\n", start)
target = text[start:end]
assert target.endswith(":= by\n  sorry")
print("import FormalConjecturesForMathlib.Geometry.Manifold.LieGroupPresentation\n")
print("namespace Hilbert5\n")
print(section_vars + "\n")
print(target + "\n")
print("end Hilbert5")
