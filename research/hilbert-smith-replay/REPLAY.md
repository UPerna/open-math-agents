# Reproduce the checks

Use a fresh disposable Linux or WSL checkout, with Git, Bash, Python 3, Lean 4.35.0-rc3 in PATH, and enough disk/RAM for the pinned Mathlib and TauCeti builds. The upstream project documents about 15 GB of disk and 16 GB of RAM; do not assume it will fit a smaller environment.

1. Run sha256sum -c SHA256SUMS at the extracted archive root. Read PINS.txt and compare the stated versions with the checked-out Git commits. Obtain A. Dabrowski's HS_proof at c51a2d5da2d2264372908b1284bb6b655948a38f in a separate disposable checkout.
2. From that checkout, run lake exe cache get, then lake build FCSolution. Record the actual versions and exit status; do not use cached binaries from a different compiler release.
3. Run lake env bash /absolute/path/to/extracted/check.sh --full. This checks the source bridge, analytic input, integrated theorem and axioms. Record the axiom log for the final declaration, separately from the conditional root. Use --bridge-only for the checked reduction without the external integration.
4. Stronger independent verification: use the upstream verified checker configuration as a starting point for the exact unrestricted statement and run a separately isolated Lean Comparator and a second kernel if available. The upstream checker reports on its own statements; they do not certify the unrestricted assembly by themselves.

The archive is a source review and replay package, not a declaration of novelty, an official Left to Solve submission or an external verification.
