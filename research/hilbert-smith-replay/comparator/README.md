# Optional Lean Comparator replay: Lean and nanoda

The native Lean replay in [REPLAY.md](../REPLAY.md) is separate. This recipe
isolates the exact challenge and solution exports and runs both the Lean
default kernel and nanoda in Lake's normal Linux sandbox. It does not use
`--paranoid`, which requests additional kernels. Do not disable sandboxing.

Prepare a clean checkout of [HS_proof](https://github.com/adbrw/HS_proof)
at the revision in [PINS.txt](../PINS.txt). Use the pinned Lean toolchain,
Bash, Python 3, Git, curl and working Linux bubblewrap. In that checkout:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
lake build FCSolution
```

From the public `research/hilbert-smith-replay` directory, with your
actual HS_proof checkout path in place of the second argument:

```bash
export PATH="$HOME/.elan/bin:$PATH"
bash comparator/verify_hs_comparator.sh "$PWD" "$HOME/HS_proof"
```

The runner validates source checksums and pins, independently reconstructs
the challenge from the pinned upstream declaration, and exports both
theorems with the quotient, axiom and primitive roots used by pinned Lake.
It adds the pinned toolchain's binary directory to PATH for nanoda and
writes its configuration, separate exports, hashes and logs to the
printed evidence directory.

A successful run prints acceptance by nanoda, acceptance by the Lean
default kernel, and `EXACT_UNRESTRICTED_COMPARATOR_AND_NANODA_PASS`.
The original successful Debian run's export hashes are in
[STATUS.md](../STATUS.md). A source build or an export alone is not a
two-kernel pass. This public runner adapts the already exercised Debian
helper; the public documentation update does not itself constitute a
fresh Comparator run.
