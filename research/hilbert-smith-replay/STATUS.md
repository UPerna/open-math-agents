# Verification scope

On pinned Lean 4.35.0-rc3, the exact unrestricted declaration built from
source with only `propext`, `Classical.choice`, and `Quot.sound`.
See [the native receipt](logs/ExactGate.txt). A separate Debian replay
reproduced that result. The Debian operator's exact-target Comparator
run also reported acceptance by both the Lean default kernel and nanoda.
The exported challenge and solution SHA-256 digests were:

- Challenge: `df1b275a9513427503cf2f678a7b38cfbfd0ac70b4019c5bc4d4cdb8e75716f3`
- Solution: `891e7e547d1f392351e0712178201710690f330280ac5ab259187bf53e00d623`

This archive ships the native receipts, not the Debian Comparator log or
export files. The original source bundle reviewed on Debian had SHA-256
`7c5f7e686cd8eaa82811ea6d186d6fadd10d6fb70930f90c8fbd1bb64b8c9f9b`.
Public prose differs from that review bundle. Lean sources, pins and the
native replay script are unchanged. This is not a Lean 4.33.1 port, an
official Left to Solve or Formal Conjectures acceptance, or a claim to
mathematical proof priority.
