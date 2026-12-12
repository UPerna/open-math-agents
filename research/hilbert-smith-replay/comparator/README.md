# Optional independent export replay

Use the pinned Lean v4.35.0-rc3 bundled leanexport. Compile ReviewChallenge.lean in a separate build directory against the pinned analytic Lie presentation; the placeholder is intentionally confined to the challenge. Export only the named theorem from the challenge and the solution's DeskTarget. Verify the SHA256 of each export. With working Linux bubblewrap, in a disposable Lake project with its manifest:

    lake comparator --config=/path/to/review.json \
      --challenge-from-export=/path/to/challenge.ndjson \
      --solution-from-export=/path/to/solution.ndjson --paranoid

The comparator verifies statement identity and transitive axiom footprint before replay. An export replay does not establish that the released sources regenerate the export, so also run the separate source check. Local bubblewrap preflight failed to create a network namespace; do not disable its sandbox or report a comparator pass without running it on a compatible host.
