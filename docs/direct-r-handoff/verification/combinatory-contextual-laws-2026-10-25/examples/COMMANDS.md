# Contextual path-computation regressions

The existing eleven code equations are retained verbatim. Five new `refl`
equations check that interpretation of source terminality, left/right
substitution units, first-projection beta and type identity computes to the
corresponding native law. The source and native guards are exactly those of
the interpreter; no new assumptions are supplied.

Driver: CHECK.sh, copied into each attempt before invocation. Each run copies
all current Agda sources and prior105 interfaces into an isolated source,
configuration and data tree. Pinned Agda2.8.0/Cubicalv0.9, --safe, 3GiB cap.
These runs are incremental; final acceptance also uses the complete fresh
aggregate, not these caches.

```sh
bash docs/direct-r-handoff/verification/combinatory-contextual-laws-2026-10-25/examples/CHECK.sh 01
bash docs/direct-r-handoff/verification/combinatory-contextual-laws-2026-10-25/examples/CHECK.sh 02
bash docs/direct-r-handoff/verification/combinatory-contextual-laws-2026-10-25/examples/ARCHIVE.sh
```

- 01: stopped by TERM, compiler/wrapper exit143. It copied an unaccepted
  associativity dependency and stopped while checking that dependency; it
  never produced an examples diagnostic. The exact source and log are retained.
- 02: PASS14:45:22–14:46:15 UTC,53s, exit0/zero warnings. It checks the
  frozen final347-line interpreter and the110-line examples, including all
  five new path-coherence equations. No proof source changed afterwards.

Scratch: /tmp/pts-rk-contextual-examples.tm01ZB. ARCHIVE.sh preserves each
driver, tested source, dependency snapshot, source hashes, exact command,
times, exit and diagnostics; no compiler cache is archived.
