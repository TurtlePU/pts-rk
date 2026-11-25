# Pinned Agda performance diagnostics

These are safe, copied-source incremental diagnostics, not new proof claims.
No live Agda source was changed. The pinned non-debug compiler supports both
definition profiling and interactive expression-range highlighting. No compiler
rebuild, extra installation, unsafe option, or checking exemption was used.

The exact commands, UTC start/end times, exits, source manifests, target copies,
and source-only compressed snapshots are retained per attempt. Logs are gzip
compressed without timestamps; interfaces, configuration caches, and copied
primitive libraries are excluded. Original paths in commands and logs are kept.

## Executed checks

1. `bash /tmp/pts-rk-profile-audit.2sTGPq/CHECK.sh 01 profile`
   safely rechecked `DisplayedImages` using the fresh106 dependency interfaces.
   Exit 0, 2026-10-25 15:04:18–15:04:19 UTC. The requested definition,
   conversion, meta, and constraint profiles were produced. The log includes
   actual definition timings and GHC allocation/residency statistics.
2. `bash /tmp/pts-rk-profile-audit.2sTGPq/CHECK.sh 02 interactive`
   safely rechecked the same module through `--interaction-json` with
   `--interaction-exit-on-error`. Exit 0, 15:04:34–15:04:36 UTC. The protocol
   reported `checked: true`, with no errors, warnings, or goals. Interactive
   highlighting supplied live `typechecks` ranges despite the non-debug build.
3. `bash /tmp/pts-rk-profile-audit.2sTGPq/ROOT-DECODE.sh` copied the root's
   unaccepted El-univ candidate from decoding scratch attempt02 into an
   independent source/cache/configuration tree. It stopped at the recorded
   90-second timeout, exit 124, 15:13:42–15:15:12 UTC. All visible mutual
   definition bodies were traversed; the last highlighted range is the final
   `pair-guard` body at line376. There was no successful-check report before
   timeout. This does not establish either acceptance or a mathematical error,
   and does not identify which deferred boundary/termination check was slow.

`CHECK.sh` and `ROOT-DECODE.sh` retain the exact input commands and isolation
settings. The source snapshots preserve the failed candidate, not the current
public source. No raw-image associativity candidate was written or checked;
that parallel idea was paused at the parent's request.

## Reusable localization

With the ordinary safe/include options, invoke the compiler using
`--interaction-json --interaction-exit-on-error` and send:

```text
IOTCM "/absolute/copied/File.agda" Interactive Direct (Cmd_load "/absolute/copied/File.agda" [])
```

`ruby RANGES.rb SOURCE LOG` prints the last twelve live `typechecks` ranges.
These are one-based Unicode character offsets, not byte offsets. Their last
position indicates the last visible checking progress, not necessarily the
internal cause of a later stall. Interactive output can be large; it is a
diagnostic mode, not the timing baseline. Exit status alone is insufficient:
the interaction protocol can return zero while reporting a declaration error.
Require the final successful status and empty error/warning/goal collections.

The compiler's actual `--help` output is archived. It explicitly limits verbose
debug traces to debug builds, but offers the profiling and interaction options
tested here. The shipped Emacs protocol also uses `Interactive` highlighting.
Official references are the Agda 2.8.0
[performance guide](https://agda.readthedocs.io/en/v2.8.0/tools/performance.html)
and [command-line options](https://agda.readthedocs.io/en/v2.8.0/tools/command-line-options.html).

## Read-only proof review

The separately checked beta-snd candidate11 (SHA256
`7fd74e3fb5b182b4707bf3eb589eefd8277c48bd36ca6724abbd65f2d4944640`)
was compared with the original `Combinatory` source. Its primitive accepts the
same arbitrary guards `p` and `q`, with `tyOf (beta-snd … i) = q i`; its derived
guard uses the original beta-fst construction. The independent native
`variable-graph` helper packages the existing snd classifier and a relational
image witness. Both endpoints share that helper, and native beta is the already
proved comprehension law. No desired interpreter, preservation result, or
replacement typing judgment is assumed. Candidate acceptance/fresh-check
evidence belongs to the sibling beta-snd ledger, not this diagnostic archive.

To recreate the archive from the original scratch trees, run `bash ARCHIVE.sh`
only into a new empty destination (the script refuses existing attempt folders).
The archived manifest is verified by `shasum -a 256 -c archive.sha256`.
