# Empty-arrow comparison wrapper — focused acceptance

Four new modules are frozen in `frozen-arrow1.json`. Their exact compiled and
live sources agree, all 104 compiled support sources match live, and all 1,730
prior proof files still match the turn baseline. No old proof or Dune file was
edited by this worker. No checker remains active.

| Module | Accepted stage | Seconds | Closed reports | Public full type rank |
|---|---:|---:|---:|---:|
| `ResourceComparisonArrow` | 08 | 98.477 | 3 | 9 |
| `ResourceComparisonArrowZip` | 09 | 19.601 | 2 | 5 |
| `ResourceComparisonArrowValidity` | 12 | 12.302 | 4 | 9 |
| `ResourceComparisonArrowRealization` | 13 | 12.658 | 4 | external standard interpretation |

Every stage used the pinned Rocq environment, original typing, `-time`, and
the default 180-second bound. These are incremental checks with all thirteen
printed assumption reports closed; the parent owns fresh recursive-kernel and
pristine acceptance. Logs retain the inherited loadpath warnings, including
the unused absent Combinatory cache path. No checking flag was weakened.

## Exact native contract

`EmptyArrow x` is the literal code
`Pair (Atom TPi) (Pair (Atom GEmpty) x)` in the C1 carrier. Given

```
x : C1, y : C1, z : Zip x y, b : Bool, h : Trace x y z b,
```

`wrap_trace` constructs a trace at both wrapped operands. Its Zip witness is
two actual existing pair-Zip operations with fixed atom Zip witnesses. Its
Boolean index is literally

```
And (Test TPi (Atom TPi)) (And (Test GEmpty (Atom GEmpty)) b).
```

No generation of x/y, type acceptance, Boolean answer, or equation identifying
an arbitrary input trace's b with the old comparator is assumed. Fixed atom
generation and fixed atom traces are constructed. The independent `zip`
program takes just x/y/z and has its exact Zip result type.

`ResourceComparisonArrowValidity.guard` derives Can2 of that literal wrapped
Boolean from the input trace and checked conjunction guards. `forward` and
`reverse` give both Holds implications. Their original typing checks validate
identity maps after the fixed Holds observation; no Boolean eta principle or
arbitrary equality `And true b = b` is claimed.

Standard realization constructs the wrapper on every raw code pair, including
unequal and malformed resource-type codes, using the existing quoted child
trace. `standard_comparator_agreement` proves its actual Boolean program beta
equivalent to the existing standard comparator on both wrapped raw codes.
This is a separately proved standard theorem, not a premise attached to
arbitrary native trace inhabitants. No equality of trace proofs or canonical
Zip witnesses is claimed.

## Feedback history and reproducibility

`feedback/check01` was a missing constructor import; 02 was a closed-type
conversion failure. 03–05 retain default-bound timeouts from eager rewriting
of the large closed trace type. Direct named evaluation plus `f_equal` and
`eq_rect` removed that cost without changing program or judgment endpoints.
06 exposed an unresolved template inference hole; 07 passed the full trace
body but lacked one explicit import. 08 is the accepted correction. 10 had a
dependent proof-evaluation term mismatch, repaired by named evaluation lemmas
in 12. 11 had a tactic goal-count error, repaired in 13. No timeout is counted
as acceptance.

Each feedback directory contains the exact command, log, source hash and
start/completion record. Retrieval was performed on the attached sessions;
the later metadata-writing timestamp is explicitly named
`retrieval_recorded_utc`, not presented as process completion or the original
retrieval instant. Versions are deduplicated by SHA under `versions/`, with
accepted source snapshots under `sources/`. `check.py` is the exact feedback
runner; `profile-argv.json`, `toolchain.json`, `seed.json`, and the frozen
support map retain its environment and source inputs. The original runner's
absolute scratch paths are provenance, not portable installation paths.

This closes the finite comparison-wrapper obligation for the next binder
driver. General analysis lifting/substitution and original-PTS/resource
adequacy remain separate obligations; no internal consistency claim follows.
