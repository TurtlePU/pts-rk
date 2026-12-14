# Complete comparison-list checking work

Six new modules preserve all 2,623 preceding proof files, original source,
six-rule producer/checker, PTS and A/C/J. Step 2 remains active and unfinished.

- `NormalOrderCosts.normal_costed` exactly erases to the original annotated
  normal-order evaluator. It charges annotation/body traversal and original
  capture-avoiding substitution with binder lifting. `StructuralEqualityCosts`
  similarly erases to existing syntactic equality; linked indices are traversed
  and numeric comparison uses the documented word-operation model.
- `StandardTraceCosts.check_costed` erases to the existing full pullback-list
  checker. Its proof bounds every intermediate input using original counted
  reductions, and includes all standard-program, equality and normal-step work.
- `StandardTraceDecoding` reuses the established numeric decoder. Program and
  list parsing have linear work bounds, including rejected parses, and the
  literal existing serialization roundtrips.
- `StandardTraceChecking.serialized_run` composes list parsing and checking on
  already scoped endpoint terms. The target encoding is bounded from the first
  checked program, without a separately supplied target-size assumption.
  All work has a fixed tower-height overhead of 63 levels.
- `SourceTraceResources` constructs both serialized checks from every original
  source equality, after original rank compression. Each check has work at
  most tower(8*(L+1)^3+220,2), where L is original binary source length. The
  source strong readbacks and their code bounds are retained. Supplied-tower
  and fixed-small-input corollaries are proved.

These are constructor/word-operation bounds, not bit-machine timings.
`serialized_run` receives scoped endpoint terms; raw endpoint parsing is the
separate existing `ExplicitDecoderExecution.term_run/term_work` interface and
must be composed when exposing an entirely raw-code checker. The bounded
source witnesses supply the mathematical list construction; this batch does
not bound the entire auxiliary typing construction or arbitrary rejected
standard-program execution.

The remaining quantitative gap is the internal fields and bounded construction
of auxiliary typing through substitution and preservation. All grades and
source-root fields are already bounded. They do not alone bound the complete
auxiliary tree. Actual EA bounded-soundness and fully relativized C^(2S)
deductions are still absent. [Verification](CHECKS.md); [continuation](support/NEXT.md).
