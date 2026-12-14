# Decisions and proof-engineering history

## 14 December 2026 — one polynomial for each zero pattern

In [Theorem 3](../../cumulative/PTS-crk.tex), assume each numerical input rank is at most the output rank j. Replace lower-rank coordinates by zero and fix which remaining coordinates are positive before choosing a joint polynomial. Zero iterations preserve a seed that a positive iteration may discard. This explains why each coordinate needs its own zero test. A finite tree of those tests gives one closed PTSrk term using only β-conversion. Keep the unary results as special cases and use [ArityAudit](../../theories/Cumulative/ArityAudit.v) for the full statement.

## 14 December 2026 — derive the exponentiation lower bound from classification

In the [cumulative paper](../../cumulative/PTS-crk.pdf), §5.2 gives the exact unary Church classification directly after the one-rank exponentiation program. Use that result for the lower bound. Keep the elementary bound across arbitrary fixed gaps and the tetration example in §5.4. The earlier independent iteration and growth lemmas remain in the attached Rocq sources.

## 14 December 2026 — separate sort axioms from type promotion

Use PTScrk⁺ for arbitrary Uᵢ : Uⱼ together with c ≥ max(a+1,b). Keep ordinary variable lookup and β-conversion. A shared sort specification retaining Uᵢ : U₀ supports the [rank-two test](../../theories/Cumulative/RankTest.v) for each other axiom. Compare provability by closed inhabitation at an old formation rank, allowing the witness to change. In quantitative normalization choose one admissible classifier with a small formation rank per redex head. [Exposure](../../theories/Cumulative/Degree.v) and [greedy descent](../../theories/Cumulative/Rounds.v) then recover the existing operation bounds without assuming unique ranks. Use the independent [prototype](../../cumulative/checker.py) for experiments. Production checkers keep their original meaning.

## 14 December 2026 — observe ordinary Church programs at a free carrier

Use the same closed, annotated numeral type and β-conversion equations at every input. An observation follows one classifier along typed applications to the free carrier X. The lack of uniqueness of typing in PTScrk makes the choice of classifier significant. The simultaneous induction tracks one optional local count plus a natural-coefficient polynomial. It uses qualitative normalization alone. For a strict rank gain even input zero is covered, since every iterator result on a seed then has type strictly below the output carrier. [Invariant](../../theories/Cumulative/Observation.v) · [Induction](../../theories/Cumulative/Polynomial.v) · [Public statements](../../theories/Cumulative/Audit.v)

## 14 December 2026 — give cumulative products their own sort specification

Use the original scoped syntax, typing constructors and β-reduction with a separate `PTSrk.Cumulative` specification. A product derivation may select any result index ≥ max(a+1,b). The sort axioms stay Uᵢ : U₀. Track a convertible sorted representative for the normalization induction, and retain the original subject when synthesizing its possible classifiers. β-reduction can strictly enlarge the set of assignable ranks. [Definition](../../theories/Cumulative/Rules.v) · [Normalization](../../theories/Cumulative/Normalization.v) · [Example](../../theories/Cumulative/Checking.v)

## 14 December 2026 — integrate published branches and preserve the research checkout

Fork main contains upstream main and every open pull request. The published
`PTSrk.SelfConsistency` and `PTSrkModel` libraries retain their CI targets.
Both flat and reorganized kernel imports share a single typing judgment.
The differential checker tests load the 66-scheme reference implementation
from its pinned Git revision. The [archive](https://github.com/akuklev/pts-rk/blob/4bbcefe65aea578603f2802dbc253d32f8c52cea/ARCHIVE.md) preserves the working
research, reference implementations and superseded papers at their original paths.

## 26 November 2026 — preserve the application path when a copied call returns a function

Use the authenticated term address and its matching mark address to locate the selected application. Retain the signed typing, copied argument and product information of every intervening application during the left-spine induction. The final existential location alone omits these intermediate judgments. For a signed original operand whose root is a non-lambda, the original checker and signed table already imply a variable head at any carrier containing the term. For a copied term already shaped as a lambda, use the stored selected-variable law or the original nested-lambda reading. Focus further induction on copied application terms that acquire lambda shape during subsequent reductions. [Spine fold](../../theories/self_consistency/ArithmeticFusedOccurrenceCopySpineFold.v) · [Signed neutral](../../theories/self_consistency/ArithmeticDevelopedSignedNeutral.v) · [Immediate reading](../../theories/self_consistency/ArithmeticFusedPathDeclarationNestedSite.v)

## 26 November 2026 — keep original prices on their physical observer

Allocate the two decorated pass graphs before the initial source path and query tables. The paid read and its initial tree then share all physical coordinates through the later allocations. The bounded source permission stores the original indexed and signed-mark books, both signed rows, their graph and the original path. At an arbitrary generated call its valuation recovers those same sources. For nested lambdas, put the codomain sort and the existing body-rank witness into the bounded signed row that already chose them. [Observer agreement](../../theories/self_consistency/ArithmeticDevelopedBookedChart.v) · [Source permission](../../theories/self_consistency/ArithmeticDevelopedSourcePolicy.v) · [Nested lambda inversion](../../theories/self_consistency/ArithmeticFusedPathDeclarationNestedLambda.v)

## 26 November 2026 — keep normal source queries on a fixed carrier

Guard each closure edge by the original rank observation of its physical target. For an offset the incoming and outgoing stamped states are available at its actual execution. Reprice each temporary offset rank proof on the same supplementary carrier, using the target scope derived from its actual rank row. This allows bounded induction through arbitrarily many offsets without iterating the supplementary carrier construction. A grade-zero term and a term with zero redex budget play different roles in the return proof. [Registration](../../theories/self_consistency/ArithmeticDevelopedObservedNode.v) · [Fixed carrier](../../theories/self_consistency/ArithmeticDevelopedNormalObserver.v)

## 26 November 2026 — price a returned abstraction on the actual beta result

Use the literal returned abstraction, its binder stamp and its ranked body row to read both component grades at a firing site. A non-abstraction creates no such query. For a positive-grade abstraction, compare the caller’s two requested values separately. The maximum used as the product rank loses the distinction. Source declaration lookup and its authentic offset supply a common typed comparison when the query names a captured operand. [Return price](../../theories/self_consistency/ArithmeticDevelopedReturnPrices.v) · [Shifted products](../../theories/self_consistency/ArithmeticFusedPathDeclarationMatchedProducts.v)

## 26 November 2026 — separate the original code budget from the observer computing its mark

For a retained hidden classifier, form the raw substitution at the source digit, carry its already determined code and scope into the projected history, and use the later digit to pay for readback. Reconstruct endpoint normality from the stamped paid digit before invoking readback. The current proof obtains the 1,100-iteration bound with the existing reserve. This avoids having to bound a generated term solely in terms of the initial type. [Construction](../../theories/self_consistency/ArithmeticDevelopedProjectedHistory.v)

## 26 November 2026 — keep the actual clock and index original queries by binder depth

Use a bounded prefix induction with a fixed surplus `j` and a decreasing cap. At the paid digit the stamp has rank zero, and normality fixes the remaining physical suffix. Maintain the exact source mark through auxiliary graph allocation. Index the query certificate by the original context, current depth, deletion index and shifted operand. The two root-depth tables contradict the required operand offer underneath a binder. At a beta return, carry the returned function's classifier request across the edge and inspect the next operator occurrence for that application's own argument grade. [Clock](../../theories/self_consistency/ArithmeticDevelopedPrefixClock.v) · [Binder counterexample](../../theories/self_consistency/ArithmeticFusedSelectedQueryDepth.v) · [Physical copy induction](../../theories/self_consistency/ArithmeticFusedOccurrenceCopyActiveDeadline.v)

## 26 November 2026 — compare classifier outputs by carrying their actual readback scripts

Use bounded induction on the original script to transport an independently successful readback across one superdevelopment. The weak clause either preserves its contraction certificate or drops the erased contraction. At the selected call this identifies the normal product even when the incoming argument reduces. Use numerical formation uniqueness for each component, in the correctly extended context. Comparison requires no bound on sequential head steps in terms of type grade. The history deadline still requires a proof about the original physical digits. [Preservation](../../theories/self_consistency/ArithmeticDevelopedReadbackCases.v) · [Caller](../../theories/self_consistency/ArithmeticDevelopedClassifierCaller.v) · [Grades](../../theories/self_consistency/ArithmeticDevelopedClassifierGrades.v)

Read the actual substitution at each named operand digit. A single preallocated checker holds a bounded substitution witness and script through the entire history, even when the family mentions its argument under further binders. For a missing classifier read at a variable, use the stored declaration's read for a newer binder and cancellation of successive weakenings at the selected and older binders. [Fixed rows](../../theories/self_consistency/ArithmeticDevelopedOperandHistory.v) · [Lifted declaration](../../theories/self_consistency/ArithmeticDevelopedDeclarationLookup.v) · [Gap cancellation and quotation](../../theories/self_consistency/ArithmeticDevelopedDeclarationGap.v)

## 25 November 2026 — use the stamped predecessor cap and independently terminating readings

Compare histories at their actual reverse indices. When one has ended, normal rigidity or one greedy triangle pins the other suffix. This proves equality of the numerical grades without a common terminal digit or equal script lengths. Use the actual selected callee declaration to mark its normal classifier and identify the operand's grade before lowering the stamp. A ranked classifier row records safety. For a whole remaining physical history, preserve the binder and copy provenance needed by the uniform sweep induction. [Unequal histories](../../theories/self_consistency/ArithmeticGuardedDevelopedNormals.v) · [Selected marked classifier](../../theories/self_consistency/ArithmeticFusedSymbolicClassifierCall.v)

## 25 November 2026 — measure delayed firings in physical rounds

For the fixed original type $D=\Pi(\mathsf{Sort}_1).\mathsf{Sort}_1$, take the normal family $x^k P$ under $x:D$ and substitute the typed identity. The result has one fixed product endpoint; every head path to it has length $k$, and one bottom-up sweep suffices for every $k$. This rules out a uniform serial bound based on the type alone. Keep counted exposure as a sufficient test, compare the grades of actual component readings, and charge successive delays only when they survive a physical sweep. [Checked family](../../theories/self_consistency/WorkerTypedHeadClock.v) · [Counted sufficient test](../../theories/self_consistency/ArithmeticFusedSymbolicFiringExposure.v)

## 25 November 2026 — preserve the original weak certificate in one observer

Strip one superdevelopment against the original weak table. A fired root may erase a head step. A surviving step keeps its original certificate, including the enclosing function-position tags. On the function spine recurse on the strictly smaller original certificate. Across an entire head path count only surviving steps. Keep one stable table whose price depends on the original head carrier, and recover new output bounds by restricting their developments from the bounded original source. The resulting path length is a bound on the residual head script. Comparing its exposed component grades and its time with the actual physical firing is a separate deduction. [Observer](../../theories/self_consistency/ArithmeticFusedSymbolicHeadStore.v) · [Weak induction](../../theories/self_consistency/ArithmeticGuardedWeakStripClock.v) · [Path induction](../../theories/self_consistency/ArithmeticGuardedHeadStripPath.v)

## 25 November 2026 — split at the original firing before asking for normality

Compare the raw body and operand at their actual firing index. The original reservation supplies row 432, the 155-row auxiliary construction, and the remaining 26 rows per sweep. This leaves the fixed source rule unchanged. If no firing occurs in a positive history, inspect the last greedy application step to infer a neutral terminal operator. If the argument ends neutral, the earlier child typings and the comparison establish subject normality before invoking dependent application. When the argument returns a lambda, use its own earlier typing, the counted classifier path and the remaining clock. [Source proof](../../theories/self_consistency/ArithmeticGuardedJointNeutralRule.v) · [Classifier fork](../../theories/self_consistency/ArithmeticFusedSymbolicFiringProduct.v)

## 25 November 2026 — charge a joint substitution at its actual digit

Induct backwards over the remaining sweeps. At each pair of digits construct their ordinary substitution, build the shorter greedy history, and use the greedy triangle with the induction result to identify the endpoint. After d elapsed and i remaining rounds with d+i=k, both operands fit in the digit at start+26d. Raw substitution and the depth/size sum cost 155 rows there. The final budget is start+26k+155 for every split. An independent pass table for the original subject suffices by functionality and equal-length lockstep. The funding theorem assumes only scope, size, models, histories and tower conditions. The comparison additionally requires normality of the terminal ordinary substitution. [Budget](../../theories/self_consistency/ArithmeticGuardedJointHistoryBudget.v) · [Comparison](../../theories/self_consistency/ArithmeticGuardedJointHistoryInstance.v)

## 25 November 2026 — compare the ordinary substitution at the end of a captured return

Use the two real operand transitions and both original substitution judgments to produce one optional parallel development of the raw contractum. If the terminal substitution is normal, the greedy triangle forces the same named output. For a neutral terminal argument the original lambda typing constructs the normal substitution witness. This admits non-normal operands at firing and removes the extra terminal normality premise at the original grade-two beta digit. A genuine lambda argument and a late firing require their own origin and timing analysis. [Substitution and absorption](../../theories/self_consistency/ArithmeticGuardedSubstitutionSweep.v) · [Original rule instance](../../theories/self_consistency/ArithmeticGuardedCapturedNeutralDigit.v)

For two existing greedy histories with an optional edge between their starting terms, the table digits bound all local inputs. Propagating scope in a single syntax observer gives a uniform comparison for arbitrary equal lengths. This removes a tower-segment premise from comparison. Constructing a new history of variable length still needs a source of fuel. [Scope at any digit](../../theories/self_consistency/ArithmeticGuardedHistoryScope.v) · [Comparison](../../theories/self_consistency/ArithmeticGuardedObservedHistories.v)

## 25 November 2026 — compare the actual greedy digits before transferring typing

At grade one, prove agreement between an accepting compact replacement and one greedy pass on the original raw substitution by induction on the input term. This avoids assuming a normal readback for the last digit. The actual selected models fit in the destination by composing the 1,000-level source bound with the 9,000-level observer bound. At grade two a concrete normal lambda application can use the inner rank-one substitution and the remaining sweeps fix its computed normal form. An arbitrary rank-two replacement can still take three sweeps. Higher grades require the original typing and alignment of the produced function’s domain and codomain at a newly exposed redex. [Simulation](../../theories/self_consistency/ArithmeticFusedOuterPassInduction.v) · [Numerical inclusion](../../theories/self_consistency/ArithmeticFusedContractedPriceDestination.v) · [Three-sweep witness](../../theories/self_consistency/WorkerGradeSweepObstruction.v)

## 25 November 2026 — pay for the source induction and select the observation separately

The singleton initially carries enough cash for every smaller source row. Query the required suffix of length `e` while retaining the original total budget for induction. Selecting the full cash as the queried suffix would charge the induction twice. The application scene uses both reserves already present in the initial memory root, including the older observer’s width needed at a contracted head. The compact worker’s actual carrier fields travel through the choices so they can be compared with the prescribed destination. [Root](../../theories/self_consistency/ArithmeticFusedOuterSingle.v) · [Worker prices](../../theories/self_consistency/ArithmeticFusedOuterRootPriceChoice.v)

## 25 November 2026 — pay for application readback at the captured prefix

Reserve `tower 558 (ReentryCarrier.target x)` before choosing the physical observer. EA derives room there for replay of the original application substitution and proves a strict obstruction for the previous observer input. The captured induction now follows the same five actual earlier source premises through its insertion path. Use the computed classifier at the terminal insertion and retain the source lambda and environment when the head is itself computed. The outer positive-grade proof must charge this reserve and both histories to its original checker bound. [Physical choice](../../theories/self_consistency/ArithmeticFusedFutureObserverChoice.v) · [Replay comparison](../../theories/self_consistency/ArithmeticFusedIndexedApplicationPhysical.v) · [Old bound](../../theories/self_consistency/ArithmeticFusedIndexedApplicationLegacy.v) · [Takeover](STEP2-TAKEOVER.md)

## 25 November 2026 — keep a single box for outer-induction frames

Include the insertion-table capacity in the initial bound on all sixteen
coordinates. A later row can change its insertion table within the same
bound. The frame equates its source arity to its initial arity plus elapsed
time. Original source typing bounds this arity, so the row can select the
full prepaid duration even when its enclosing result has a shorter
window. Retarget a computed result using its original supported
environment on the caller's actual insertion table.
[Time and frame](../../theories/self_consistency/ArithmeticFusedOuterWindow.v) ·
[Physical box](../../theories/self_consistency/ArithmeticFusedOuterSetup.v) ·
[Result transport](../../theories/self_consistency/ArithmeticFusedFramedRetarget.v).

## 25 November 2026 — freeze the captured worker across source binders

Use the terminal worker selected by the captured prefix for every recursive
source premise. Its original fifteen frame fields give the selected child
and the replayed substitutions. Index each slot by its source declaration.
Choose the annotation price at the start of the induction. Guarded paths
and terminal observations can change price when the old observer's room
has been derived. A computed application uses ordinary rank-zero
substitution composition to identify the literal stored body output.
[Frozen rows](../../theories/self_consistency/ArithmeticFusedFramedRows.v) ·
[Price transport](../../theories/self_consistency/ArithmeticFusedFramedReprice.v) ·
[Substitution composition](../../theories/self_consistency/ArithmeticFusedIndexedNestedFusion.v).

## 25 November 2026 — carry the starting grade and lift the terminal edge

Use a stride of `N+1` in the outer caller grade, with `N` the height of
the remembered observer. The original horizon funds that stride. Keep
the starting grade separate from relative depth in the remembered row
induction. Index each substitution by the original context, so a lookup
returns the compact replacement of its own declared type. The raw
product counterexample fixes the need for that index.
[Caller budget](../../theories/self_consistency/ArithmeticFusedPrepaidBudgetArgument.v) ·
[Aligned induction](../../theories/self_consistency/ArithmeticFusedPrepaidAlignedRows.v) ·
[Counterexample](../../theories/self_consistency/ArithmeticFusedPrepaidRowsMismatch.v).

A graded intermediate insertion supplies a lookup state and a residual
table shared by its mapped entries. An ordinary terminal insertion can
exceed every funded graded capacity. Use the domain's original formation
row to lift that terminal insertion at the same table and amount. The
next codomain proof needs the lifted environment at the source end of
this edge. Retain enriched lambda origins on strict results intended for
another application.
[Mapped environment](../../theories/self_consistency/ArithmeticFusedPrepaidMappedEnvironment.v) ·
[Excluded grades](../../theories/self_consistency/ArithmeticFusedPrepaidTerminalGrade.v) ·
[Terminal lift](../../theories/self_consistency/ArithmeticFusedPrepaidTerminalLift.v).

## 24 November 2026 — retain the binder allowance when an argument is captured

Compute dependent substitution and readback in the fixed physical tables.
At a terminal insertion, reuse the two actual operand typings and the
destination application rule. The dependent `Π x : U₀. x` example also
identifies the original worker outputs. For a general product, follow
its original formation premises. Fixing the codes of an application and
its result still permits arbitrarily large hidden domains.
[Returned diagonal](../../theories/self_consistency/ArithmeticFusedTerminalReturnedDiagonal.v) ·
[Hidden domain](../../theories/self_consistency/ArithmeticFusedTerminalProductHidden.v).

Use the argument's strict source premise when additional grade and reach
are available. Compact functionality fixes which value and classifier
receive that evidence. For older computed entries the next test will
carry this evidence through successive appends. A separate finite-row
induction on the remembered body can budget one insertion per row. Its
initial grade and the older entries' available reach require explicit
bounds. [Argument prepayment](../../theories/self_consistency/ArithmeticFusedTerminalReserve.v) ·
[Exact source-restart bounds](../../theories/self_consistency/ArithmeticFusedTerminalSourceRestart.v).


## 23 November 2026 — separate the queried context from the physical restart

Keep the original physical clock, the grade and the actual captured
environment fixed while proving how its entries behave across an
insertion. On a one-declaration edge, use one mapped environment and
one selected residual table for every original declaration. At a final
readout, the source identity path and the ordinary guarded insertion
suffice. Reserve destination lookup recovery for a continuing graded
path. The original activation charge covers the full advertised window.
[Supported entries](../../theories/self_consistency/ArithmeticFusedCapturedSupportedEntries.v) ·
[Terminal readout](../../theories/self_consistency/ArithmeticFusedCapturedSlotEdge.v) ·
[Window accounting](../../theories/self_consistency/ArithmeticFusedCapturedReturnWindow.v).

Develop a destination typing proof for the original computation. Requiring
a physical restart at every queried context is inconsistent with a
constructed well-formed cutoff-one terminal insertion. Increasing the
execution reserve in that argument leaves the same comparison with the
new setup’s data bound. Start with the dependent classifier of a neutral
application of stored variables.
[Counterexample](../../theories/self_consistency/ArithmeticFusedCapturedRestartContext.v) ·
[Proof frontier](CAPTURED-WORLD-GATE.md#a-permitted-terminal-insertion-exceeds-every-same-setup-restart).

## 23 November 2026 — keep closure provenance on the actual graded result

Factor the source-stage induction and normalized rule split over a bounded
observation with renaming and substitution laws. This preserves the previous
graded interface and lets the stronger observation pair each actual worker
result with the original typing and environment of any lambda it returns.
Keep the older observer fixed while the physical window changes. Use
functionality of the existing domain and range workers to align the
classifiers before invoking the independent captured evaluator.
[Shared induction](../../theories/self_consistency/ArithmeticFusedStagedSource.v) ·
[Normalized dispatch](../../theories/self_consistency/ArithmeticFusedStagedDispatch.v) ·
[Captured application](../../theories/self_consistency/ArithmeticFusedMemoryApplication.v).

Use the exact activation charge `normal_bound O + 2`. At each strict
descent the reserve coefficient `normal_bound O + 1` funds that charge
and the requested observation range. At the root the new duration adds
the source carrier and two to the preceding duration.
[Activation credit](../../theories/self_consistency/ArithmeticFusedMemoryActivation.v) ·
[Root arithmetic](../../theories/self_consistency/ArithmeticFusedMemoryHorizon.v).

For a captured variable body retain a bounded statement about lookups
in the actual environment. Its proof uses the consecutive-variable map
when the closure is created and the argument's graded result when it is
extended. Transport to an arbitrary later context needs the cutoff of the
actual insertion. Cutoff-zero support by itself loses the distinction
between an older and a newer variable in one stored application.
[Lookup invariant](../../theories/self_consistency/ArithmeticFusedCapturedSlots.v) ·
[Separation](../../theories/self_consistency/ArithmeticFusedCapturedCutoff.v) ·
[Remaining deduction](CAPTURED-WORLD-GATE.md#reindexing-a-captured-environment-at-an-inner-cutoff).

## 23 November 2026 — grade the strict source result and reserve captured execution

Use the actual shortened least table for the main source premises.
Quantify the insertion range and binder grade independently at each
stage. Count a retained prefix of length `a` and a terminal query of
range `e` against one reach by `a + e ≤ reach`. Project at zero spent
to recover the original guarded interface. For abstraction use one
bounded induction on retained vertices for the subject, its product
classifier and their common annotation.
[Source induction](../../theories/self_consistency/ArithmeticFusedGradedSource.v) ·
[Residual observation](../../theories/self_consistency/ArithmeticFusedResidualObservation.v) ·
[Local abstraction](../../theories/self_consistency/ArithmeticFusedJointPathAbstraction.v).

A captured lambda body is typed in its own original observer. Keep the
independent rank-zero evaluator there. Carry its conditional origin on
the actual returned pair and preserve its execution reserve when
narrowing the range for observations. The zero-range contradiction
justifies separate allowances. Integration still needs a derivation
of graded validity for the evaluator's actual answer under insertions.
[Arithmetic obstruction](../../theories/self_consistency/ArithmeticFusedCaptureWindow.v) ·
[Remaining deductions](CAPTURED-WORLD-GATE.md#a-computed-lambda-needs-its-source-typing-at-the-captured-application).

## 23 November 2026 — carry the same annotation through both paths

Construct the annotation trail from original sorted typing and its actual
rank-one output. Select node count and sort support tables once around the
bounded induction. An edge first recovers the shifted scope in the
completion checker. The preserved shape and the charged depth then give
the original code price, which pays for recovering low normality.

Factor finite-set reachability over the closure predicate. The graded
specialization strengthens retained edges with the literal context-head
envelope and retains the unrestricted terminal observation. It forgets
to the previous scoped relation. The numeric state separately charges
the current binder grade to source-row descent and the insertion total
to the physical horizon.

Share the annotation witness between the lambda and its product
classifier by scoped offset functionality at the actual cutoff. The
joint transition appends both graded paths using that same witness.
The current strict source premise only supplies a one-insertion result.
Use the graded result in the bounded source family and prove the binder
cases by a joint path motive. Project back to the old result for callers
that only need the identity prefix.
[Checked components and remaining gate](CAPTURED-WORLD-GATE.md).

## 22 November 2026 — fund the next binder in the selected observer

Keep the literal `Context` head envelope together with compact lookup
recovery. Its grade counts retained binder descents. The seed covers
the original physical head and the maximum annotation offset from the
physical horizon and fixed source price. Five pairing layers per
extension fit in one grade increment.

Use the rank-zero re-entry component that the observer construction
already includes. It pays for the maximum grade, the shifted declaration's
scope recovery and its normality recovery. The reserve calculation uses
the physical inputs known at model selection. The physical lift returns
the next grade's complete lookup state in the same observer.

The composed-path induction should keep the annotation's path in step
with the paired subject and classifier offsets. It must maintain the
annotation's source price at intermediate vertices, where the first
shifted code bound alone is too large. Use preserved node count and sort
support and the current depth, then apply the strict source premise at
the same destination. Keep the experimental proof separate from the
source family until this induction closes.
[Gate and exact obligations](CAPTURED-WORLD-GATE.md).

## 21 November 2026 — recover retained paths; preserve a graded binder margin

Retained edges carry small Context and lookup recovery; the terminal
insertion remains unrestricted. Construct the recovery helper internally
from literal context data. Generalize lookup transport to arbitrary
cutoffs, and prove dependent-variable path validity from original typing.
Keep this experimental relation separate from the existing source family
until all recursive clauses close.

For one binder, build the extended Context in the parent's compact model.
Its polynomial capacity already contains the extended query and the
recovered declaration Scope. Reuse the existing lookup-completion reserve;
do not apply `Anchor.floor` to the extended-context bound again.

The path's recovery result still erases its quantitative input witness.
Stop proof expansion under the user's blocker condition at repeated
binder closure. The checked `no_same_head` lemma rules out preserving an
arbitrary sharp head bound under extension, not the stronger transport
route itself. The next invariant must carry a graded margin derived from
source stage/arity and the physical horizon. Do not add unproved path
validity, child recovery, or a larger observer as a new target premise.
The source family, all 13 unconditional original cases, and both remaining
endpoint signatures are unchanged.
[Precise gate and next experiment](CAPTURED-WORLD-GATE.md).

## 21 November 2026 — separate retained-code bounds from finite observers

Preserve node-count and sort-support bounds through offsets by bounded
induction on their amount. Factor the existing rank-one replacement proof
to supply those bounds in arbitrary adequate finite helper models.
Construct and eliminate the helpers internally; their carrier sizes do
not enlarge the computed output allowance. Reuse the physical horizon,
quotation reserve and lookup reserve for the actual shifted declaration.
The resulting terminal-binder lemma derives its low normality, small
extended context and price guards.

Stop at the recursive source-family interface under the user's blocker
condition. Its one-insertion observation does not supply typing after a
retained prefix and a separated terminal insertion. A binder also raises
the prefix cutoff, so a cutoff-zero anchor alone is not a recursive
invariant. Do not assume unrestricted path validity: small lookup recovery
at intermediate contexts must be established from the construction.
The next invariant must support both composition and binder extension,
with actual subject/classifier images and source-derived finite bounds.
The original family and endpoint residuals remain unchanged.
[Exact gate and next experiment](CAPTURED-WORLD-GATE.md).

## 21 November 2026 — charge retained binders to original source rows

Quantify the support range in bounded induction on the number of available
original row labels. Charge `a+e` to the previous stage using the captured
original observer fixed before physical allocation. Track the destination
context enclosure at `d+k`, where `d` is inserted and `k` is retained.
This permits the original one-binder endpoint in the same observer.
Keep the computed term and classifier together under both shifts.

A world with an older physical root can have two separated insertions.
Their index action refutes a uniform single-cutoff composition. Represent
successive insertions by bounded reachability in the fixed observer. Keep
the cumulative amount and both actual shifted witnesses at each vertex.
Finite comprehension then gives path induction. The first instance proves
preservation of a literal sort from its original typing. For variables,
the physical prefix recovers its shifted declaration lookup in the small
table and a single arbitrary terminal query reads it in the destination.
This proves the required original guarded typing with a dependent
classifier. Use this physical-prefix and terminal-query test for dependent
binders too. It needs declaration images, small extended contexts and
price bounds at the intermediate physical state. An arbitrary virtual
insertion only maps lookups present in its own finite source table.
[Proof and remaining gate](CAPTURED-WORLD-GATE.md).

## 21 November 2026 — stop fixed-range replay at the computed binder case

Result-only provenance removes the need to carry mixed capsules as physical
state, but does not prove guarded typing INSIDE a captured source lambda. Its
computed atomic image needs one binder shift plus an arbitrary future prefix;
maximal d=e requests e+1 support. Existing child IH has only fixed e. The old
retained-world constructor also omits the computed FutureEntry branch. Do not
assume that branch has original typing or upgrade ordinary target typing by
an unjustified downward inclusion. See CAPTURED-WORLD-GATE.md.

Revisit quantified input/output support ranges and a proved source induction
potential before extending the global family. A finite least-typing stage bound
is only a proposed experiment. This is a blocker of the current route, not an
unattainability result. Stop new proof work here under the user's explicit
blocker condition; finish current verification and preserve the complete handoff.

## 21 November 2026 — lookup scopes instead of small-table Context

A normalized typing fact in O implies Wf in normal_table O, but need not
supply the Context query in syntax_table O at its smaller cut. Do not silently
assume that premise in the captured atomic append. Recover the needed lookup
scopes in the actual compact observer instead: allocate an original model at
SourceReserve.bound O, reconstruct its Context from ORIGINAL typing, promote
actual original lookup facts, and use the proved lookup-scope theorem. The
fresh model is eliminated. ScopeLimit(SourceReserve.bound O) is paid by the
EXISTING replay cost from reserve(O)<=m; no new worker bound is required.

MixedTelescope now has two instances of the same proof: the existing small
Context premise, and a bounded all-lookup-scope premise. Public original APIs
remain the literal false-mode definitions. Propagate that same mode through
supported-row and classifier-envelope append; use the true instance only
with scopes constructed from actual original body typing. This is a scope
interface correction, not an additional typing hypothesis or observer change.

## 21 November 2026 — recover grades at use; keep six source fields

The source-rank gate now compiles through the actual independently selected
captured phase and its compact worker; fresh table witnesses are eliminated
by CapturedIndexCall.rank_total. Preserve the same original small observer.
The returned-product theorem transports its SAME source sort/numeral witnesses,
and actual target product bounds recover their original numerical rank bounds.
No whole-classifier source sort or larger observer is required.

Use a six-field ungraded origin packet for result-only lambda provenance:
q/k/context/environment/original subject/classifier. Its literal supported
environment, classifier envelopes, live index and both actual replacements
are retained. Domain/codomain grades can be recovered when the returned value
is used at a classified product. Keep existing graded capsule APIs supported;
do not assume their original whole-classifier typing to initialize variables.
This does not settle arbitrary guarded-world re-entry or the fixed-range
family. The existing physical mixed-shift theorem consumes a smaller range.

## 21 November 2026 — recover source ranks through actual target grades

Do not require a sort for a lambda's whole product classifier in the smaller
original observer merely to initialize a returned capsule. Normalized lambda
inversion already supplies its original domain/codomain sort and numeral
witnesses, body typing and normality; LambdaComponents.expose now checks that
extraction. Transport those same witnesses with the existing scoped zero
product theorem, compare them with actual target product classification,
then restore their numerical bounds in the original exposed-lambda packet.
Check this route before strengthening original-image memory with extra grading.

## 21 November 2026 — respect the fixed future range in the main family

CapturedShiftPrefix.capture consumes 1+next_remaining<=old_remaining. The
existing FamilyChild deliberately keeps the same remaining range. Therefore
the checked physical mixed-environment constructor cannot simply become a
state-preservation clause of that fixed-range family. Investigate selective
RESULT memory: source normality rules out literal lambda application heads,
so only computed variable/application lambda outputs require capsules. Keep
original-image memory in state, already equipped with its binder transport.
Returned mixed capsules may then stay local to application evaluation. Their
guarded-world typing/re-entry still needs a proof; result-only placement does
not supply it. Preserve original sort/rank evidence in graded original memory
if small-model recovery would otherwise be required. This is a design choice
to check, not a theorem that the remaining structural clauses are finished.

## 21 November 2026 — charge captured indices to the physical tick

Store q<=k+tick, where k is the ORIGINAL captured source arity. A fresh
capture has q=k. Atomic append increments q and k; a physical target shift
increments q and tick. The existing original source-context bound pays k,
and the actual physical next-tick bound pays target shifts. This derives
Succ q<=visible(width,horizon) without storing a separate birth-history/age
coordinate. The checked live laws do not by themselves establish that every
future family/capsule carries them; add them when packaging the richer result.

## 21 November 2026 — rebase shifted rows at their actual new context

Whole captured-environment shift uses the actual target EnvShift, original
lookup witnesses and constructed literal Shift certificates. Identify new
classifiers by compact-worker functionality after zero replay. Advance and
rebase all existing prefix-support cases uniformly at the next typed context,
with the actual remaining range. No old-source typing of computed values or
next-worker result is a premise. Keep finite prefix/capacity guards explicit
until their physical-binder construction is checked. The public constructor
eliminates its temporary finite hereditary model.

## 21 November 2026 — share the envelope with captured classifiers

Keep an envelope for every actual zero-replacement classifier of an ORIGINAL
context lookup, at the same index q as the captured environment. The initial
identity has actual rows at width m, so the classifier envelope is derived
before widening to the reset allowance. Atomic append uses the actual
argument-classifier bound for the newest row and keeps every older row value
unchanged by the checked telescope law. Target Shift advances a classifier's
envelope one unit by its polynomial square bound. With Succ q<=m it fits the
same fixed reset allowance. Do not infer that bound from an arbitrary
classifier<=reset_width and then square it repeatedly.

Prepay a separate polynomial captured-shift operation from reset_width in the
compact selection. Its small table is constructed in EA and eliminated from
the public scope/normality/image-preservation theorem. Whole supported rows
still require original lookup scopes, direct zero replacement replay and the
already checked literal shorter-prefix rebase; do not treat these partial
results as completed physical-family preservation.

## 20 November 2026 — count target shifts in the captured envelope

Use an envelope index q independent of source arity. The original square
bound for actual EnvShift and the existing pairing exponent prove
stored(val m,q,E) -> stored(val m,Succ q,F). Atomic append spends the same
single unit. With q<=m this envelope initializes the same zero-entry profile
and reset reservation; no new value-budget iteration or birth-history
recomputation is needed. Source arity + elapsed target shifts fits the
already selected visible(width,horizon) carrier. Actual global age/horizon
coverage and whole shifted-environment semantics still require construction.

Generalize zero replay to consume an actual EnvShift and an independent raw
input width. The old mapped-environment operation is a specialization.
Rebase a supported row using FutureSupportedValue.all and then install its
computed future at the literal shorter prefix. Source/output normalized
observers share their actual table projections; no smaller-source Wf/typing
is introduced. Keep selective capture as already planned: source-normal
application functions are nonlambda, so literal original lambda clauses do
not require a recursively defined callable-closure certificate.

## 20 November 2026 — shared calls and finite returned certificates

Allocate source-prefix and terminal witnesses once for body and codomain.
Derive codomain normality in the terminal model from original body typing.
Compact-worker functionality identifies its returned value with the body's
classifier; sort preservation supplies literal classifier typing. Atomic
head reflection needs only the actual compact worker, scope and nonlambda
images. It does not require full rank-one replay funding at the reset width.

Returned logical certificates contain finite model records and actual
original source/context/grade/environment terms. Keep construction setups
with arbitrary selector functions out of those formulas; no functional
extensionality is needed to commute their logical renamings.

## 20 November 2026 — eliminate witnesses after compact recovery

CapturedCall's bounded input package consists of actual physical/funding,
original typing/normality, target prefix, captured atomic environment and
numerical range/horizon facts. Its compact result does not mention the fresh
source-prefix or terminal table codes. Construct those tables by the existing
EA ModelChoice and eliminate them only after compact recovery. The resulting
CapturedCall.total supplies no next-worker/provider premise. For the next
codomain call, derive its normality from original body typing in the paid
terminal model; do not require that normality query in the small original
observer when the existing typing proof has not supplied it.

## 20 November 2026 — keep the terminal observer out of stored call results

Use generic ZeroCompactResult to recover both actual zero replacements in
the CURRENT worker from the paid terminal result. It derives source scopes
from ORIGINAL typing, uses the existing raw reserve/profile and preserves all
output typing, normality and head-change fields. CapturedPrefix.compact now
returns a formula independent of the fresh source-prefix and terminal table
codes, enabling their EA witness elimination. This does not yet preserve a
returned original closure through physical binder history.

Use an actual EA width<=visible bound in the call input package. A native
setup-size equality is unnecessary once that inequality has been derived at
the real root. Explicitly instantiate width_carrier and reserve at the known
setup; backward inference from a large carrier expression caused three
60-second feedback timeouts despite fast arithmetic tactics.

## 20 November 2026 — prepay captured typing at the current target prefix

The original target budget did not explicitly pay a captured zero-call's
terminal typing/normality observers. Include ReentryCarrier.target in
FutureObserverChoice.input_at, computed from the original worker, its shared
base, the global data/helper reserves and the existing input floor. These
inputs precede target allocation; no target model feeds the clock or horizon.
This changes the finite target carrier, not a PTS rule, typing relation or
semantic assumption. PhysicalRoot additionally prepays the small original
source-prefix reserves for the two original observers, also before horizon
selection. Do not use the entire enlarged target source bound as the new
original source bound.

Use the actual destination observer as the zero frame's classifier observer.
A smaller fresh source prefix is compared numerically with the already
allocated target prefix. AtomicSource reindexes supported rows using their
proved nonlambda images, retaining every actual lookup/replacement/support
certificate. ZeroPrefixReady constructs the binder provider from finite model
and numerical facts; no completed next-worker theorem is supplied.

## 20 November 2026 — retain the exact affine budget across restarts

The affine value composes with one extra step. Its coarse elementary upper
bound does not: restarting with a previously bounded affine value as the new
base would charge an extra exponent. Use the exact value in data_limit and
prove its data/update laws directly. Keep the old upper-bound theorems for
external elementary estimates; do not use them to fund nested restarts.
RestartReserve derives existing helper coverage from elapsed/local horizon
arithmetic. RestartState uses a parent's proved clock envelope and one
polynomial joint step to add the bounded original context to the current
destination context. PrefixInitial.from_numerical consumes that actual state.

ClosureBinderBudget proves the original-arity exponent profile and its data
bound within the existing reset reservation. These are numerical deductions;
actual captured-call construction, table capacity and family preservation
still require proof. The captured source prefix must retain a small original
source bound; reusing the large target prefix as the source would overcharge
SourceBase and SourceData.

## 20 November 2026 — reserve prefix models independently of the local horizon

A captured body consumes the current target prefix; allocating another target
observer would reintroduce the earlier size/horizon problem. Decouple the
prefix tables from the local induction horizon. SupportedPrefixCapacity gives
three numerical guards, and the shared binder implementations now consume
those guards on arbitrary original prefix parameters. Old selected-model
interfaces instantiate the same guards. The output table and bound identities
remain explicit where the literal target typing is required; model inclusion
in the opposite direction is insufficient.

Use the captured environment's exponent envelope to initialize the local
zero-worker profile. Its full code bound is too coarse as a new entry-size
coordinate. PrefixInitial.from_profile accepts the actual numerical profile;
the initial-profile proof and the raw-data comparison must still be derived
from the original stored envelope and the fixed budget.

## 20 November 2026 — capture both replacements at one allocated environment

ClosureStart uses the actual allocated identity/map for supported atomic rows,
subject replacement, classifier replacement and the original-arity envelope.
Classifier replay derives its normality from original typing in the funded
identity model; it does not require that query in the smaller original model.
ClosureCapture preserves the original lambda/classifier witnesses supplied by
RetainedSourceClassifier, and VariableCapture instantiates it at the physical
variable consumer. No independent closure witness is supplied.

The computed classifier has the same fixed sibling bound as the subject,
using its actual compact replacement. Share subject/classifier source-scope
and value proofs. ClosureEnvironment.append then derives the actual extended
supported atomic environment and its stored envelope at one reset width.
It still consumes the actual domain replacement, original context scope and
current output-world guards; body computation, returned closure provenance
and binder/family preservation are separate remaining deductions.

## 20 November 2026 — reuse provenance and keep one closure value bound

ReturnedProduct/Origin must consume the target-only scoped provider when used
with the new identity construction. Their shared implementations now support
both modes, retaining all old APIs. RetainedSourceClassifier already recovers
the changing classifier by actual offset construction and typing uniqueness;
do not store a classifier history under binders. Its original typing also
supplies normality/scope in the already funded identity models. The original
observer need not itself contain a classifier-normality query.

Repeated atomic append should use one value bound and track the ORIGINAL
source arity. FusedClosureBudget proves the resulting pair envelope stays in
the existing reset width. This is a numeric lemma, not closure preservation:
actual environment witnesses must carry it, and binder movement still needs
proof. An arbitrary shift need not preserve a fixed value bound. Prefer a
closure's original birth context and offset data, or prove a suitable shifted
bound before choosing another representation.

Source normality makes an application's source function nonlambda
(JointBetaInputs.source_not_lambda). This suggests requiring closure capture
only for a nonlambda source that produces a lambda. Direct source-lambda
clauses then need no stronger mixed-environment closure claim. This selective
family invariant is a design direction, not a completed induction.

## 20 November 2026 — allocate at the original range, append at the local range

The identity map uses the full original prefix range; a computed child's
future typing uses the remaining local range. Do not enlarge the child's
future-typing domain or recompute the identity at an insufficient amount.
`SupportedEnvironmentReamount` proves restriction of existing support when
the amount decreases. Prefix states, offsets, witness bounds and model tables
are unchanged; only the future universal guard is weakened. The local append
constructor applies this restriction before interpretation and extension.
The original append shares its input arithmetic through
`inputs_from_environment`; it retains its public interfaces.

Computed-child support needs only the compact worker's inclusion in the
prefix source carrier. The stronger crossing bundle remains useful for other
operations but is no longer required by `support_from_input`.

## 20 November 2026 — fund identity once and append at the existing reset width

PhysicalRoot.basis now charges the fixed identity-model reserve of each original
observer. `OffsetIdentityBudget.environment` discharges the earlier numerical
basis from actual selection; its models are constructed internally. The reserve
does not depend on a later prefix observer or on a recomputed closure classifier.

Keep identity replay's budget separate from the append's witness allowance.
The existing rank-one reset width already covers an atomic computed argument
and its environment extension. Raw replacement's literal size includes the
required lookup and environment bounds, so the reset price also pays those
heads and zero replay. `SupportedEnvironmentWidth` changes only existential
witness bounds; it does not enlarge the prefix worlds. `construct_at` shares
the append proof and preserves the old equal-budget interfaces. Actual child
support/context/grade guards still need physical-family instantiation.

## 20 November 2026 — reserve original data and bound actual offset values

Keep replay budgets separate from the later observer's table size. Requiring
`offset_bound P <= m` in identity entries and the domain append was unnecessarily
strong. Construct a second offset with the original scoped-input envelope in
the SAME offset model; scoped uniqueness identifies its value with the accepted
one. The map allowance already covers that envelope. This replaces the large
table comparison by the ordinary map-base/source inclusion. No source term,
typing rule or worker relation changes.

The old rank-one replay price already contains all three zero-replay reserves.
Identity model existence uses the existing five-request positive-model telescope.
Its finite numerical reserve depends only on the retained original observer;
charge it before choosing the map/worker/prefix horizon, never from the later
prefix observer itself. Full physical instantiation is the next obligation.

## 20 November 2026 — reuse offset replay for domains and atomic environments

A lambda domain need not occur in a source context lookup. `OffsetEntries.Core`
therefore makes lookup/reflection optional while keeping the SAME bounded
induction and actual map/offset witnesses. `Ranked` and the original public
API select lookup mode. Rank-zero identity replacement uses replacement-only
mode; no artificial context entry is introduced. A local consecutive-variable
table proves the mapped identity's non-lambda property and is then eliminated.
`SupportedAtomicInterpretation` uses only destination-prefix interpretation;
the non-lambda property discharges the conditional source classifier. Allocation
retains identity/map evidence until domain replacement and argument append are
proved, then hides both local witnesses. These are constructed environments
under explicit guards, not proof that the physical selection funds every guard.

## 20 November 2026 — one offset induction for ranks zero and one

Keep `FusedFutureOffsetEntries` as a shared bounded induction. `Ranked`
selects zero/one and the existing public interface selects one. Rank-zero
replay uses the same actual shift and a separate explicit reserve; it does
not inherit rank-one replay as though the ranks agreed. Identity images
use literal variable support from the existing prefix lookup map. That
support can be rebased at the current context without an earlier typing
observation. Identity lookup and classifier replacement are constructed by
the existing identity theorems, not assumed as new environment tables.

## 20 November 2026 — read memory from the accepted binder output

Do not add the seventeen temporary worker tables to the recursive family or
change existing binder packages merely to preserve source memory. Construct
the existing bounded worker again inside the deduction, recover its actual
shift and memory, then use EnvShift functionality in the accepted output
model to identify the environments. `RetainedLambdaMemoryReturn.allocated`
and `FusedFutureMemoryBinder.returned` implement this with the existing
resource guards. The small original observer stays fixed, and the classifier
is recovered only when used, by actual offset construction and typing
uniqueness. Returned functional closures still need their source body and
captured atomic environment; a pure offset certificate is not that invariant.

## 20 November 2026 — use root scope and retain the original observer

Target-root Wf in the old source model was stronger than binder construction
uses. The extension body consumes only root scope; the actual retained context
has that scope and output-model Wf. Scoped entry/provider variants prove the
same literal states and preserve the old interfaces. They consume actual
supported rows directly rather than require their typing in an earlier model.

The recovered whole-scope observer is still too expensive for the existing
prefix horizon (`RetainedOriginHorizon.no_same_horizon`). Do not try to pay
that bound by enlarging the same self-dependent selection. The actual single
root already has typing and normality in its original target observer. Keep
that observer and subject provenance under shifts. Only functional images need
such provenance; fresh variables discharge the condition by their head.
Remember the subject offset, not a second changing classifier: original typing
and uniqueness can recover classifier agreement when the certificate is used.
This is being integrated; it does not yet construct the returned-origin family
or discharge the application cost.

## 20 November 2026 — reflect actual output normality to the retained origin

Retained support supplies an earlier typing and offsets, but does not carry
earlier normality. Recover that fact from the actual computed normal output:
`OffsetNormalReflection.reflect` performs bounded source-code induction for
Normal/AtomicNormal jointly. Scope is retained literally; the observed output
may be normal at any depth. The destination normal-query bound uses only the
source scope carrier. `RetainedNormalOrigin.construct` chooses the resulting
least table before opening the bounded original subject/classifier witnesses,
then puts both the old typing and reflected normality in that table. This
avoids inferring an earlier typing from final-model typing or assuming source
normality. The final-model budget obstruction and returned-application gate
remain unchanged.

## 20 November 2026 — do not reset from the final observer into itself

The five original application IHs now construct actual bounded computed
witnesses. Worker functionality aligns their dependent classifiers and
preserves their guarded typings. These results live in the fixed final
observer. `ArithmeticFusedRankOneRoomOrder` proves that the existing literal
reset budget strictly increases the source normal carrier, so those typings
cannot simply serve as inputs to the same final observer's reset wrapper.
Larger result allowances do not repair that ordering problem.

Investigate the actual retained origins before changing the family: retained
support is either an earlier fixed typing plus two offsets, or a fresh
variable. A lambda excludes the variable case, and offset inversion recovers
the original lambda head (`ArithmeticRetainedLambdaOrigin`). The next proof
must carry this origin through a return and construct the zero-rank
environment at the current context. Those obligations are explicit; a final
typing does not supply an earlier typing. This is a restriction on the
attempted wrapper instantiation, not an impossibility claim for the goal.

## 20 November 2026 — close actual binder witnesses before rule clauses

The guarded binder path now uses the existing bounded computed result and
worker functionality to identify its two witnesses. Its guarded typing is
attached to the same witnesses without a second worker query or increased
allowance. The family IH supplies only actual ORIGINAL typing premises.
`BinderExecution.execute` eliminates the domain, worker/shift and child
witnesses and constructs the product/lambda parent. `BinderReadback` then
identifies the rule's readback annotation in the fixed source reserve.

The fixed target-root Wf theorem is carried explicitly in `FamilySetup`;
`PhysicalRoot.target_wf` already proves it at initialization, and physical
binders preserve its root context. It is not derived from current-prefix Wf
alone. `FamilyContext` and `BinderInputs` share transport through witness
scopes; they contain model, numerical, source-typing and actual IH premises,
not a generic recursive provider or target-result assumption. The bounded
family's accepted-frame condition is unchanged. These local results do not
yet close captured application, either exact residual, or Step 2.


## 20 November 2026 — share the original-table family induction

`ArithmeticTypedFamilyInvariant` factors the remembered typing-query
property, equality transport and recovery of original premises. Its concrete
signature contains syntax and proved action laws only. Rank-zero and future
instances supply every field, preserving the old public rank-zero names.
`ArithmeticTypedFamilyClosure` shares original-head recovery and finite-table
induction. Its concrete leaf instance supplies the proved non-critical
branches; product/lambda/application closure remains an explicit gate.
These records introduce no axioms or assumed semantic totality.

The future family quantifies over sixteen coordinates. `FamilyInstance`
identifies them with canonical physical frames (`tick = passed` literally),
and `FamilyBounds` obtains their numerical bounds from the actual frame and
bounded table/storage/insertion constructors. `FamilyChild.run` consumes the
existing retained allocation and ORIGINAL child typing, preserving the same
observers and future-query range. The gate is not yet proved.

Use established worker functionality to identify bounded constructor outputs
with the actual computed children. Do not rerun a constructor merely to
recover its literal output, or enlarge the allowance for that purpose.


## 20 November 2026 — reserve source normality before the horizon

`BinderChoice.source` now contains the original syntax/normal bounds and
`TypingNormality`'s explicit scope and normality reserves, all computed from
the original origin parameters before choosing the horizon. Induct on the
ORIGINAL origin typing table, promoting its premises into the reserved
physical source table. `SourceNormality.classifier` derives their classifier
normality there. Induction over the larger table would demand another
normality closure of itself; that is not the argument. The earlier
`src_normal`-induction proposal below is superseded, while its physical
arity/depth charging theorem remains useful on promoted original premises.
The retained-root/binder compatibility check passed after replacing the
root's two old Add-bound inclusions with the proved reserve inclusions.

## 20 November 2026 — derive ordinary prefixes from guarded typing

The preselected frame already pays the guarded zero-cutoff insertion laws.
Construct its insertion table at each ordinary future amount and specialize
the guarded conclusion. `GuardedPrefixes.ordinary` and
`GuardedCompletion.result` derive the ordinary-prefix field for the actual
computed output pair. Thus the main induction need only construct the
ordinary computation and guarded typing, then complete/rebound that same
pair; it need not prove an additional all-environment future invariant.
The existing computed-entry public certificate is retained.

## 20 November 2026 — attach guarded typing to the actual output pair

The induction conclusion retains one bounded subject/classifier pair, its
existing compact and target computation certificates, ordinary future
typing and guarded future typing. The leaf constructors establish this
stronger result. Variable lookup replay and worker functionality identify
both outputs; they are not separate existential witnesses. Binder domains
use low normality and an internally constructed identity-readback certificate
for their actual computed annotation. The selected observer's existing
numerical quotation capacities pay this step.

When transporting a witness formula, preserve its proof context. Rewriting
inside a `derives` hypothesis also rewrites a matching witness assumption in
that context; a small generic transport over an abstract context avoids the
resulting large, unsuccessful conversion.

## 20 November 2026 — preserve a constant query range and actual support origins

Use a total horizon `h` covering both the ORIGINAL source-table bound `C`
and the selected future-query range `e`. The original child typing proves
`passed + 1 <= C`, so `C + e <= h` preserves the entire range after entering
a binder. Do not charge the enlarged classifier observer back to its own
horizon. `FrameWindow` constructs the newly selected insertion table.

Ordinary computed prefix support does not by itself imply guarded support:
the guarded target context can exceed the ordinary seed. Preserve the
stronger origin information actually generated by root initialization and
retained binder shifts. Parameterize the shared environment/replacement
constructors by the support choice, keeping the old full-support public API.
This must construct the retained certificate; it is not a new semantic
premise for the final theorem. General computed-entry insertion remains a
separate obligation where genuinely needed by a beta environment. Prove the
actual rank-one endpoint before extrapolating this restricted invariant to
the uniform rank construction.

## 20 November 2026 — keep the depth charge in the original source table

The classifier observer grows with the selected horizon. Using its bound to
choose that same horizon would be circular. Induct over the original
`src_normal` table at `BinderChoice.source origin` and promote each premise
to the classifier observer only when executing it. The original child
arity pays for the next physical tick; `tick = passed` is preserved at every
actual binder return. The canonical depth and leaf constructors check.

## 20 November 2026 — use actual typing premises across supported frames

The five application child results must be local induction hypotheses;
`child_cases` quantifies over too many unrelated source observations to be
the induction interface. Use the actual least normalized typing table,
whose application rule already contains all five typing premises. Hidden
classifier premises need no comparison with the subject's syntax code.

Keep each premise's classifier fixed and quantify over eligible bounded
frames. Within a frame the recursive result covers the base and actual
mapped typed prefixes only. An unrestricted generic target-environment
property is available as an adapter, but must not be assumed or treated as
proved. `ArithmeticFusedFutureTypedInvariant.spec` is the narrower bounded
interface; `typed_run` consumes it with the existing physical binder guards.
The actual context code pays for binder depth in `ArithmeticSourceContextBinder`.
The new APIs and shared resource proof preserve the old proper-subject API.
The remaining task is to derive this invariant and all its finite witnesses
from source typing, not merely postulate the local results.

Dune must not parse archived verification workspaces as live projects.
Exclude docs from root project discovery; leave all production libraries,
checks and archived evidence intact.

## 20 November 2026 — derive rank-one normality from the captured history

The capture certificate contains `Succ k <= r`; at `r <= 1`, EA derives
`k = 0` and identifies all three captured terms with their final digits.
Recover the callee's actual product grades from the original source, infer
that the domain grade is zero, and derive atomicity of its typed argument.
The existing atomic-substitution observer then proves normality, which the
original 3,413-row intermediate checker can recover. Keep the old
`at_digit` interface and add `from_children`, which discharges its normality
premise. No reserve or PTS rule changes.

Use the actual final row for the one-round application split. This gives
either a nonlambda head or a scoped capture without first assuming the
result normal. Combine it with the grade-zero endpoint. The resulting
`at_most_one` still has an explicit child-typing provider; it does not close
the bounded typing induction or Step 2. [Proof](../../theories/self_consistency/ArithmeticCapturedRankOneDigit.v) ·
[History split](../../theories/self_consistency/ArithmeticRankOneApplicationCases.v)

## 20 November 2026 — first end-to-end test of the remaining induction

Use the original rank-at-most-one application and beta endpoints to test the
proposed secondary descent through a retained lambda. The test must derive
the child typings, adjacent rows and costs from the source. Re-estimate at
that point before extending the construction to symbolic successor grade.
Check the first-order H formula interface in parallel when work resumes.
The final export can reuse the closed Hilbert correspondence once MM0 has a
concrete proof of original typing for the quoted witness. [Roadmap](../../theories/self_consistency/README.md#roadmap-to-the-internal-consistency-proof)

## 20 November 2026 — use a guarded substitution and the original source reserve

A nonlambda operand can be used in the rank-zero environment at every formation grade. Use two calls to the complete worker for the body and its dependent type. Compare their raw outputs with the two actual checker substitutions, then use the fixed-point property of normal forms on both residual histories. This proves both endpoint normalities. A genuine lambda operand must still respect its recovered component grades.

The old bound of 4,096 on the fixed window underestimated the literal source rule code. Three nested pairs already bound 16,384 below that code. This pays for up to 16,000 additional rows after the final sweep digit, using exactly the original reserve and schedule. The numerical price of a guarded worker is independent of the chosen model table witnesses. The source template has height 4,781. Adding the 3,669 rows for the intermediate checker gives 8,450 for a captured return. Charge both directly to the same original reserve. [Original reserve](../../theories/self_consistency/ArithmeticGuardedSourceReserve.v) · [Witness independence](../../theories/self_consistency/ArithmeticGuardedArgumentBounds.v)

At a neutral application head prove only the formation of the substituted codomain. At a captured call, follow the actual returned classifier into the next row. If a nonlambda body returned a lambda, the old row already supplies the typed returned classifier and its numerical sort; the neutral-spine induction bounds that same sort. Transport its typing to a common observer to compare both grades of the next product even when the two rows live in independently chosen checkers. [Codomain formation](../../theories/self_consistency/ArithmeticGuardedCodomain.v) · [Cross-row grades](../../theories/self_consistency/ArithmeticGuardedReturnedGrade.v)

## 20 November 2026 — pay for the binder telescope once and follow the actual application row

For a lambda and its product classifier, follow their common reduced annotation. Every extension spends one proper source subterm and keeps both context codes in a fixed elementary envelope. Allocate the offsets of the argument and its classifier once for the whole descent. For an application, compute the function and argument histories at the parent's original final digit. A contraction is witnessed by the function, argument and result digits in the same actual row, with strictly fewer rounds remaining. A separate persistent grade obligation controls its newly exposed binder. [Context descent](../../theories/self_consistency/ArithmeticProjectedContextDescent.v) · [Fixed observer](../../theories/self_consistency/ArithmeticSourceBinderOffsets.v) · [Exact alternative](../../theories/self_consistency/ArithmeticApplicationHistoryCases.v).

Use the context code in the original typing row to bound nested binder depth. Extract a hidden classifier's input size from that same row. Its offset substitution and passes can use a common terminal digit independently of the depth. For a call to the newly bound variable, construct its shifted lookup before comparing the caller's component grades with the original declaration. The grade of the whole product alone loses this information. [Context bounds](../../theories/self_consistency/ArithmeticSourceContextBudget.v) · [Classifier computation](../../theories/self_consistency/ArithmeticProjectedClassifierHistory.v) · [Component comparison](../../theories/self_consistency/ArithmeticFreshProductGrades.v)

Compare the concrete output decoration of each substitution with the concrete decoration observed at the later call. Agreement of the entire copy follows by bounded induction over the original labeled term and remains valid in independently allocated graphs. A replacement lambda carries both component grades from the same derivation as its selected variable's product declaration. Any further descent must preserve the link to that particular caller and its dependent context. [Copy agreement](../../theories/self_consistency/ArithmeticStampCopyFunctionality.v) · [Selected call](../../theories/self_consistency/ArithmeticSelectedCallDecoration.v)

Test the rank of a substituted argument when it exposes a lambda. Older entries in a single-substitution environment are variables. The selected entry carries a conditional bound in the environment's defining formula. This allows the same constructed zero-rank worker to handle a nonlambda of any formation rank. For a function returned by a previous application, run the body and its classifier through the same environment and compare the literal worker rows. [Single-substitution environment](../../theories/self_consistency/ArithmeticFusedSingleFields.v) · [Previous application](../../theories/self_consistency/ArithmeticFusedReturnedApplication.v)

## 20 November 2026 — discharge the original beta clause from two typed endpoints

Use the two histories that the source deduction already selects. A source-rule adapter derives the complete conclusion from normality of each endpoint, typing of the first at the second, and typing of the second at the prescribed sort. Recover outer variable declarations using the raw context premise and the tree allowance supplied by this exact source rule. For retained lambdas, use typing inversion to choose the original codomain before comparing the two raw substitutions. [Adapter](../../theories/self_consistency/ArithmeticSourceBetaEndpointRule.v) · [Context selection](../../theories/self_consistency/ArithmeticFundedDeclarationLookup.v) · [Classifier origin](../../theories/self_consistency/ArithmeticRetainedProductOrigin.v)

Use the same bounded induction to project both children from an actual product or lambda history. Both projections retain the original length even for skipped normal children. Equal starting terms and equal lengths synchronize any two greedy histories by pass functionality at each adjacent digit. This gives the same normalized domain for a lambda and its product classifier. [Shared projection](../../theories/self_consistency/ArithmeticGreedyProductExposure.v) · [Synchronization](../../theories/self_consistency/ArithmeticParallelHistoryLockstep.v)

## 20 November 2026 — preserve one decoration under substitution

Use one decoration for every declaration visible in a typed normal term. Under a binder the same body decoration certifies the new index zero and all inherited indices. At the first beta contraction this gives the raw substitution an elementary certificate at the actual domain cap. Its subject has the codomain's inferred grade and its classifier has grade zero. A checked typed example admits a different assignment that respects variable binding and fails at the second contraction. Later passes must retain the product information from the original typing. [Joint initialization](../../theories/self_consistency/ArithmeticGuardedStampInitialization.v) · [First contraction](../../theories/self_consistency/ArithmeticSourceContractumGrades.v) · [Typed counterexample](../../theories/self_consistency/WorkerBodyTypedRankMismatch.v)

## 20 November 2026 — retain the grades of both components at a generated beta head

An application typing gives separate sort witnesses for the domain and codomain of its function. Use their numerical maximum with the domain incremented by one as the requested function grade. A sort and a sorted classifier supply the other two forms of grade evidence. EA recovers the exact maximum when the product classifier is normal. For a created beta head, the argument's grade must match the captured binder and the result grade must match the body's classifier. Independent reduction histories of two product classifiers can survive different numbers of rounds before their components are compared. [Three grade cases](../../theories/self_consistency/ArithmeticRankStampRequest.v) · [Arithmetic product projection](../../theories/self_consistency/ArithmeticGreedyProductExposure.v) · [Beta grade comparison](../../theories/self_consistency/ArithmeticGreedyBetaInterfaces.v)

## 20 November 2026 — retain the intermediate typing observer

A fresh neutral head applied to higher iterators can acquire an arbitrarily large intermediate classifier even when the whole normal term has type U0. Rank and original typing evidence matter in any bound for this operation. Keep the accumulated typing certificates in a common larger table through consecutive arguments, and perform the two actual substitutions in the earlier computation table. Endpoint comparison is available independently of these choices once an actual readback certificate and a funded normal endpoint exist. [Input code bound and counterexample](../../theories/self_consistency/NeutralClassifierTowerObstruction.v) · [Mixed telescope](../../theories/self_consistency/ArithmeticFusedMixedTelescope.v) · [Endpoint comparison](../../theories/self_consistency/ArithmeticReadbackIndependentEndpoint.v)

## 20 November 2026 — compare greedy passes through one optional development

An optional development may contract the application when the developed function is a lambda. This choice gives a triangle with the literal bottom-up greedy operation on the original annotated terms. Applying it twice gives monotonicity, so every term in a supplied path can be mapped independently through the funded rounds. The readback length contributes no tower levels to the bound on an intermediate term. The finite arithmetic graph uses the original substitution checker for its beta clause. The separate contextual graph supports composition of weak steps and readbacks. [Native triangle and endpoint](../../theories/self_consistency/WorkerBodySuperdevelopment.v) · [Finite superdevelopment](../../theories/self_consistency/ArithmeticSuperdevelopment.v) · [Common contextual graph](../../theories/self_consistency/ArithmeticBetaObservations.v)

## 19 November 2026 — price data separately from pass certificates

Choose the finite pass tables once at the segment maximum and lift each locally constructed pass into that common graph. The two external relations of the pass program are the normalized-table test and original raw substitution. Their joint inclusion gives an actual edge at the larger bound. Only the next term and its scope depth enter the per-round charge of 26 tower rows. Store the exact count in the existing reverse-digit history format, whose row $k$ records the pass from digit $k+1$ to digit $k$. The concrete table interpreted by these rows is the least parallel-pass table. [Joint enlargement](../../theories/self_consistency/ArithmeticParallelPassShared.v) · [Arithmetic induction](../../theories/self_consistency/ArithmeticParallelRounds.v).


## 19 November 2026 — transport successful runs and bound entire passes

Use the literal worker label's opcode, rank and unmodified tuple tail to raise every success by a common additive offset in one least-table induction. The pair bounds supply one elementary carrier enlargement for the complete run. Compare successful runs at unrelated ranks in a freshly constructed common observer at the sum of the ranks. For arbitrary functional arguments, estimate both generated siblings and their dependent classifier using their common inputs and a typed sequence of bottom-up parallel sweeps. The finite worker still needs evidence of its recursive calls. [Checked grade induction](../../theories/self_consistency/ArithmeticWorkerGradeTransport.v) · [Typed comparison](../../theories/self_consistency/WorkerBodyParallelSiblings.v)

## 19 November 2026 — share the domain observation in both binder rules

The original child-list code pays for the domain interval and the under-binder interval independently. Select the intermediate finite tables from the supplied tower and extend the same normalized context with the observed domain in both typing and equality rules. Reserve the final rows for the finite readback and typing queries. Application uses the same interval for its independent children. Beta shares the binder schedule and retains a cubic reserve for simultaneous substitution into the subject and classifier. [Binder construction](../../theories/self_consistency/ArithmeticSourceBinderRows.v) · [Beta reserve](../../theories/self_consistency/ArithmeticTypedSourceBetaReserve.v).

## 19 November 2026 — normalize both sides of the original judgment

Use a single bounded source induction for typing and equality. Each raw endpoint and classifier reads to a typed normal representative. Actual original scope and substitution certificates suffice for raw readback, including the codomain of dependent application. The binder case extends a normalized prefix by recovering the shifts of the original declarations. Preserve the common upper bound supplied by the actual child list so sibling computations can use adjacent intervals. The witness guard in the exact relativized sentence funds the original table and further heights through its own tower. The binary-length estimate remains available independently. [Window invariant](../../theories/self_consistency/ArithmeticSourcePacketWindow.v) · [Trace witness](../../theories/self_consistency/ArithmeticTraceCutWorkspace.v).

## 19 November 2026 — recover the resources from the accepted tree

The object-arithmetic source induction follows the sixteen original rule matrices. The binary length, original checker model and supplied tower refer to the same accepted proof. Preserve the child code and the strict parent bound when extracting each induction hypothesis. Quantify typing and equality coverage over a normalized prefix so the empty context can start the terminal proof directly. Equality packets share both a term readback value and a classifier, which allows conversion and transitivity to retain the original typing judgments.

A generated beta call needs the body and codomain at its smaller input digit. The larger output digit pays for the two substitution results. The fixed query reserve pays for installing these results in the worker table. These are separate resource obligations. [Source induction](../../theories/self_consistency/ArithmeticSourceTreeInduction.v) · [Generated call](../../theories/self_consistency/ArithmeticWorkerBodyHeads.v).

## 19 November 2026 — distinguish ordinary reduction from a change of typing premise

Use the address of the actual partial call in a reduct of the accepted binary subject to recover both typing certificates and their open declaration environment. This pays for generated applications of arbitrary size and for all earlier sibling reductions at once. For a hidden restart retain the equality identifying the previous packet's checker output with the next worker's starting certificate. If its successor needs a fresh cache, the literal reflexive conversion witnesses that choice. The rank-2 family invalidates a strict rank debit at each product exposure.

For the joint induction, attempt a common bound on all premises of the same normalized derivation at fixed worker rank. A fresh declaration or a substituted body must carry its own verified origin. The candidate place to debit a strict worker-rank decrease is the lower-rank body call in dependent application. The theorem constructing a normal endpoint inside EA still takes a profile as input. [Costs, exact scope and next obligation](verification/combinatory-goal5-classifier-exposures-2026-11-19/CHECKS.md).

## 19 November 2026 — retain the typing evidence for each change of classifier

Use one profile for the original reduction history of a partial call. A beta step spends one unit of height and preserves its endpoint code bound. A source-field address ties this profile to an accepted binary proof. At a neutral dependent application use the actual codomain certificate. Its substitution has a typed auxiliary beta origin, and an entire sequence of already exposed products needs only eleven additional levels of tower height under the common input bounds.

A generated conversion can expose a new product. Carry the certificate through that exposure and bound its hidden premises before restarting the application argument. The typed family with visible size 4j + 3 and classifier size 8j + 5 rules out inheriting a common visible size unchanged. An explicit conversion node in the input already contains its target premise. A dynamically built node needs its own provenance argument. [Declarations and remaining obligation](verification/combinatory-goal5-partial-worker-origins-2026-11-19/CHECKS.md).

## 19 November 2026 — separate local state construction from global resources

The complete bounded frame initializes from actual original well-formedness and advances with the SAME four worker-model witnesses, both actual prefixes, numerical state and context bounds. Its interpretation derives prefix depth, context seeds and typing capacity from that state. Observing models/inclusions and the support-field bound remain explicit.

The next work must supply a source-derived bound for all lower-rank calls, rather than add further model wrappers. Ordinary memory safety uses `sorted_replacement` and `raw_substitution`, so its native size theorem cannot be an internal premise for the totality theorem being constructed. A simultaneous bounded argument or an independent rank-sensitive partial-computation invariant is required. Do not feed a common output ceiling back through an increasing lower-rank bound and claim closure. Do not charge finite saturation height as polynomial binary-source height. See the [exact dependency audit](verification/combinatory-goal5-internal-joint-state-2026-11-19/support/RESOURCE-GATE.md).

## 19 November 2026 — preserve actual prefixes and bound model storage

Construct the prefix scope model internally. Reuse the literal four-model matrix when enlarging its witness bound. Keep the resource counter separate from the number of binders; derive both context-length equalities and preserve actual prefixes. The local transition is not a global induction. Hidden normalized classifiers need not be subterms of the subject. A finite-table stage bound cannot silently be charged as a small source height, and the existing beta-body work theorem assumes its finite carrier. A source-derived bound or a stronger rank/resource invariant is still required.

## 19 November 2026 — construct the lift within independent reserves

Keep prefix depth d separate from worker iteration i, with d <= i and Succ i <= h. Reserve the two fixed-origin typing packages from the maximal additive helper bound and joint data ceiling. Recover declaration Code/scope/normality from actual replacement and the current normal environment. Construct and eliminate seventeen transport models; retain only four next-worker models and the actual small shift witness. Prefix extension requires actual declaration typing and numeral evidence; neither the extended prefix nor output typing is assumed. Make parameter-action equations explicit before converting large resource terms. The bounded joint induction and lower-rank beta-origin resets remain separate obligations.

## 19 November 2026 — separate additive helper growth from polynomial data

Include the actual destination carrier, environment-scope query and context extensions in recursive data; context fields have their own input envelope. The enlarged logarithm is still degree 64. Next syntax is old completion plus the new worker scope capacity; normality and entry bounds add only capacities of the new worker data. Strip the previous syntax field to bound the incremental allowance independently of all previous helpers. A fixed maximum-depth data ceiling therefore supplies one helper increment, accumulated as B + H*d. Construct the four actual least models at these carriers. Fixed-origin typing packages and observing models remain separate from this worker chain.

## 19 November 2026 — retain support through every source lookup

Assemble original Lookup views, including the fresh and shifted successor cases, into the complete supported environment. Recover observed Shift results from the actual replacement input bound and the proved quadratic output bound; no scope hypothesis or inclusion of the observing table is needed for this recovery. Preserve environment scope and normality for the same actual full-lift witness. Numerical/model readiness remains explicit until derived in the uniform induction. Keep the observing source model separate from the worker model and the two fixed-origin typing packages.

## 19 November 2026 — source classifiers retain fixed origins

Carry source classification separately from destination typing support. Preserve the original numeral/rank witness and original type-to-sort derivation, recording only its direct offset to the current source type. Interpret it using the actual source prefix and a constructed amount-specific context relation. Actual value shifts reflect lambda heads, while inserted variables cannot be lambdas. Intermediate classifier typing-model storage never becomes recursive data.

## 19 November 2026 — retain fixed origins and actual prefix variables

Separate entries with a fixed original typing derivation and direct subject/type offsets from newly inserted variables carrying actual numeral and lookup evidence. Derive origin type scope from its typing proof. Preserve both cases using the actual bounded-worker replacement and lookup outputs. To interpret at depth d below a reserved maximum, construct only the amount-specific context relation; reuse the other twenty-three helper tables and all numeric carriers. Source rank classifiers must use the analogous fixed-origin invariant. Do not feed helper-table storage into recursive data.

## 19 November 2026 — construct typing helpers at acyclic carriers

Use a dependent telescope of actual positive least-model certificates, including the direct-offset context relation. Derive every setup guard from explicit numeric carriers. A common storage term bounds all twenty-four tables and has fixed syntax-computed tower height. Its parameters include origin size, binder amount, worker completion cover and prefix floor; helper storage is not a new recursive worker-data bound. Keep field envelopes, model carriers and table-code storage distinct.

## 19 November 2026 — retain origin typing across binder lifts

Construct direct-offset successors from original Scope and actual Shift, then use Shift functionality to identify the output. Reuse origin typing through the checked direct-offset transport theorem; retain both subject/type offset evidence. Export worker shifts through explicit model inclusion. Fresh variables and full environment assembly still require their separate cases; this typed-entry theorem does not establish joint totality.

## 19 November 2026 — iterate the polynomial logarithm by an affine envelope

Use the existing affine iteration theorem on the logarithm of the data logarithm. The degree-64 worker update then has a fixed three-exponential uniform bound with structural depth in the bottom exponent. Do not iterate helper-table storage. Next reuse fixed origin typing and direct offsets through binders, constructing new offsets from actual one-step shifts before applying typing transport.

## 19 November 2026 — separate recursive data from helper table storage

Construct the seventeen literal models through RelativeModelTelescope. First choose recursive worker data, then syntax and iteration helpers; no helper carrier feeds back into data. The checked data logarithm is exponent-free of degree 64. Keep its single-exponential estimate separate from the coarse fixed-tower storage bound. Reuse the existing affine iteration theorem for repeated polynomial logarithms; do not iterate the helper-storage tower estimate through structural depth.

## 19 November 2026 — complete worker transport and reusable model telescopes

The worker induction now retains the actual source environment in its root state and uses polynomial output/recovery bounds. Helper models do not feed their capacities back into target data bounds. Factor dependent original/relative least-model construction through ArithmeticRelativeModelTelescope; the exact relative operator and external domain remain explicit. Next construct the acyclic numerical instance before asserting any uniform joint totality/resource result.

## 19 November 2026 — minimize the source-indexed root invariant

Retain the source environment code bound and actual arity/scope alongside the target depth representation. Obtain ambient context bounds directly from the accepted source call; storing them in the invariant was redundant. Recover normality scope into a polynomial model and use the actual Shift square bound in worker assembly. Root and lift helpers remain outside recursive data capacities. All three environment transitions are checked, but the full worker induction and its numerical model construction remain separate obligations.

## 19 November 2026 — restart depth at bounded beta roots

Recover the actual source Push environment scope, use its arity for the logarithmic identity bound, and construct a target Push at that bound. Preserve the root code bound separately from the carrier bound. Seed the existing iterated representation at depth zero; helper capacities never serve as recursive data bounds.

## 19 November 2026 — retain source arity through constructed lifts

Track actual source environment arity separately from ambient context size. Keep the root envelope in the existing iterated representation, with one initial-lift allowance. Recover temporary EnvShift certificates by literal head bounds into a prescribed worker, rather than including the temporary carrier. Actual output scope follows by construction and functionality. Full worker induction must still preserve this invariant, including beta-created roots.

## 19 November 2026 — absorb binder depth using the source environment code

Original polynomial pairing makes actual environment code doubly exponential in its length. Derive that lower bound by bounded code induction, then reflect exponential order inside EA. An exponential accumulated-depth factor is polynomial in the logarithmic source-code bound when depth is at most that length (or one larger).

Reuse the existing iterated representation and adjacency theorem to prove the cumulative code bound. No new finite iteration relation is introduced. Complete worker transport must retain its initial root code bound and derive depth control from original source data. The old ambient-context bound alone does not establish that control.

## 19 November 2026 — polynomial environment lifting in the prescribed worker

The literal GExtend pairing preserves the squared output bound, so environment-code induction composes polynomial single-Shift construction. Recover source EnvScope in an input-sized helper rather than requiring inclusion of its whole original carrier. Eliminate both temporary tables. The fixed interface assumes only actual original/worker models and numerical capacities.

For complete worker transport, distinguish context-depth bounds from code magnitude. EnvironmentMap/Alignment commutation already has polynomial query covers and should be reused. Rooted iterated lifting and hidden Replace/Apply/Substitute values still require one global bound. A polynomial single shift alone does not prove a polynomial bound for arbitrary repeated binder insertion.

## 19 November 2026 — polynomial reconstruction without carrier inclusion

Recover literal Positive/Natural and Scope/Shift certificates by their actual query bounds, independently of the source model carrier. Every recursive Shift head lies below its parent, including under binders. A temporary large model constructs the initial Shift and is existentially eliminated; only the polynomial destination and squared output remain. The destination logarithmic allowance grows by a fixed affine factor.

Next use the same squared-code invariant for actual environment lifting, then bound complete worker transport. These results do not yet bound all hidden worker values or close the global rank-sensitive induction.

## 19 November 2026 — polynomial single-Shift bound

The actual arithmetic code of every accepted single Shift output is at most the square of its input code. The original pairing absorbs squared children without a depth-dependent exponent. Positive successor codes satisfy the same bound except for code one; the variable constructor absorbs that exception. This is an internal EA deduction, independent of the model carrier and cutoff.

Use the polynomial inequality to sharpen construction/recovery before introducing a new guarded worker trace. Existing ShiftCallBounds already bound recursive queries by their literal parent, including beneath binders. Literal numerical-head recovery should remove the remaining exponential numeral capacities from Shift and Scope recovery. Complete worker transport and global rank-sensitive resource bounds remain unproved.

## 19 November 2026 — actual admissible prefixes and tighter shift bounds

Initial and typed prefix extension now derive the original Context, Code, Wf and direct-offset lookup map together. The existing insertion relation is realized from this invariant; no second finite prefix model is introduced. Raw prefix size and declaration scope still need the global resource argument.

The old replacement transport requires strict carrier enlargement, so it cannot directly prove same-carrier transport. Investigate a polynomial single-Shift bound using the actual numeral and pairing codes. A polynomial transport budget could be iterated in an affine exponent envelope without one tower-level charge per expanded binder. This is a proposed route, not a proved global bound.

## 19 November 2026 — fixed-model mutual typing and new readback witnesses

The typing induction retains the original source depth and all source, offset, context and destination models. Only its conclusion adds the fixed offset. Under binders, the context relation is lifted with derived Code guards; target Wf follows from recursive normalized-declaration typing. Transported ReadN uses a newly constructed bounded certificate, eliminated around the original typing constructor. Keeping the old certificate or changing a source index would be unsound.

For initial prefixes, carry the existing bounded lookup map in the joint invariant. Its identity and target-extension rules can be derived without another finite relation. Derive actual Wf from typed normal declarations. Same-worker replacement and the global resource envelope remain separate obligations.

## 19 November 2026 — recover serialization by actual code size

A large source Binary or Code model need not be exported wholesale. Bounded induction on the actual tree code reconstructs a small serialization certificate in a prescribed target model. The capacity depends only on that code. Apply this to offset declaration scope and context extension to discharge both binder Code guards, preserving the literal original judgments.

The next mutual typing proof keeps source, offset, context and destination models distinct and fixed at every binder. ReadN transport constructs and eliminates a new bounded certificate. No recursive premise is moved into a larger worker model.

## 19 November 2026 — source-dependent context envelope

A generic insertion base with Wf, Code and lookup transport is insufficient to guarantee all later binder queries fit one fixed carrier. Add an initial envelope indexed by the original context code and seed = source-context bound + offset-source bound. Derive the lifted envelope from actual offset totality/functionality; do not put the lifted envelope or target Wf into the lift rule. This yields source-dependent query bounds and avoids repeated growth of the carrier.

Original Code guards are still genuine obligations. Recover a small serialization certificate by bounded induction on actual Binary tree codes, allowing an arbitrarily larger source table. Then compose Code for context extensions using one raw-code capacity, before the mutual typing proof. Preserve the original judgments and their model identities.

## 19 November 2026 — fixed offset squares and mutual context transport

Prove ordered Shift/direct-offset commutation by numerical bounded induction. Offset-derived scopes remain in the same source/scope models; only one fixed shift model is used, so no model size is fed back into the next depth. Use this square to close the bounded original Lookup map under binder extension. The original Context certificate derives the required scopes.

Lookup transport alone does not prove target well-formedness beneath normalized declarations. Retain mutual Wf/Typing induction, following the existing ContextInsertion pattern: a verified base carries actual target Wf, and lifting carries offsets and syntactic guards without assuming the lifted Wf. The amount may be fixed externally to the context relation, simplifying its row code and keeping the bound uniform across cutoffs. Construct the relation and its admissible bases; do not postulate typing preservation.

## 19 November 2026 — derive offset readback from original ReadN

Use original ReadN to derive endpoint normality and a counted Standard evaluation. The fixed source Standard fact and actual offset fact bound all arguments of FixedStandardReadback.limit, so one syntax-derived constant-height tower bounds destination syntax, normalized models and certificate for every hidden count. Eliminate the count and the constructed auxiliary tables before exporting the result. For typing under binders, prove ordered original Shift/direct-offset commutation using offset-derived scope in the existing fixed setup; this avoids iterating the large TypingShift output carrier.

## 19 November 2026 — preserve normality under bounded direct offsets

Use the existing offset representation and adjacent original Shift theorem. A bounded EA induction proves both normality predicates in one fixed normalized table; only raw offset-data head bounds enter its capacity. For arbitrary prescribed destination models, construct one temporary normalized table, export initial normality, prove all offsets there, and reconstruct Scope and normality at the destination before eliminating the table. Source-scope and source-normality models remain distinct. Reuse count-preserving Standard offset and fixed ReadN reconstruction next; replacement traces still need their own uniform invariant.

## 19 November 2026 — reuse iterated environments for uniform normality

Keep the existing direct-offset/identity/append representation. Bounded EA
induction proves normality at every allowed depth, exporting actual scope and
adjacent EnvShift into one fixed normal worker model. Construct that model once;
its carrier and table budget has constant tower height independent of depth.
This avoids feeding a lifted environment's carrier into the next model setup.
Initial normality and source scope remain explicit. This proves neither typed
entry transport nor the envelope for beta-generated joint replacement work.

For typed entry transport, separate actual field envelopes from the old worker
carrier. Pure EnvGet already has a reconstruction theorem without model
inclusion. Reuse the old shifted-lookup theorem in one constructed temporary
worker, bound the result by the shifted list, and reconstruct it in the fixed
worker; eliminate the temporary table. Only actual field bounds control the
destination. Do not demand that a fixed worker contain a strict enlargement of
itself. The corresponding replacement/type-transport bound is still open.

## 19 November 2026 — retain worker identity through joint typing

Equal worker carriers alone do not identify least relations over different
original syntax models. The joint application proof now retains the EXACT
recursive worker table and uses the existing independent worker parameters in
TypedReplacementSyntax.point/result. Only typing and normality are exported.
An explicit raw-field envelope controls constructor heads and output bounds.
The unpromoted JointApplication/FixedWorkerModels drafts were withdrawn and
retained with their checks; no accepted theorem was removed. This is a local
case improvement, not the remaining uniform-envelope or joint-totality proof.

## 19 November 2026 — derive application typing and its destination capacity

ElementaryTypingApplication.universal consumes actual dependent naturality in the literal application rule. ElementaryTypeAlignment.universal/typing derives beta result-type agreement from actual substitution and ReadN functionality. ConstructedTypingApplication.universal constructs all four destination models and derives the root head capacity from source typing fields. ElementaryApplicationBudget.resource_bound gives a constant tower allowance for all destination carriers and table storage. Actual recursive typing, normality and replacement facts remain inputs.

Application typing consumes the proved dependent square. Source typing fields bound the root query and a constructed model package supplies the actual destination relations. Keep all four carriers and table storage in one fixed-height allowance, independent of hidden witnesses. This closes the local consumer, not the joint totality induction. For its structural phase, separate field envelopes from whole model/table carriers; rebuilding all carriers at every expanded node would not establish the original-length budget.

## 19 November 2026 — export dependent naturality into destination models

ElementaryReplacementSquare.universal and ElementaryReadbackNaturality.universal remove the old forward/history reservoirs. ElementaryNormalTypeNaturality.closed constructs quotations and the actual dependent substitution square using elementary capacities. ElementaryNaturalityResult.construct exports literal Substitute, Scope and bounded ReadN into the supplied destination models, eliminating all temporary witnesses. ElementaryNaturalityBudget.naturality_capacity derives one constant allowance from four original model carriers, independent of term fields and hidden certificates. Destination models and numerical guards remain explicit.

Transfer the actual original Substitute and Scope from the temporary common model using proved carrier inclusion. Bound the result term and readback certificate by their literal destination heads. This gives a direct interface for the literal application rule and beta-type alignment. The root application bound follows from actual source typing fields, allowing destination models to be constructed at a seed determined only by original carriers. No target typing, successful worker totality or source coverage premise is introduced.

## 19 November 2026 — cap the contractum count by its original carrier

ElementaryReadbackForward.closed eliminates the unknown normalization count using W+c. ElementarySubstitutionSquare.closed constructs actual reordered Substitute, Scope and bounded ReadN using the original transport. ElementarySubstitutionReadback.universal constructs and eliminates both common model chains around three actual input ReadN facts. Its capacity uses the original contractum normalized carrier, independent of hidden certificates. ElementarySubstitutionBudget.tower_bound gives one constant allowance for source, target, readback and model-storage capacities from seven original carriers. Destination models and numerical guards remain explicit.

The literal accepted ReadN head bounds its certificate by the original normalized carrier. Enlarge the counted Standard cap before invoking the square. Thus neither hidden replacement outputs, readback certificates nor helper tables enter its final capacity. Reuse this API for raw replacement and dependent type naturality; remove the old two tower segments and two reservoirs from those new interfaces. The original source judgments and actual operation certificates remain unchanged.

## 19 November 2026 — construct elementary forward readback

ElementaryForward.closed/construct constructs and eliminates all fifteen fixed forward/history helper models. It derives an actual bounded ReadN witness from the original ForwardState and actual source Scope. The bound uses only context, three term fields and two input path counts. ElementaryForwardCapacity.construct derives a uniform syntax-computed constant tower allowance. Destination models and their numerical capacity guards remain supplied; no forward/history reservoir is required.

Eliminate an unknown normalizing count i<=c after bounding all six forward fields by W+c in a common source carrier W. This replaces the old forward/history reservoirs in the substitution/readback square. Reuse the original substitution transport, functionality and scope proofs, and construct the two common model chains around the three actual input readbacks. The new destination capacity depends on source carriers and the input contractum certificate, not on a number of per-transition tower digits.

For large bound expressions, transform only the conclusion of an extracted witness with ordinary equality transport. Rewriting its explicit extended context can trigger expensive definitional comparison. No guard, assumption or theorem is weakened.

## 19 November 2026 — fold actual histories in fixed models

FixedHistoryStep.construct retains the actual continuation count and recovers Standard in one fixed carrier. FixedHistoryFold.closed/run derives bounded induction over the literal certified reverse-history rows. FixedHistoryInitial constructs the zero-count identity from original Scope. FixedHistoryReadback.closed/from_history derives an actual bounded ReadN witness in fixed destination models from original model, Scope, endpoint normality and history certificates. Helper models remain supplied for the combined wrapper.

For the combined wrapper choose a raw seed from the context and three term fields. The fixed forward and history carriers, and final readback bound, depend only on these fields and the two input path counts. Construct thirteen ordinary/relative helper tables in one telescope and two NormalStep tables separately; eliminate every helper witness. Preserve the original ForwardState and source Scope as the public input, with destination model/capacity guards.

## 19 November 2026 — initialize the fixed forward induction

FixedForwardIteration.closed/run proves bounded course-of-values induction with one fixed set of model carriers. FixedForwardAdvance preserves actual node/code entries for both terms, the affine continuation-work bound, both Standard paths and strict count decrease. FixedForwardInitial.initialize/run derives the invariant from original ForwardState, actual source Scope and raw bounds. No tower digit is spent per transition. The fixed models remain supplied for construction/elimination in the combined readback wrapper.

Keep the actual Scope evidence alongside numerical code envelopes. Initialization recovers source and target scopes, constructs node witnesses, transfers both Standard paths by data capacity, and recovers the same normal endpoint. Defer existential helper packaging until the combined history/readback wrapper so the same finite models can serve both inductions.

## 19 November 2026 — one fixed forward invariant

TermNodesCodeBound.closed bounds every accepted structural count by its annotated raw term. CountedForwardTransition.universal preserves the existing transition input and constructs both actual NormalSteps, the decreased source count, and the continuation bound b <= 1 + u*j. ForwardWorkEnvelope derives the elementary affine recurrence. No success or numerical premise is added to the public input.

Use separate fixed data and helper ceilings. Maintain actual node/code entries for both terms, elapsed plus remaining count <= the initial count, and the affine continuation bound. Lift each actual step into fixed helpers and recover both new Standard paths by their data bounds. Temporary model codes never enter the raw-term or continuation-work recurrence. The bounded induction and its initialization remain to be proved.

## 19 November 2026 — preserve forward work before fixed rebasing

RawNormalRecovery.closed/recover derives literal Normal/AtomicNormal transfer by joint bounded raw-code induction, using actual destination Scope and a data-sized query ceiling. BoundedStandardReadback.closed constructs and eliminates the common Standard chain and trace models. FixedStandardReadback.closed recovers its new ReadN witness in arbitrary fixed destination models; its certificate/carrier bounds depend only on context, source term and counted work. A syntax-computed constant tower allowance is proved. Actual source Scope, Standard and Normal acceptance remain inputs.

The old ForwardTransitionExtraction drops the existing continuation bound b <= one_step z j = 1 + z*j. Preserve it in a new compatible package. Bound every accepted TermNodes(u,z) by u via bounded raw-code induction, avoiding a count-uniqueness obligation. Then b <= 1 + u*j feeds a fixed elementary affine envelope. The actual fixed-carrier iteration still has to maintain both source and target node/code envelopes and recover their Standard paths; data-sized ReadN recovery alone does not discharge that obligation.

## 19 November 2026 — eliminate Standard helpers; reuse existing readback construction

FixedStandardRecovery.closed/fixed constructs and eliminates six helper models and exact source counts, returning literal Standard, original destination Scope and the output-code envelope. StandardRecoveryCapacity proves a constant syntax-computed tower allowance. UniformStandardBound.closed/bounded also constructs and eliminates the four destination models; its elementary code bound depends only on context, source term and counted work. Actual source models, Scope and Standard acceptance remain inputs. This is not normalization from typing.

Recover raw Normal/AtomicNormal jointly by raw-code induction, with actual destination Scope and a data-sized Scope query bound. Atomic constructors descend to strict children; the Normal atomic wrapper uses the atomic step at the same code. Bound both normality heads by their query constructors at the data ceiling, independently of old source carriers. Combine this allowance with StandardRecoveryCapacity in one common chain, then reuse ConstructedStandardReadback.from_point. Do not repeat its Standard-to-readback induction or assume normalization.

## 19 November 2026 — close the joint Standard induction before helper elimination

StandardRecovery.closed/recover proves bounded target-code induction jointly for original Scope/code bounds and actual Standard recovery in fixed destination models. The five literal Standard clauses retain both fields and lambda annotations. Child counts and reserves come from actual head paths; the operational and code clocks remain separate. Source/destination models, numerical capacity bounds and the initial state remain explicit.

For initialization choose S=2^(t*2^j), L=j*(S+2)+t, K0=n+L and K=K0+S. The original source count a<=t initializes both clocks at zero. Enlarge the original source model once, then lift normalized, HeadPath and Standard models at their old carriers. Construct NormalStep and TermNodes tables and eliminate all six helpers. Destination capacities use only n,t,j; add a separate final Scope-recovery allowance rather than compare large syntax-computed heights. This wrapper is the next obligation, not an assumed theorem.

## 19 November 2026 — joint Standard output and two clocks

OffsetHistoryEnvelope reuses the existing history induction with rebased quadratic node and affine code seeds. OffsetHeadEnvelope transfers it to actual HeadPath facts. HeadBranchCounts derives exact child counts and the strict h+2 branch reserve, using the original count when h=0 and positivity for constructor reassembly. StandardCodeEnvelope preserves annotated child scopes and joins independently timed child codes within one global envelope. No node-count uniqueness or normalization is assumed.

Induct on the literal Standard target code with one bounded property returning both original Scope/code bounds and fixed-destination Standard. Operational offset p controls node growth; structural/code offset q spends an extra step per descent. Potential j*(S+2)+a reserves head work and constructor reassembly. Do not require normalized child counts to add inside the coarse node envelope. Destination capacities depend only on global input data; temporary helper carriers must be constructed and eliminated. Detailed design is in Q STANDARD-DESIGN.md, archived with this gate.

## 19 November 2026 — one path bound; two Standard clocks

HeadRecovery.closed derives bounded remaining-count induction using an actual prefix from the fixed source. FixedHeadRecovery.closed/fixed reconstructs the same HeadPath in arbitrary fixed destination original/normalized/path models, constructing and eliminating both enlarged source models and each new weak witness. Destination capacities depend only on context, raw source and count. HeadRecoveryCapacity.tower_bound computes a constant 213-level allowance, independent of count. Source Scope and actual path acceptance remain inputs; this is not normalization or source soundness.

Next reuse the existing history theorem with rebased seeds. Quadratic node envelopes compose exactly at the operational offset. Affine code envelopes compose with one additional allowance per structural descent. Keep head-step time separate from this larger code clock: the global node ceiling S depends only on original nodes and total head count, avoiding a circular dependence on the descent budget. Proposed Standard branch potential is j*(S+2)+a, with a the current actual node count. Positive head work pays h+1; a zero-head child pays by strict node decrease. Arithmetic guards and their connection to actual Standard clauses must still be derived; no Standard result is assumed.

## 19 November 2026 — recover weak witnesses before counted paths

WeakPruning.closed derives bounded source-code induction for the two literal WeakTarget clauses. Only discarded NShape payloads are replaced by a fixed accepted shape. BoundedWeakRecovery.closed/fixed constructs and eliminates the temporary normalized model and recovers the same raw endpoints in arbitrary fixed original/normalized models. Destination capacities depend only on context/raw endpoint bounds, with no bound on the old certificate or source carriers. Original annotations and Scope/Substitute guards remain. No Strong acceptance or normalization is inferred.

For whole HeadPath recovery, carry an actual prefix from the fixed source. Its count stays below the original total; HeadPathDataBounds supplies the same global bound at every intermediate term. Enlarge the source normalized/path models once, use existing additive append for prefix extension, and induct on the remaining count. This is the next construction, not an assumed theorem. It avoids feeding a tower-sized carrier into a new tower height at each step.

## 19 November 2026 — eliminate histories and models from path data bounds

Construct the existing reverse digit history from the two literal HeadPath
clauses by bounded count induction. Accept its proved length ceiling and narrow
the shared history model capacities monotonically; do not add a second path
size invariant. Source Scope constructs its exact node count internally.

An enlarged temporary original model supports fixed node/code budgets; lift
the normalized and path relations into it, construct the normal-step/count
models, then eliminate all five tables. The final bound uses only context,
source code and count. Recover endpoint Scope in an arbitrary fixed destination
from that derived query bound. The generic arithmetic expression bound computes
a constant 78-level allowance for both output code and scope capacity. This is
coarse but does not charge tower levels per step.

Next reconstruct bounded weak certificates. Discarded NShape payloads may be
replaced by a fixed shape only for WeakTarget/readback; retain all term
annotations and do not claim Strong acceptance is preserved. Fixed-carrier
Standard/readback and source resource coverage are still open.

## 19 November 2026 — fixed elementary envelopes before path reconstruction

Use the actual original-step quadratic node bound for beta and all six
annotated congruences, and reuse the affine substitution code envelope for
the same cases. No separate payload graph is needed: original Scope handles
index growth under binders. Bounded elapsed-time induction over the existing
digit history gives node bound2^(b*2^j), and affine exponent growth gives
(e+1)*2^((a+1)*j) for a fixed rate a. These add fixed exponential height rather
than spend tower levels per count decrement.

Scope preservation may use a larger temporary model; recover the actual
output scope in the fixed model using its independently derived code bound.
Construct/eliminate the temporary model. Do not impose a self-covering bound
on an entire ambient model. The closed EA history deductions still take the
actual history and capacities as inputs, and are not termination/soundness.

Next reuse this representation for counted HeadPath instead of duplicating
node/code induction. Standard/readback recovery and original-source coverage
remain. A weak-certificate pruning route is only a design option: it must
preserve annotated terms and must not claim preservation of Strong acceptance.

## 19 November 2026 — finish naturality, then repair the transport estimate

The new dependent naturality deduction constructs quotation and the actual
reordered original Substitute/ReadN from the three hereditary replacements.
It does not assume success of reordered hereditary substitution. Its temporary
models and certificates are eliminated. Both supplied tower segments and
forward reserves remain explicit.

Do not equate this qualitative composition with stage2's quantitative contract.
`ArithmeticForwardReservoir.reservoir` requires `k + d*i <= h`, spending a fixed
number of tower levels per normalizing count decrement. Replacing `i` by an
ambient normal-model bound is valid but too coarse for a polynomial original-
binary-length tower height when that bound is tower-sized. The same issue can
remain with actual expansion counts; merely changing the witness packaging
does not repair it.

Prioritize a uniform envelope for actual normal-step nodes, leaf payloads and
codes, and fixed-carrier reconstruction of the necessary paths/readbacks.
The native `ReadbackTransport.forward` gives the guiding elementary script
bound `(8*nodes u)^(3^K)` without turning `K` into a tower height. Reuse the
proved weak-step quadratic node bound and internal model-recovery lemmas.
Keep the existing conditional transport supported. This identifies a failed
estimate, not a refutation of source-dependent bounded soundness.

## 19 November 2026 — dependent substitution through counted reduction

Export actual ReadN facts into constructed common Standard chains, retaining
count bounds, endpoint scopes and output normality. Counted substitution
constructs both ORIGINAL Substitute endpoints. Identify its source with the
actual raw-interchange output using internal substitution functionality, and
derive target Scope by the original substitution-scope theorem. Forward
readback then constructs the reordered certificate under explicit supplied
tower reserves. Do not assume reordered hereditary substitution succeeds:
its rank can exceed the surrounding replacement induction rank.

Uniform raw interchange and uniform substitution/readback eliminate their
temporary tables locally. Their carrier capacities are explicit elementary
conclusions. Keep the actual new Substitute fact beside its ReadN package so
the later typed application rule can use the same term. The three replacement
readbacks and source-derived tower reserves still need integration; these
conditional EA deductions alone do not close dependent naturality or Step2.

## 19 November 2026 — input bounds before fixed model construction

Initialize application at V+App(f,u). For replacement first recover Scope from
the actual ReadN/ReadA fact and construct raw replacement at size(V+Y). Retain
that input-derived output bound while transporting raw facts into larger models.
Choose the final seed V+Y+D+size(V+Y) and original base B+size(V+Y); the small
worker carrier M remains independent. Construct paired-environment helpers at
the old paired carrier D using proved normal-graph inclusion. Keep actual raw
Replace and output Scope in the final existential alongside mass-bounded ReadN,
so dependent naturality can use the same term. No supplied target readback,
raw success, initial scope/count/work or numerical reserve premise is added.

## 18 November 2026 — beta agreement and joint induction

Prove raw replacement through an inserted identity agrees with ORIGINAL Substitute
by bounded source-code induction. Construct its six temporary models locally;
original substitution existence then yields the exact fixed-model fact. Beta
inverts only literal Apply/Substitute/Push clauses and reuses their actual smaller
work call. Its pushed environment and body replacement consume two reserved fuel
edges; actual certificate masses are retained. The closed joint induction covers
ReadN, ReadA and Apply together. Numeric capacities and model construction remain
separate obligations; the conditional EA theorem is not yet full Step 2.

## 18 November 2026 — shared original model in the joint readback invariant

Use generic ArithmeticReplacementCodeSetup.models, with original/count/list
carriers independent of the raw entry-count bound. The old RawEnvelopeCapacities
instance is a convenient specialization, not a requirement. Choose helper
carriers AFTER data and mass ceilings; do not feed them into stored raw bounds.
A separate small hereditary source model and its literal counted-worker graph
bound normalized operands and outputs. The larger environment model receives
actual source lookups and shifts by proved carrier transport.

The joint induction needs two replacement modes and application. Application
beta uses only the literal cutoff-zero SubstituteForm clause, so invert that
clause to its Push and smaller Replace rather than adding an independent
substitution induction phase. Raw replacement may be supplied to the inner
readback lemma, provided the outer theorem constructs it first; expansion still
constructs its new raw outputs. This never supplies a target readback premise.
Current implementation and unproved branches are tracked in J/NEXT.md and STATE.

## 18 November 2026 — preserve mass witnesses in the joint environment invariant

Paired-environment lifting now follows from actual map endpoints and fixed-model
term shift. Its numeric capacities contain no source-carrier feedback.

The existing EnvReadback graph bounds entry certificate codes. That suffices for
readback transport but does not retain small masses of newly constructed scripts.
Application callbacks need those masses for the accepted child-log estimate.
Refine the joint environment invariant with a bounded statement over matching
actual EnvGet facts: each pair has a literal ReadN certificate with an accepted
mass at most its environment budget. Include the actual index-length guard.
Initial entries obtain opaque masses; extension retains the supplied actual mass;
shift retains the same mass/certificate. This avoids a duplicate finite graph
and the incorrect use of code magnitude as callback mass. Derive the refinement
at every constructor; never assume the target worker/readback result.
[Verification](verification/combinatory-goal5-internal-fixed-environments-2026-11-18/CHECKS.md).


## 18 November 2026 — reuse operation proofs, recover only their output

Construct the existing shift/weak proofs' helpers from arbitrary source carriers.
Transfer actual source facts into those helpers by the established relative-model
inclusions. Recover the final shifted readback or raw weak step from its actual
endpoint/certificate bounds. Helper sizes stay local to an internally eliminated
existential; they do not become recursive raw-data bounds. No source shrinking,
new beta proof or assumed target operation is needed.

Raw weak transport reuses both actual Replace facts by enlargement into its
constructed raw-totality model. Its base original bound includes the input
original/normalized carriers, raw carrier and original Scope head. The actual
scoped environment transfers into a constructed hereditary model, followed by
the existing iterated-environment and raw-totality constructions. This avoids
an unnecessary cross-model raw-replacement functionality detour.

For paired readbacks under binders, keep the existing two-clause induction but
add bounds on the mapped output lists, Succ n and entry-certificate cap. Actual
map views then give tail/entry bounds for the fixed-model term shift theorem.
Use explicit fresh-variable query capacities. Keep main mass/work/count/code
reserves separate from these temporary model constructions.
[Verification](verification/combinatory-goal5-internal-fixed-readback-2026-11-18/CHECKS.md).


## 18 November 2026 — isolate temporary readback recovery from worker resources

Full readback recovery uses certificate-code fuel Succ c, context reserve
n+Succ c<=M, exact raw counts, count-log reserve and one common code rate.
Expansion updates count/code reserves through the actual WeakTarget fact and
recovers original Scope at the concrete bounded query. Its hidden input need
not be a parent endpoint. Structural children weaken the same reserves; binder
increments are paid for by the context reserve. Both full relations are proved
together by bounded EA induction over all seven original clauses.

Initialize at endpoint bound X and certificate cap D: M=X+Succ D,
A=load(1,X,Succ D), r=replacement_rate(cost(M+Exp A,Exp A),Exp A),
C=load(r,Succ(ambient X),Succ D). Source helpers may depend on the original
carriers; destination and normalized capacities depend only on X,D. Use one
constructed count model for both the temporary and invariant count graphs.
The generic recovery invariant retains its two-model count interface for reuse.
Three helper models and the initial exact count are constructed internally.

Operation integration can now reuse the existing shift/weak transport proofs
at their original larger helpers, then recover actual output facts into a fixed
caller model. Shrinking the source first is unnecessary. Temporary capacities
must never become recursive stored raw-data bounds. Main worker construction
continues to use the accepted mass/work fuel and count/code reserves.
[Verification](verification/combinatory-goal5-internal-readback-recovery-2026-11-18/CHECKS.md).


## 18 November 2026 — recover actual facts without carrier inclusion

Recover exact TermNodes facts by bounded input-code induction; both annotated
children decrease in code and count. Weak-step auxiliary count tables may
cover larger original/normalized carriers, but recover their actual output
witness into the raw count graph once the proved code/count bounds fit.

For original substitution, recover Scope into a data-sized source model and
reuse constructed raw-substitution totality. Compare arbitrary source/target
model carriers internally and apply original substitution functionality to
identify the constructed result. No target fact or carrier ordering is assumed.
Pure shapes need only their certificate bound; reconstruct all nine clauses.
WeakTarget then recovers by certificate induction: beta uses recovered original
Scope/Substitute and shapes; function propagation exposes endpoint subterms.

For full readback recovery, separate temporary semantic intermediates from the
raw bound stored by the joint worker. A proposed certificate-code fuel Succ c
pays for hidden expansion steps, with context invariant n+Succ c<=M. Use the
already checked weak count/code reserve and exact-count recovery for that
expansion input. A larger elementary recovery capacity need not become the
worker's raw code bound. This refinement is planned, not yet a proved full
readback theorem. Retain mass/worker fuel for the main joint construction.
[Verification](verification/combinatory-goal5-internal-readback-portability-2026-11-18/CHECKS.md).


## 18 November 2026 — affine substitution, weak steps and one common rate

Use h(K,b)=16*(K+2b+1) and output exponent
(e+1)*2^((h(K,b)+8)*s) for original substitution. The exact argument count b
is unchanged under binder lifting. The invariant retains n+s<=K and a fixed
exponent reserve C. ShiftCodeEnvelope supplies the gained argument exponent;
ShiftScope.scope_shift uses its concrete output-query bound, avoiding the
coarse impossible requirement that Scope[W;W] fit inside W.

For weak beta reduction, invert the actual annotated App/Lam node counts.
Specialize the substitution models to the actual argument count b<=S, and
compare its exponent to the common ceiling cost h(K,S). Function propagation
uses the same binary envelope algebra. Both statements remain deductions for
the literal original graphs, without output bounds as hypotheses.

Allow a common rate r above each local replacement_rate. The integrated
ArithmeticReadbackStepReserve derives both the new exponent budget and the
surviving reserve for substitution, WeakTarget and total raw replacement.
This avoids separate incompatible fixed rates at the joint recursion boundary.

The next integration must not reuse the old coarse environment-readback lift
or raw-weak wrappers at equal carriers: their actual conditions require strict
model enlargement. Investigate actual-data certificate recovery/concrete query
bounds, starting with exact count recovery. No mathematical blocker is known.
[Verification](verification/combinatory-goal5-internal-raw-step-envelopes-2026-11-18/CHECKS.md).


## 18 November 2026 — strict fuel, product counts and geometric reserves

Reuse bound(l,w,s)=s*2^(l*16^w) as recursion fuel, with l>=8. Existing mass
decomposition already handles opaque codes. Its child mass is strictly smaller;
worker children decrease work, and the callback polynomial leaves enough
degree slack. Each pattern now proves child fuel + 16 <= parent fuel.

Derive product counts directly for ORIGINAL Substitute using exact Shift count
preservation under binders. WeakTarget's beta case decomposes the App/Lam counts;
function propagation fits the same square bound. Reuse the existing bounded
count witness and node-assembly lemmas. No new counting relation is introduced.

The fixed reserve load(r,x,k)=x*2^(r*k) survives x'<=x*2^r and k'+1<=k.
Counts use r=1 and a changing logarithm. Code exponents use x=e+1 and a rate
fixed above the affine replacement cost. The integrated replacement theorem
derives its per-call budget from this reserve, constructs the operation, and
retains the updated reserve. It does not assume a successful operation.

Still derive affine bounds for original substitution and weak steps before
joint readback. Repeatedly using old numerical-code-based totality envelopes
would not discharge a fixed elementary bound. The next setup uses the actual
Shift code bound and ShiftScope.scope_shift with a concrete bounded head.
Choose count models after the independent original/normalized numeric
carriers; do not feed their sizes back into raw replacement totality.
[Verification](verification/combinatory-goal5-internal-joint-reserves-2026-11-18/CHECKS.md).


## 18 November 2026 — data-based recovery and fixed raw operation models

Recover original Natural via bounded totality and cross-model injectivity.
Recover Scope and EnvScope by their literal clauses with capacities determined
by their input fields, not the source model. Reuse existing replacement totality
on those recovered inputs and transport its results to the fixed envelope
models. Raw capacity adds the uniform totality bound; syntax, node and list
capacities follow without feeding target capacities back into totality.

Retain the six actual least-model certificates. Original EnvScope implies the
existing scoped-list relation, so initial count witnesses reuse its initializer.
The combined operation constructs replacement and output scope, then proves its
affine code envelope. Recursive callers use ArithmeticReservedRawOperations:
entry counts, source count and changing exponent are separate parameters.
Never instantiate the initial numeric bound with the global output-code bound
and assume its initial exponent fits itself.

Directed eq_rect transports change only result-formula capacity metadata.
Broad rewriting of large quantified contexts caused two-minute conversion
timeouts; explicit parameters and structural action lemmas avoid them.
The next induction must pay for same-work readback expansion via certificate
mass as well as the strictly decreasing semantic worker calls.
[Verification](verification/combinatory-goal5-internal-raw-capacities-2026-11-18/CHECKS.md).


## 18 November 2026 — bounded changing-exponent replacement induction

Reuse EnvScope's existing length field. Its map envelope is affine in the
input exponent; the literal binder lift adds the fresh variable. Same-carrier
scope preservation follows from original Shift scope preservation, a concrete
output EnvScope head bound and syntax capacity Scope[V;V]. No output scope is
assumed. Initial scoped-list count witnesses remain distinct from EnvScope;
bridge the two original relations before reusing initialization.

Replacement uses budget(h,e,s)=(e+1)*2^((h+8)*s), with
h=16*(K+2B+L+2). The changing exponent is bounded by C and each recursive
budget is <= its parent budget. Context+count and environment-length+count
reserves pay for both increments beneath a binder. Actual bounded count
witnesses survive lifts; lookup numeric bounds reuse the existing theorem.
A bounded input-code induction covers all five original clauses.

Next construct capacities in a triangular order: raw carrier from K,L,2^C;
larger syntax carrier for Scope and numerals; then count and entry-list
carriers. Do not equate existence of those least models with operation
totality or silently iterate a larger source carrier. Existing totality uses
equal raw/syntax carriers and needs explicit integration with the larger
external syntax checker. NEXT.md records that interface.
[Verification](verification/combinatory-goal5-internal-raw-envelopes-2026-11-18/CHECKS.md).


## 18 November 2026 — affine exponents replace a separate payload graph

Initial bounded counts are constructed from original Scope and the original
scoped-list invariant. Accepted numeral codes are bounded by constructing a
bounded numeral in the same model and using proved injectivity.

Use a raw-code exponent affine in the input exponent:
(e+1)*2^(16*(K+s+1)), with context+node count <= K. A bounded induction covers
every original Shift clause. The source Scope suffices to bound the new index
in the incremented-variable case; no output Scope is required. Two pair layers
are absorbed by a structural-count gap, preserving both binder annotations.
This avoids the proposed separate sort-payload graph and repeated numerical
envelopes that could add a tower level at every callback.

The next environment bound can reuse the length already recorded by EnvScope,
alongside actual bounded entry-count witnesses. Prove the map/replacement
recurrences before claiming uniform capacities. These remain open; no target
readback or internal consistency theorem is assumed.
[Verification](verification/combinatory-goal5-internal-raw-payload-2026-11-18/CHECKS.md).


## 18 November 2026 — count raw syntax and retain entry witnesses

Reuse the original TermNodes graph: Shift preserves its exact count in the
same graph, with recursive query bounds inherited from the parent. A two-rule
environment graph stores actual entry-count witnesses with a numeric upper
bound. One bounded environment induction handles actual raw lookup/map;
the fresh variable has count one, so lifting preserves the entry maximum.
A bounded input-code induction then constructs a raw replacement count
bounded by input count times entry maximum. The weighted-pair arithmetic
is reused from the accepted certificate-mass work.

Do not treat universal bounded lookups as a complete list invariant: a finite
table can omit lookups. The explicit entry graph avoids that issue. Its initial
coverage still needs derivation from actual scoped environments. Node counts
alone do not bound variable or sort payloads; those and uniform model capacities
remain open. No new typing rule or assumed readback result was added.
[Verification](verification/combinatory-goal5-internal-raw-nodes-2026-11-18/CHECKS.md).


## 18 November 2026 — keep shapes in the same model; measure raw structure

The shape query is bounded by its source readback query. One bounded
certificate induction therefore extracts shapes without enlarging models.
Beta uses those derived shapes; both expansions fit the mass budget at
the same worker count. Local constructors no longer assume certificate
capacity, but still require raw-term/context bounds.

Next reuse the original structural TermNodes graph. Shift should preserve
its count and raw replacement should multiply counts by entry bounds.
An additional leaf-payload/context bound is needed before deriving a single
numerical envelope. These next estimates are proposals, not yet theorems.
[Verification](verification/combinatory-goal5-internal-readback-shapes-2026-11-18/CHECKS.md).


## 18 November 2026 — linear mass factor and bounded callback logarithms

Use D(w)=16^w and output mass <= s * 2^(l*D(w)), with s and environment
entry masses <= 2^l. Keeping s outside the exponential pays for wrappers
which preserve the worker count. A callback uses logarithm
l*(1+D(a)+D(b)); the proved degree inequality absorbs its composition.
The guard l*D(w)<=C is preserved, and all resulting masses are <=2^(2C).
The derived mass carrier bounds new codes BEFORE inserting their facts.
Original readback constructors are reused with derived certificate query
bounds. Their raw-term bounds have not been silently discharged.

Correct the earlier planning claim about arbitrary discarded beta fields:
the literal target_beta rule has two NShape premises. ReadN/ReadA/WeakTarget
should therefore imply their NShape/AShape/WShape facts. The shape query
can be bounded by its source query (smaller opcode, tuple projection), so
this deduction needs no new carrier or model enlargement. Prove it next.
Opaque mass remains a convenient independent initial bound for every
numeric input; its proofs do not depend on the erroneous planning claim.

General readback still needs the joint bounded recursion and a uniform
raw-term/environment capacity invariant. Reapplying coarse numerical
envelopes at every callback would give an unbounded tower; do not do so.
[Verification](verification/combinatory-goal5-internal-readback-mass-2026-11-18/CHECKS.md).


## 18 November 2026 — count the three actual hereditary worker phases

Use stride V=V+3 and phases r*stride+t+2 (Replace), r*stride+1 (Apply),
r*stride+t+3 (SubstituteForm). Every literal recursive call lowers phase;
beta uses the actual source model's bound on its body. At most three calls
give the count bound 4^phase. The counted clauses retain their actual source
head and environment premises. Their derived head carrier constructs the
model without assuming counts, termination certificates or readbacks.
One bounded induction covers all 11 cases; witness collection is shared.

For the next readback argument, retain a linear input-mass factor alongside
an exponential budget: proposed output mass <= s * 2^(l * D(w)), where
s and environment entry masses <= 2^l and D(w)=16^w. This leaves room for
same-work expansion wrappers while callback composition changes l
algebraically. The proposal still needs proof; do not replace it with an
unbounded tower of numerical envelopes. Convert mass to a numerical code
bound only at a model boundary. Source enlargement remains explicit until
actual finite chains and capacity guards have been derived.
[Verification](verification/combinatory-goal5-internal-worker-work-2026-11-18/CHECKS.md).


## 18 November 2026 — opaque certificate fields have derived mass budgets

Keep the two-rule mass graph independent of ReadN. Every c has initial mass
c+1, and pair masses are one plus the two child masses. The relation need
not be functional. Both opaque and paired derivations support decomposition;
original pair injectivity and its sum margin discharge the opaque case.
The derived envelope is c+16 <= 2^(2^(16*(s+1))) for mass s.
Constructor envelopes can bound a new code BEFORE constructing its mass
fact, avoiding a circular head-capacity proof.

Next use separate replacement, application and substitution phases:
stride V=V+3; base=r*stride; phases base+t+2, base+1, base+t+3.
Each literal recursive worker call lowers this measure, including beta
using the actual finite source carrier's body bound. A bounded call-count
graph can then supply the resource index for the joint mass/readback proof.
This phase/count construction is planned, not proved by this milestone.
Derived finite source/model capacities and final resource comparison remain.
[Verification](verification/combinatory-goal5-internal-certificate-mass-2026-11-18/CHECKS.md).


## 18 November 2026 — separate work, certificate size and numerical code

The proved native bound is (4*(s+b+1))^(8^w), where s and b bound input
certificate tree sizes and w counts actual normal-form worker calls. If
rank and each beta-body size lie below V, work is at most
4^(V*(V+2)+V+1), also bounding initial replacement term size by V.
The original tree encoding is below 2^(6*4^size). These estimates have fixed
exponential height in the supplied carrier and input resources.

Internalization must handle arbitrary numeric fields discarded by ReadN:
native certificate shape does not follow for those fields. Use an auxiliary
size relation admitting every code c with weight c+1, and admitting a pair
with weight 1+a+b from child weights a,b. Its pair view can recover child
budgets even from the opaque case, by the original pairing's sum bound.
Nonuniqueness is intentional: only existence, decomposition and numerical
envelope are needed. This avoids strengthening the source with certificate
shape. The relation and its EA proofs are next, not yet accepted here.
Actual finite model chains and final source resource comparison remain open.
[Verification](verification/combinatory-goal5-native-readback-resources-2026-11-18/CHECKS.md).


## 18 November 2026 — derive singleton compatibility from normal quotation

Reuse the existing literal normal-environment invariant and normal quotation.
The quotation budget is the existing explicit quote limit; the paired graph
carrier is its actual four-field query bound. Identity functionality aligns
the two singleton tails. Relative-model inclusion transfers the supplied
argument ReadN into the constructed quotation model without changing its
certificate. The public singleton construction retains both actual models
and the paired fact, with no target-readback premise.

Next settle the general script's certificate bound before encoding its joint
induction. Track certificate tree size separately from its numerical pairing
code; naive repeated bounds on the code itself may be needlessly large.
This is a resource pilot, not an established estimate. Finite model capacities
and binder/model chains must still be derived independently.
[Verification](verification/combinatory-goal5-internal-singleton-readback-2026-11-18/CHECKS.md).


## 18 November 2026 — explicit paired entry certificates

Use a two-clause relative least graph for Reads(n,E,F,b). Its extension
contains an actual original ReadN entry with certificate at most b; this
keeps lookup extraction bounded. Actual EnvShift views and the existing
readback insertion theorem preserve that exact certificate. Reserve capacity
for the new variable in the explicit output environment carrier. Construct
the output least graph once; do not add transport as a model premise.

Binder lifting constructs the original variable readback. Its target scope,
two head-query capacities and constant certificate bound are still explicit
caller obligations. They are not assumed normalization results.
General replacement still requires a derived output certificate envelope.
The source model is not assumed to contain arbitrarily many lifted entries.
[Verification](verification/combinatory-goal5-internal-environment-readback-2026-11-18/CHECKS.md).


## 18 November 2026 — reuse raw totality in weak-step transport

Use raw output scope from totality/functionality, including binder scope from
the actual map and one-step iterated environment construction. The weak-step
induction has only beta and function cases, recursing on the source function
code. Its bounded invariant uses source/raw fact bounds; the independently
proved public beta law stays outside that bounded invariant. Construct the
original completion and normalized output models once for all weak steps.

The final existential-bound conversion timed out after 121.409201 seconds.
Normalize cap_rename in the actual existential before elimination; the same
120-second check limit then passed in 5.166202 seconds. Retain both receipts
and Rocq -time output. No compiler limit or proof requirement was weakened.

Next general readback needs actual bounded environment entry certificates,
their binder shifts, and a joint application/replacement construction. Keep
the output certificate envelope and the scope of lifted environments explicit.
A model for the initial environment does not automatically contain its lifts.
[Verification](verification/combinatory-goal5-internal-raw-weak-2026-11-18/CHECKS.md).


## 18 November 2026 — construct the beta witness in the completion model

Interchange alone compares already accepted outputs. For readback transport,
recover Scope for actual raw outputs by totality and uniqueness, then reuse
the existing raw single-substitution constructor in the original completion
model. Enlarge that fixed carrier by the existing construction bound.
Checked interchange identifies the new substitution output with the actual
raw contractum. The public law therefore returns an original Substitute fact,
with no supplied target-substitution premise. Its package hides auxiliary
models and retains the original completion table for the next normalized model.

A 120-second feedback timeout occurred at conversion in the public wrapper.
Normalize instance_rename and pass the explicitly mapped record, so conversion
does not expand the large capacity. The same timeout limit then passed in
5.076958 seconds. -time output and exact failed/successful receipts are retained.
Next use the actual beta fact in the literal WeakTarget constructor; recurse
only in function position. Preserve both annotations and discarded descriptor
syntax. General replacement readback remains a separate internal induction.
[Verification](verification/combinatory-goal5-internal-raw-beta-completion-2026-11-18/CHECKS.md).


## 18 November 2026 — retain both actual iterated environments

Substitution interchange tracks the d-fold and (d+1)-fold lifts of one base
environment. This keeps both carriers fixed under binders. Identify actual
raw maps with the constructed maps by functionality. Raw totality and
equal-cutoff renaming supply shifted replacement witnesses; original Shift
functionality identifies them with the source and target clause witnesses.
The selected lookup is reconstructed in the fixed worker table using a pure
lookup theorem and its value bound, rather than a model-restriction assumption.
The root wrapper constructs every invariant component from the ordinary
scoped environment and actual raw binder map.

Construct the four remaining model tables next. Readback must handle an
arbitrary successful readback of the source, not just a normal source: dependent
type naturality consumes this stronger form. Reuse the original annotations,
literal worker relations, normality, Shift transport and quantitative forward
theorem. Do not treat the native script theorem as an internal EA derivation.
[Verification](verification/combinatory-goal5-internal-raw-substitution-interchange-2026-11-18/CHECKS.md).


## 18 November 2026 — construct raw witnesses with fixed iterated environments

A single bounded source-code induction constructs raw replacement and
original output Scope. Its invariant tracks a fixed scoped base environment
and an actual iterated lift at every binder depth. Existing iteration and
lookup totality supply all environment witnesses; the existing elementary
single-substitution envelope also bounds simultaneous replacement because
the scoped environment bounds every lookup. Three explicit finite models
are constructed internally; only original/raw models survive the public
package. No totality, scope preservation or same-carrier closure is assumed.

For substitution interchange, preserve this representation in the invariant.
Identify the constructed next environment with the actual raw binder
environment by Map functionality. Equal-cutoff renaming then identifies
the newly constructed shifted replacement with the actual original Shift
witness. This avoids a second generic environment-scope preservation proof.
[Verification](verification/combinatory-goal5-internal-raw-totality-2026-11-18/CHECKS.md).


## 18 November 2026 — generalize renaming before the beta case

The beta binder case needs raw replacement under a lifted environment at
equal source/output cutoffs. Extend the accepted adjacent-cutoff induction
with one Boolean cutoff choice. Move its implementation to Renaming modules
and keep every previous Naturality declaration as a transparent specialization.
This avoids a second structural induction and preserves the old interfaces.

Conditional compatibility does not construct the raw replacement witnesses
needed by substitution. Reuse the existing iterated environment construction
and its adjacent EnvShift theorem for those witnesses, plus the elementary
raw-substitution envelope for rebuilt nodes. Original output Scope belongs
in an explicitly bounded original model. Transfer actual shared environment
facts through constructed hidden raw tables and the existing carrier law.
Do not assume same-carrier lookup reconstruction, totality or model closure.
[Verification](verification/combinatory-goal5-internal-raw-substitution-2026-11-18/CHECKS.md).


## 18 November 2026 — merge the two raw renaming cases

Use a Boolean mode for pointwise output renaming and simultaneous source
insertion/output renaming. Both have the same raw recursive cases, with the
existing environment lifting law at binders. Transfer only the actual raw
Get/Map facts to the shared hereditary environment clauses. The replacement
argument itself is an independent bounded source-code induction.

The theorem remains conditional on genuine source/target raw replacement
facts and actual finite model certificates. Neither native coverage nor raw
totality follows from this compatibility theorem. For the next substitution
law, inspect its environment relation and binder behavior before selecting
another auxiliary graph; avoid assuming semantic closure or same-carrier
lookup reconstruction.
[Verification](verification/combinatory-goal5-internal-raw-replacement-naturality-2026-11-18/CHECKS.md).


## 18 November 2026 — share environment semantics across raw replacement

Alias the literal four EnvGet/EnvShift clauses instead of maintaining a second
specification. Prove their agreement for both choices of source/target model
with one bounded induction on the environment code. To reuse functionality,
construct and immediately hide the old hereditary table; the public raw
functionality law consequently needs only its actual original and raw models.

Use direct bounded induction on the source term for raw replacement uniqueness.
Its recursive calls strictly decrease that code, and the two actual accepted
facts bound all quantified fields. Both lambda annotations and product
components remain present. The stronger existence and source-coverage claims
are separate obligations.

Merge mapped and aligned raw renaming in the next induction. Existing
ArithmeticHereditaryNaturalityMode.environment_lift and the mapped/aligned
lookup laws concern the shared environment operations, so transport actual
Get/Map facts through the proved agreement. Do not duplicate their models or
assume hereditary replacement naturality supplies raw naturality.
[Verification](verification/combinatory-goal5-internal-raw-replacement-2026-11-18/CHECKS.md).


## 18 November 2026 — consume histories and retain original readback

Reuse ArithmeticConstructedNormalStep.transport, which already constructs all
one-step models and the node count. Fold the reverse digit history by bounded
induction on the remaining index. Actual digit uniqueness supplies its source;
a generic fixed-height reserve covers changing carriers. The initial scoped
identity and all final common models are constructed. A reserve for the old
length bound covers the shorter selected history.

Hide the six constructed trace tables after extracting original ReadN. That
accepted fact bounds the code by its literal carrier, so retain only the two
genuine source models and the code. No new script-size argument is needed;
the stronger native expansion-count inequality is not claimed.

Simultaneous raw replacement needs a structural relation; single-substitution
transport does not already provide it. Reuse the existing literal EnvGet and
EnvShift clauses and original Natural/Scope/Shift guards. Keep raw replacement
separate from successful hereditary replacement, whose application case may
contract beta. No normalization premise belongs in the raw graph.
[Verification](verification/combinatory-goal5-internal-history-standard-2026-11-18/CHECKS.md).


## 18 November 2026 — bounded reverse histories, then standardization

Use bounded induction on the decreasing normalizing count. Construct the tail
first and append the actual predecessor at its end, so existing table-append
laws retain all previous digits and adjacent steps. Bound local model codes by
the next supplied tower value. The initial state needs no model-code bound:
the proved universal induction property supplies its entire strict prefix,
then the local step applies directly to the initial certificates.

Keep the distinction between a normal-step history and an original readback.
Consume the history using the already proved constructed normal-step
standardization, followed by Standard-to-readback. A second supplied reserve
accounts for changing Standard carriers; no fixed-carrier closure is assumed.
[Verification](verification/combinatory-goal5-internal-forward-iteration-2026-11-18/CHECKS.md).


## 18 November 2026 — retain both steps in the integrated transition

The output common carrier covers selection, the forward theorem's intermediate
step model, its four final models and scope preservation. Construct one normal-
step graph over that common chain and export both source and target steps into
it. Actual Standard facts bound both continuation counts, so no additional
node-count uniqueness argument is needed. All nine retained witnesses fit one
elementary storage expression with a syntax-computed fixed tower height.

For iteration, use one genuine global step model and a supplied tower segment.
Store histories in reverse order; bounded induction appends the predecessor
after constructing the tail. Existing table append proves the old digits persist
and supplies the new last digit. This records actual steps without a separate
path graph or a history-selection assumption.
[Verification](verification/combinatory-goal5-internal-forward-transition-2026-11-18/CHECKS.md).


## 18 November 2026 — select a genuine next step before forward transport

Scoped selection shares seven existing telescope requests and constructs its
eighth normal-step model separately. Keep the request language unchanged and
retain three genuine output models in the public bounded package. Source-code
induction uses the literal annotated scope clauses, raw substitution and the
existing weak beta prefix. All selected outputs have proved source-dependent
numeric envelopes; no native coverage or semantic totality is assumed.

For iteration, first export selection and the two paths to one genuine common
carrier, invoke quantitative forward transport, then export its continuations to
one new common carrier. Use the retained Nodes fact's existing carrier bound;
an additional node-count uniqueness induction is unnecessary. Derive a fixed
tower height from these literal carrier/storage expressions and iterate only
inside a supplied tower segment.
[Verification](verification/combinatory-goal5-internal-normal-selection-2026-11-18/CHECKS.md).


## 18 November 2026 — separate iteration prerequisites and share constructions

Normal-target uniqueness uses two readbacks in one six-model package, followed by
proved functionality. Forward scope preservation uses the seven literal original
step clauses and scoped substitution; normal steps construct the original-step
model internally. The common Standard chain uses just four existing telescope
requests. Its inclusions follow from genuine models and elementary carrier bounds.
No coherent table-family premise or enlarged request language is introduced.

Keep internal scoped step selection separate from graph existence and native
coverage. Prove selection by source-code induction, reuse uniform raw substitution
models and the existing beta filler certificates, and retain annotations. The
subsequent iteration must bound all values and histories in a supplied tower
segment; none of these lemmas asserts unrestricted tower totality in EA.
[Verification](verification/combinatory-goal5-internal-forward-stopping-2026-11-18/CHECKS.md).


## 18 November 2026 — share public certificates in forward transport

Derive a smaller forward model interface directly from the original source,
public pullback and public progress certificates. Export progress steps to the
retained normal-step model, use proved determinism to align successors, and export
the exact counted continuation to the retained final Standard model. The stopped
branch contradicts proved normal-step exclusion. Preserve the original nine
public witnesses with the existing bounded-block mapping theorem.

The public forward step therefore adds only three progress models to the existing
pullback construction. No duplicate 103-model constructor or new request language.
For the stopping case, share one existing Standard trace-model construction
between both normal targets, then use readback functionality. Full iteration
must still derive scoped selection, scope preservation and common-carrier export,
and remain inside an explicitly supplied tower/history reservoir.
[Verification](verification/combinatory-goal5-internal-forward-decrease-2026-11-18/CHECKS.md).


## 18 November 2026 — reuse the existing model constructors for public pullback

Reuse the original normal-step input and both 40/7 counted/extension blocks.
Construct the three progress models, four enlarged source models and the two
output step models with their existing bounded existence deductions. No extension
of the six-constructor model-request language is necessary. Hide all 103 auxiliary
tables behind the public nine-witness package; retain the actual source/output
certificates required to interpret its step and counted continuation.

Derive the original node count from scope, then export the same count to the
retained counting model. Do not substitute a looser count of an enlarged term.
For large table-code bounds, transport along the explicit carrier-renaming
equality rather than asking definitional conversion to expand the carrier.

The next forward invariant must decrease the normalizing Standard count by
exactly one while bounding growth of the other path by the completed pullback
estimate. Iteration still requires explicit supplied tower/history resources.
[Verification](verification/combinatory-goal5-internal-constructed-pullback-2026-11-18/CHECKS.md).


## 18 November 2026 — close pullback with shared child and prefix proofs

Use one zero-prefix child reconstruction with exact child-count witnesses.
When a right target step meets first-source-child progress, take that source step
and standardize the second path after its target step. The same parent budget
covers this cross-child case. Existing Normal/AtomicNormal facts determine the
right guard; general NonLambda reflection supplies the left guard.

For beta, inspect the outer and function Standard views separately. A positive
function prefix yields a non-lambda source and whole-source progress, so the
accepted positive pullback theorem applies directly. Zero prefixes identify the
source redex; both literal Nodes inversions bound the target body count by the
whole redex count. Reuse the existing counted beta-substitution constructor.

Clause alignment preserves all original inputs. A smaller NonLambda query is
bounded by the actual weak/normal-step query, enabling same-carrier weak-step and
guard construction. Strong bounded induction on the original target code now
closes all seven clauses. Canonical witness actions avoid expanding large carriers.

Next construct the 103 auxiliary models using existing telescope blocks, retaining
only the certificates needed by the public result. Quantitative forward must keep
its supplied finite tower/history bounds explicit. No unrestricted EA tower
totality or native coverage follows from the completed fixed-model theorem.
[Verification](verification/combinatory-goal5-internal-pullback-cases-2026-11-18/CHECKS.md).


## 18 November 2026 — fixed model envelope for quantitative pullback

Use a seed containing the earlier standardization output carriers and node-count
model. Apply the existing recursive source envelope to this seed. This supports
new beta substitutions and reconstructed ancestors without enlarging the models
at recursive calls. Export the literal original node-count certificate into the
larger model; never replace the structural charge by a storage bound.

Reuse accepted front decomposition without a Normal-target premise for positive
prefixes. Share all annotated child joins; source and target may change different
children. General Standard NonLambda reflection derives the left-application
guard for nonnormal targets. Source-beta construction reuses counted substitution,
raw scope recovery and literal WeakTarget constructors.

A carrier-parametric existential transport lemma avoids unfolding the large
carrier telescope under binders. `result_expanded` presents the common result in
canonical shifted form. Keep the two exact timeouts and their replacements in
evidence. These are branch proofs, not a completed pullback theorem.
[Verification](verification/combinatory-goal5-internal-quantitative-pullback-2026-11-18/CHECKS.md).


## 18 November 2026 — align normal steps across independent finite models

Translate WeakTarget and normal-step clauses into the independent original step
graph. Equal-carrier query bounds follow by deleting the weak descriptor and
by monotonicity of annotated child calls. Construct the original step model
before invoking the existing fully constructed standardization theorem.

Prove deterministic alignment across arbitrary carriers without a model
inclusion premise. Bounded source induction combines original substitution
functionality, weak/normal agreement, constructor pruning and exclusion of
steps from existing normal forms. Share the original normal forms and structural
clause helpers. No assumption of functionality for an arbitrary external
substitution relation is justified: the genuine original model remains explicit.
[Verification](verification/combinatory-goal5-internal-normal-step-alignment-2026-11-18/CHECKS.md).


## 18 November 2026 — reuse normal syntax for coded normal-order progress

The independent step graph reuses the existing Normal, AtomicNormal and WeakTarget
relations. Four pure constructor-tag clauses supply NonLambda; no normal-form
syntax is duplicated. Left application requires NonLambda, and right application
requires the actual AtomicNormal certificate. Do not infer graph functionality or
native coverage from finite least-model existence.

Use bounded induction on the original Standard target code. Both recursive child
sources carry a proved numeric envelope, so rebuilding an annotated constructor
does not assume the result remains within the original finite carrier. One
uniform enlarged carrier supports the new Head, Standard and normal-step models.
Head-front decomposition supplies the exact decrement; all six child positions
share one join proof. Atomic-source reflection derives the application guard from
the actual Standard path. The public theorem constructs its three output models.
All source models remain explicit, and no typing or normalization is assumed.
[Verification](verification/combinatory-goal5-internal-normal-order-progress-2026-11-18/CHECKS.md).


## 18 November 2026 — one shared induction for annotated step extension

Represent the original seven beta/congruence constructors by an independent
finite Horn graph with only original Substitute external. Keep Scope separate;
model existence alone does not establish native source coverage. Reuse the same
forty-seven models for every branch of bounded course-of-values induction on the
source raw code. The numerical result uses its actual structural node count.

Both child positions share one congruence construction. Literal Standard and Nodes
views supply unchanged paths and exact count equations; existing head and Standard
inclusions preserve counts. Beta uses the accepted fixed-model contraction and
bounds the body count by the whole redex count. The public theorem constructs all
auxiliary models and the source node witness, exposing only the used output models.
It reuses the existing bounded output package instead of duplicating its syntax.

One endpoint-transport proof initially timed out at 120 seconds. Explicitly
rewriting the proved final-carrier renaming law removed large definitional
conversion; the same theorem then compiled in 3.992667 seconds. No check weakened.
[Verification](verification/combinatory-goal5-internal-constructed-after-step-2026-11-18/CHECKS.md).


## 18 November 2026 — reuse counted models for quantitative beta contraction

Keep the forty counted-substitution models and construct seven additional finite
tables for head application and enlarged common output. The enlargement proof
preserves every operational/source field and derives all twenty-eight setup
conditions. Original and normalized model inclusions transport both head prefixes
without changing their counts. A fixed discarded descriptor constructs the literal
beta WeakTarget and one-step Head fact from original Scope and Substitute.

Constructor views retain both annotated Standard children and their exact count
equations. Scope reflection derives the discarded annotation and source scopes;
raw totality constructs the intermediate substitution. The actual five-clause
Nodes model proves positivity internally. This gives the exact quantitative bound
1 + nodes(body) * old_count. Loose elementary maxima only bound finite storage.

The public theorem hides all forty-seven auxiliary model witnesses and constructs
the body count. Its actual original Substitute premise identifies the specified
contractum directly in the common model, rather than assuming equality with a
separately constructed target. No normalization conclusion is a premise.
[Verification](verification/combinatory-goal5-internal-constructed-beta-contract-2026-11-18/CHECKS.md).


## 18 November 2026 — shared models and a dependent model sequence

Both counted-substitution routes share the same original source and raw offset
models. The offset-depth requirement is source_bound <= source_bound; it does
not require enlarging the replacement path to the raw-offset carrier. This removes
an unnecessary source-model change without restricting any supplied model.

A dependent sequence constructs forty existing finite least models in dependency
order. Its six request constructors invoke the already proved original, normalized,
offset, Head, Standard and structural-count model existence theorems. The exact
certificate bridge and the literal setup proof retain every storage bound and all
model dependencies. Auxiliary witnesses are eliminated; the public result exposes
only the six used output models, two actual substitutions, the node count and the
counted Standard result. This adds no semantic or normalization premise.

The final wrapper initially compiled in 110.227701 seconds. Rocq -time isolated
large definitional conversions under the two substitution binders. Rewriting the
proved carrier-renaming law explicitly reduced the final check to 3.505268 seconds.
The theorem is unchanged and its literal universal closure is also proved.
[Verification](verification/combinatory-goal5-internal-constructed-counted-substitution-2026-11-18/CHECKS.md).


## 18 November 2026 — structural charge in the complete substitution induction

Induct on the original Standard target code while keeping all models fixed.
The induction conclusion existentially bounds the resulting Standard count by
j + nodes(target)*replacement_count. Literal node-count inversion supplies both
child counts and the exact parent equation. The original raw code is only a
storage/induction bound, not a replacement for the structural measure.

At leaves, original substitution inversion separates below/selected/above;
only the selected variable uses the proved current replacement reduction.
At binary nodes, actual substitution views retain both child substitutions and
both binder Shift links. Original Scope and raw totality construct the missing
head-endpoint substitution. Exact head composition and EA arithmetic finish
the count. The full induction is now proved; setup construction and the global
soundness/budget deduction remain open.
[Verification](verification/combinatory-goal5-internal-counted-standard-substitution-2026-11-18/CHECKS.md).


## 18 November 2026 — fixed models and an original reducing replacement

The two transport routes keep independent supporting models. Derived original,
normalized, head and Standard inclusions place their actual facts into common
fixed models; their bounds form one-way capacities. The bounded replacement
invariant stores one original Standard reduction, both original base scopes,
two actual offsets, the exact context equation and current scopes. Current
reduction is a theorem, not an invariant premise. Binder advance constructs both
next offsets and identifies them with actual Shift outputs using functionality.
The context equation derives the otherwise redundant depth bound.

Structural node counting has its own finite least graph, internally total from
original Scope. The raw term code bounds storage only. The substitution charge
uses its structural count; constructor inversion retains both annotated fields.
Arbitrary head prefixes reuse the established one-step Standard prepend proof.
No normalization or substitution totality premise is introduced. The full counted
substitution induction, setup construction and global budget deduction remain open.
[Verification](verification/combinatory-goal5-internal-counted-substitution-support-2026-11-18/CHECKS.md).


## 18 November 2026 — exact counts through offsets; structural substitution charge

Standard offset transport is proved by bounded target-code induction. Existing
StandardScopes and HeadPathScope derive required source scopes from target scope.
The two scope capacities are explicit numerical guards: the weaker HeadOffset
setup bound alone does not imply them. The binder context uses the proved EA
equality (n+1)+e=(n+e)+1. Both endpoint offsets and target tables are constructed.

For counted substitution retain the native proof's structural node charge
`body_count + nodes(body_target) * replacement_count`. Do not silently substitute
the raw numeric term code for structural size when claiming the global supplied
tower bound. A bounded auxiliary counting graph can track both annotated fields
without changing source syntax, typing or reduction rules.
[Verification](verification/combinatory-goal5-internal-standard-offset-2026-11-18/CHECKS.md).


## 18 November 2026 — numerical offsets without growing models

The numerical compaction experiment succeeds. Original offset scopes place all
intermediate terms in one raw source model; raw compaction recovers each previous
Sub fact in one compact model. Reuse one-insertion transport and adjacent-offset
coherence for the successor. Construct all predecessor offsets from source scopes.
Scoped offset uniqueness needs only a constructed predecessor and original Shift
uniqueness, avoiding another syntax induction.

Weak transport preserves annotations and descriptors. Head transport derives each
intermediate scope; zero-step functionality retains explicit source scope. For
standard transport, derive that scope with the existing HeadPathScope theorem
from target scope, so no new public semantic premise is needed. Keep offset depth,
all models and exact counts fixed during source-code recursion; normalize binder
contexts by the proved addition/successor equality. Global supplied budgets and
soundness still require separate deductions.
[Verification](verification/combinatory-goal5-internal-offset-transport-2026-11-18/CHECKS.md).


## 18 November 2026 — share one head proof across binder depths

Replace the scoped-only draft interface by bounded offset validity: an original
scoped base, its offset witness, the depth guard and current scope. Raw totality's
existing at-offset theorem then constructs every intermediate substitution in the
same model. Scope extraction and weak transport need no recursively larger models.
Prove depth-zero admission and preservation by the actual binder Shift; retain
original scoped-input wrappers. This is a bounded data predicate, not a transport
or totality premise.

Next test offset insertion/substitution by numerical induction with compaction.
Original offset scopes put current terms in a fixed raw source model. Compact
the previous Sub result there, then reuse one-insertion transport and adjacent
offset coherence. This should avoid a duplicate constructor-by-constructor
substitution proof. Replacement reduction and global supplied budgets remain open.
[Verification](verification/combinatory-goal5-internal-head-substitution-2026-11-18/CHECKS.md).


## 18 November 2026 — transport weak reduction by source-code induction

Use the actual input/output substitution node views. Original substitution
interchange supplies the target beta contractum, and original scope preservation
supplies every target scope, including the lifted replacement under the binder.
Function position recurses on the strictly smaller original function code;
substitution uniqueness identifies the two argument outputs. Preserve the literal
WeakTarget descriptor. Construct the thirteen interchange tables plus the target
normalized table at fixed bounds depending only on the original source carrier.

For counted head paths, construct each intermediate substitution with the accepted
raw totality theorem. Lift source weak facts into its fixed output model, then use
the accepted weak-substitution theorem. Scope extraction may enlarge the raw
source model; do not require an arbitrary least-model restriction principle.
Keep count induction and model bounds fixed throughout recursion.
[Verification](verification/combinatory-goal5-internal-weak-substitution-2026-11-18/CHECKS.md).


## 18 November 2026 — construct model packages independently of terms

Reuse one five-table raw-static constructor with a chosen final carrier. It needs
no replacement scope, successful substitution or source model; the separate
`ready` theorem derives the literal static setup from the supplied source model
and target capacity. The interchange package uses it twice, with one enlarged
cancellation output carrier covering raw construction and lower insertion. Its
thirteen tables depend only on the original source bound and support every
interchange instance at that bound.

The all-original source wrapper now constructs the target model/fact with no
auxiliary-model premise. Next use the accepted interchange in weak substitution's
beta case; keep both node views and actual binder Shift. Function position uses
source-code induction. Readback descriptors are unchanged. Supplied tower/work
bounds still require later proof. In model-package manipulations, rewrite named
renaming laws before conversion instead of expanding nested least-model formulas.
[Verification](verification/combinatory-goal5-internal-substitution-models-2026-11-18/CHECKS.md).


## 18 November 2026 — fixed-model substitution interchange

Keep the three source substitutions in one original model. Maintain the
replacement-link substitution in a separate fixed compact model. Under a binder,
proved lower insertion constructs the lifted link; proved raw compaction returns
it to that same compact model. The original source links supply child scopes and
insertion completion supplies the commuting Shift. No recursive carrier growth
is needed. Carry the shifted replacement's scope in the induction invariant;
derive it at the root from the original Shift and preserve it through the actual
source binder links. This scope is needed to construct cancellation at the second
selected variable. The root wrapper also compacts an original replacement link.

This proves original Substitute/Substitute interchange, conditional only on the
explicit model/capacity certificates and original facts. Construct its joint
model package next, then use interchange in the beta case of weak reduction
substitution. The local elementary bounds are not yet the supplied tower or
measured-work comparison.
[Verification](verification/combinatory-goal5-internal-substitution-interchange-2026-11-18/CHECKS.md).


## 18 November 2026 — keep raw substitution within fixed elementary carriers

Construct lifted binder replacements by direct offset renaming of the original
replacement, then use adjacent-offset coherence for the literal original Shift
link. The source-code induction uses one fixed output envelope and retains both
annotated fields. Scope serialization supplies the original Code guards. The
five-table wrapper constructs every auxiliary model inside EA.

Cross-model functionality constructs a common model and identifies the bounded
output with any already accepted output. Compaction therefore reconstructs its
Substitute fact in the fixed model without assuming arbitrary-model restriction.
Use it to return each lower-insertion binder link to a fixed carrier during
Substitute/Substitute interchange, instead of expanding the carrier recursively.
The local fixed-height bounds are not yet the supplied tower or measured-work
comparison. The interchange's selected-variable case also needs original
Shift/Substitute cancellation; prove that small equality law first and combine
it with the now available raw totality when construction is required.
[Verification](verification/combinatory-goal5-internal-standard-substitution-2026-11-18/CHECKS.md).

## 18 November 2026 — recover intermediate scope before insertion

The counted Head and Std Shift lemmas keep exact counts and fixed target
models. Std uses original target Scope: existing StandardScopes reconstructs
source scope, so intermediate Shift witnesses follow from the proved original
Shift totality. This avoids an unproved insertion-totality premise on arbitrary
codes. The wrapper constructs the two target models and both endpoint shifts;
existing insertion models and the extra path-scope capacity remain explicit.

Quantitative beta transport only needs the single-substitution specialization
of native StandardReduction.replaced. Start with the ORIGINAL Substitute graph
and its interchange law, then weak-step/head transport. Audit general environment
replacement separately when constructing replacement readback scripts. Neither
the existing Shift/Substitute square nor arithmetic formula substitution
composition proves the missing original Substitute/Substitute law.
[Verification](verification/combinatory-goal5-internal-standard-shift-2026-11-18/CHECKS.md).


## 18 November 2026 — share path composition and restrict binder transport to Shift

Head-path append and standard prepend have the same four-field count query.
Their actual least models distinguish the meanings, while one bounded count
induction proves both additive-count results. Application lifting constructs
its two target tables once, with a polynomial carrier covering original path
fields, weak witnesses and the scoped argument. Do not enlarge the model at
every head step.

For simultaneous substitution, the native lift_environment uses renamed only
at fsucc. Prove the corresponding original Shift transport at arbitrary binder
cutoff, reusing the checked weak/readback Shift theorem, rather than first
formalizing arbitrary renamings. Keep exact counts. The native forward_fuel
also accepts Std directly; audit whether its use in dependent naturality can
avoid an extra general original-Step codec, without weakening source coverage.
This is a possible further consolidation, not yet a completed bridge.
[Verification](verification/combinatory-goal5-internal-standard-operations-2026-11-18/CHECKS.md).

## 18 November 2026 — keep Robinson Q standalone and induction-free

Root `robinson.mm0` reuses upstream Peano's logical axioms but includes only
Q1-Q7 as arithmetic axioms. Separate successor congruence from injectivity,
and replace induction with fresh-variable nonzero-predecessor existence.
Omit sets, description, substitution notation and downstream definitions.
These are declarations of an independent MM0 theory, not new Rocq assumptions
or an interpretation of Q in PTS-rk. [Verification](verification/robinson-mm0-2026-11-18/CHECKS.md).


## 17 November 2026 — connect original readback to counted standard reduction

Construct the expansion count and standard derivation together by bounded
induction on the original certificate. The count witness is bounded by that
certificate; no standardization or count premise is added to original admission.
Construct the three actual auxiliary models with fixed polynomial carriers and
fixed exponential table-code capacity. Head-path range uses actual external
weak fields, so enlarging the path carrier does not enlarge intermediate terms.

The two readback connections now support the planned arbitrary-reduction
transport argument. They do not replace its missing simultaneous substitution,
original-step composition and quantitative pullback proofs. The local table and
certificate bounds must still be composed with the supplied tower and measured
raw-code selection/work bounds.
[Verification](verification/combinatory-goal5-internal-readback-standardization-2026-11-17/CHECKS.md).


## 17 November 2026 — construct fixed readback tables and erase only once

Structural readback uses intermediate index u and certificate budget `(j+1)*u`
for target code u and exact standard count j. Binary children share intermediate
index x+y and budget `(j+1)*(x+y)`; the literal parent code covers the constructor,
neutral-application and leading-path costs. The head-path model is lifted to the
target normal model while keeping its original local carrier. Actual weak fields
come from path witnesses, not the larger normal carrier. This avoids circular
requirements between scope recovery and the construction bound.

The six enlarged models and the quadratic seed are constructed from the original
carriers. Erase only once after trace construction, retaining the original
certificate, trace and exact count. Local model/certificate bounds are not yet
the global supplied-tower or measured-work theorem. Next construct the converse
readback-to-standard connection for the arbitrary-reduction transport argument.
[Verification](verification/combinatory-goal5-internal-standard-readback-2026-11-17/CHECKS.md).


## 17 November 2026 — separate actual certificate caps from table carriers

Trace-envelope enlargement must reuse a fixed target model during recursion.
Its head bound therefore depends on the actual certificate cap and the new
field envelope, not on the entire source table carrier. With that refinement,
neutral application is a bounded certificate induction in fixed models and
charges each leading expansion once. The exact output count is j+k; the
certificate budget is q+1+j. Carry this trace/count invariant through head paths
and structural readback. Erase to original readback only after the fixed-model
construction; repeated erasure/recoverage would lose the sharper field bounds.
The global supplied-tower and measured-work comparison is still open.
[Verification](verification/combinatory-goal5-internal-neutral-trace-2026-11-17/CHECKS.md).

## 17 November 2026 — bound actual readback intermediates and prove both connections

The auxiliary trace records bounds on every intermediate term and weak witness;
its field envelope is independent of the finite table and certificate bound.
Actual original readback constructs this trace, and arbitrary trace acceptance
erases to original readback with the same literal certificate and annotations.
Both directions are bounded EA inductions; the trace never replaces admission.
For neutral application, enlarge the envelope while keeping the certificate
fixed, then charge each leading expansion once using its actual count. The
complete supplied-tower and measured-work comparison remains open.
[Verification](verification/combinatory-goal5-internal-readback-traces-2026-11-17/CHECKS.md).

## 17 November 2026 — retain expansion counts and intermediate bounds

A certificate envelope alone is not its expansion count. The separate literal
measure graph is now constructed internally; bounded certificate induction
supplies counts, and normal constructor inversion recovers continuation counts.
Its count is bounded by the literal certificate code, not the original proof's
binary length. No functionality or global work theorem follows from this alone.
For neutral application, charge each leading expansion once. Also retain a
uniform bound on actual intermediate term and weak-witness codes: reconstructing
new queries from the whole enclosing carrier would reintroduce model growth
at each recursive call. The required trace invariant and its global supplied-
tower comparison remain to be proved. Existing original checker rules stay fixed.
[Verification](verification/combinatory-goal5-internal-standard-scopes-2026-11-17/CHECKS.md).

## 17 November 2026 — additive readback budgets in one fixed target model

Prepending a head path must also accept a readback already constructed in the
larger target table. Retaining an accumulated certificate budget k gives the
output budget j+k for a path of length j. The bounded induction constructs
actual certificates under a fixed elementary envelope and keeps the target
model unchanged. Requiring every recursive input readback in the OLD table
would unnecessarily force model enlargement at each structural recursive call.
The old-table input theorem is a corollary of the stronger additive statement.
This is a local certificate bound, not yet a global tower or measured-work bound.


The eleven-module implementation passes [fresh verification](verification/combinatory-goal5-internal-standard-transport-2026-11-17/CHECKS.md).

## 17 November 2026 — separate head-path transport from structural transport

Removing an actual weak head step decreases the literal readback certificate.
Bounded course-of-values induction extends this to counted head paths without
enlarging the normal model. Keep the relation's finite least model and its
actual existence deduction explicit. The resulting code bound is local;
it does not establish the global supplied tower or measured-work bound.

For the remaining arbitrary-reduction transport, use the existing native
standardization dependencies as the proof specification. The auxiliary coded
standard relation must retain both annotated fields and explicit step counts.
Do not confuse construction of this finite graph with its normalization,
coverage or transport theorem. Dependent substitution readback remains open.


## 17 November 2026 — distinguish renaming from dependent readback compatibility

Typed local constructors can bound decoded numeral values by their actual
numeral codes, using the proved original-model Natural bound. They need not
require the entire external syntax carrier below the typing carrier. Quotation
can enlarge only the normal and entry tables, retaining syntax and worker
tables and all original rules. The eight local-case modules and four counted-head-path modules now pass
fresh acceptance; see the typed-cases verification archive.

Do not confuse `ArithmeticHereditaryNaturality` (renaming/alignment) with the
native dependent substitution square in `NormalTypeSubstitutionReadback`.
The latter uses `NormalizationScriptWorkers.replacement_value` and
`ReadbackTransport.forward`; their internal actual witness constructions are
still obligations. Keep their readback facts explicit in local application
assembly. Complete them before claiming joint typed totality. A generic
unbounded totality statement is not the EA target: the final induction must
remain bounded by the supplied tower certificate.

## 17 November 2026 — shared single-substitution model construction

The seven lookup/identity tables use bounds depending only on the old source
parameters. Their bounded package can be conjoined with the unchanged 53-table
typed-lift package instantiated at a larger numerical seed. The readiness
deduction supplies all single-substitution conditions for arbitrary selected
witnesses. Construct the small identity internally and return its literal
extension, retaining the old source classifier for lambda values.

The remaining joint induction must track actual term/output bounds separately
from model carrier bounds. A fixed elementary overhead for one model
construction does not by itself bound repeated construction along a rank
descent. No complete tower or measured-work bound is claimed here.

[Verification](verification/combinatory-goal5-internal-typed-single-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — earlier lookup normality and shared model packages

Complete old-context lookups in a syntax model chosen from the source
context carrier, while retaining the old typing normal carrier. Recover any
later lookup there using constructed lookup existence and actual uniqueness;
derive normality in the earlier identity model. For cancellation recover
Shift in the worker root model using this normality, rather than trying to
fit the larger lookup type into the original source shift carrier.

The single-substitution numerical template enlarges the old target to cover
both identity work and the single-constructor heads. Reuse the unchanged
53-table lift package and construct seven earlier lookup/identity tables.
The two witness blocks can be conjoined: their numerical bounds depend on
source parameters only. A checked readiness theorem derives all 13 actual
single-setup clauses from the selected models. This avoids reproducing the
53-table quantifier assembly; no success assertion is added to the setup.

## 17 November 2026 — acyclic model construction and small identities

The model dependency order is source typing transport, enlarged old target,
worker transport, target typing transport, final source, final target.
The original setup is satisfied by an actual 53-table bounded package.
No environment success or totality assertion is placed in its model conditions.
The old destination is enlarged through actual least-relation inclusion before
applying the typed lift. Bounded-block mapping replaces repeated witness
bookkeeping. This is an elementary model-existence result; a quantified bound
for all model construction and operational work remains part of step 2.

For typed single substitution, construct identity models before the larger
worker model and retain the literal small identity E. Build GExtend E u and
use with_identity cancellation. Requiring a later worker-root Push in the
earlier identity source via with_push would create an unnecessary bound cycle.
The typed-single continuation must also recover original context lookups in
a sufficiently large earlier model before deriving their normality.

[Verification](verification/combinatory-goal5-internal-typed-models-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — typed binder lifting and model separation

Enlarging a finite source model does not license reclassifying an old
entry at the larger carrier. Recover the original lookup and classifier,
and recover a small-model Shift from old scope and actual Shift uniqueness.
The first full environment lift is constructed at depth one, retaining its
root at the OLD context depth; a generic iterated lift's successor-depth
root is too weak for replacement lifting. Exhaustive original Lookup views
then construct fresh and successor entries, and the full completed typed
environment follows. No destination success or lookup completeness is assumed.

The next model instantiation is acyclic: source typing transport; enlarged old
target; worker transport; target typing transport; final source and target.
It must prove all numerical covers, not assume the setup is satisfiable.
Compositional height proofs replace expanded VM calculations that timed out;
the carrier/table heights 197/202 are storage estimates only.

[Verification](verification/combinatory-goal5-internal-typed-environments-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — total source lookups and finite-model enlargement

Source-model enlargement can expose new original Lookup facts. The typed
environment therefore includes actual totality of source lookups, constructed
from original Context scope. Inclusion exports an old witness; lookup
uniqueness identifies it with the newly exposed fact. Classifier inclusion
then preserves the entry. Context lookup construction keeps the unshifted
source declaration and its Scope, so the offset is bounded by source context
length instead of iterating a coarse envelope on its own outputs. Source and
destination finite carriers remain separate. No original typing rule or
success predicate is changed.

[Verification](verification/combinatory-goal5-internal-context-lookup-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — witnesses, finite carriers and output bounds

The typed environment returns actual destination lookup and replacement/type
witnesses. Source context/classifier and destination computation models are
separate. Lambda shape is bounded by its own subject code, so it cannot become
false merely because a model is small. The replacement output envelope is
separate from the larger worker storing its computation. Source lookup
existence must also be supplied by a proved constructor before source-model
enlargement; it must not be silently inferred from conditional entries.
The next lookup proof retains the unshifted declaration and its source Scope,
then uses direct offsets bounded by source context length, avoiding iterated
coarse envelope growth. These are internal proof interfaces, not added PTS
premises or assumptions of the theorem to prove.

[Verification](verification/combinatory-goal5-internal-typed-hereditary-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — construction complete; retain the resource budget

`ArithmeticWorkerConstruction.replace`, `apply_worker` and `substitute`
construct destination success and output Shift by induction over all 21
original worker clauses. Source success, source normality and genuine input
bounds remain explicit; recursive destination success is a conclusion.
One induction covers unchanged input, equal cutoffs for binder lifting and
successor input cutoff for substitution. `ArithmeticWorkerConstructionLift.construct`
also constructs the literal next environment and its replacement from a
scoped root and full-lift representation. `ArithmeticWorkerConstructionModels`
constructs all 19 auxiliary models internally at acyclic elementary bounds.
Closed EA universal deductions are included. No original typing or worker
rule changed. These theorems transport source success; they do not establish
typed totality, bounded soundness or consistency.

Keep the source-scope bound independent of the larger transport syntax carrier.
Normalize large existential bounds before elimination to avoid expanding the
new assumption together with its context. The equal-cutoff mode shares the
existing induction and the old special cases are concise corollaries.
The typed totality induction must additionally carry a supplied tower budget;
its resource bound is not furnished by this transport package.

[Verification](verification/combinatory-goal5-internal-worker-construction-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — one construction induction for three cutoff modes

Typed environment lifting needs equal input and output cutoffs, whereas the
beta substitution branch needs successor input cutoff. Include both, together
with unchanged-input mapping, in the same joint Replace/Apply/SubstituteForm
invariant. The common binder and application proofs remain shared. The
existing EnvShift-to-zero-map bridge supplies the base alignment; do not
reprove it or confuse the older accepted-output coherence theorem with
existence of the transported worker. Root depth at most the current ambient
length lets the next full lift satisfy the construction's depth budget.

## 17 November 2026 — separate source output bounds from transport syntax

Use an independent small source-scope model for Shift output bounds. The
transport syntax model must contain actual target environment shifts; using
its own size as the input to the output majorant risks circular coarse covers.
`ArithmeticWorkerTransportSmallScope.recover` constructs a Shift in a fixed
small model, exports it and uses original functionality to identify an
arbitrary supplied large-model output. `Root.construct` then constructs the
actual Push-zero environment at fixed elementary bounds from the source.

The recursive rooted state needs only depth <= Succ n, source EnvScope of the
root and its full-lift representation. The append certificate already bounds
the current environment, so do not duplicate target EnvScope in this state.
Use the existing original-worker normality theorem for source-output scope,
including application intermediates. Keep the joint induction on the small
source worker; its larger destination range concludes existential worker
success. Current code is incremental feedback, not fresh acceptance; see the
worker-construction workspace and live STATE entry.

## 17 November 2026 — fixed full-lift models and constructive worker transport

`ArithmeticIteratedEnvironmentConstruction.construct` constructs the full
binder lift at every bounded depth as an offset map followed by an elementary
identity environment. It derives the original EnvScope. `Zero.zero_identity`
anchors depth zero; `Next.construct_next` constructs the next lift with its
original EnvShift and scope, and `lift_step` gives the existing literal binder
certificate. `ArithmeticIteratedEnvironmentModels.universal` constructs all
eight auxiliary models internally at explicit acyclic elementary bounds from
the two original source models. Closed EA universal deductions are included.
No original typing or worker rule changed. This is not worker totality or
bounded soundness.

Use fixed bounds computed from the original source bounds; do not expand a
carrier once per binder. The independent offset-map and append models make
these bounds acyclic. Retain a scoped root and full-lift representation in the
worker invariant to control the arbitrary entry allowed by alignment.

Rocq -time isolated model assembly timeouts to conversion after rewriting a
new witness together with its context. Normalize the existential formula
before elimination, keeping its resulting context fixed. All timeouts are
retained; the resulting complete model assembly passes in 3.253059s.

[Verification](verification/combinatory-goal5-internal-iterated-environments-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — keep offset-map and append carriers independent

`ArithmeticEnvironmentAppendTotality.append_total` constructs an actual
append from two original EnvScope facts. It retains the source-dependent
output envelope and derives original EnvScope at the sum of their lengths.
`ArithmeticEnvironmentAppendShift.through_shifts` derives the original EnvShift
between appended environments from actual shifts of both parts.
`ArithmeticEnvironmentAppendBridge.construct_shifted` also constructs the
destination append witness and its scope; closed EA universal totality and
compatibility deductions are included. Finite models and numerical covers
remain explicit. No original typing or worker rule changed. Full binder
lifting, worker construction, measured raw work and consistency remain open.

The coarse map bridge requires its worker carrier to contain queries over
map outputs; append construction requires its auxiliary carrier to cover
source-worker inputs. Reusing one auxiliary instance would impose circular
bounds. Use independent instances of the same four-clause program, then a
larger final worker carrier. Choose the offset completion syntax and worker
carriers equal so the existing identity construction supplies ambient n+d
scope directly. This yields a fixed acyclic sequence of elementary bounds.

[Verification](verification/combinatory-goal5-internal-environment-append-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — map original environments at fixed offsets

`ArithmeticOffsetScope.scope_offset` derives original Scope at every bounded
offset by numerical induction in fixed finite models. `ArithmeticOffsetEnvironmentTotality.map_total`
constructs a pointwise mapped environment, its source-dependent envelope and
original EnvScope. `ArithmeticOffsetEnvironmentZero.zero_identity` anchors
zero-offset maps; `ArithmeticOffsetEnvironmentCoherence.adjacent` derives the
ORIGINAL EnvShift between consecutive maps. `ArithmeticOffsetEnvironmentBridge.construct_step`
constructs BOTH maps, retains both scope certificates and envelopes, and links
them by that EnvShift. Closed EA universal totality/coherence deductions are
included. Models, source scope and numeric covers remain explicit. The separate
four-clause auxiliary graph also contains literal append constructors; append
totality and full binder lifts are still open. No original typing or worker
rule changed. These are operation constructions, not raw-work bounds or a
consistency deduction.

Pointwise offset maps now supply the original entries in each iterated lift.
Append the elementary identity environment to recover the full binder lift;
its construction must retain a source-dependent envelope and original scope.
Keep actual worker success and measured raw-code selection separate from
accepted-output coherence laws.

[Verification](verification/combinatory-goal5-internal-offset-environments-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — anchor offsets and reuse original scope preservation

`ArithmeticOffsetShiftCoherence.adjacent` constructs the ORIGINAL Shift
between accepted auxiliary outputs at offsets d and d+1. All six literal
clauses close a source-code induction, including annotated binders.
`ArithmeticOffsetShiftZero.zero_identity` separately proves that every accepted
zero-offset output equals its original input. Both have closed EA universal
deductions. `ArithmeticOffsetShiftBridge.zero_fact` constructs the actual
zero-offset identity fact from original Scope; `construct_step` constructs
BOTH consecutive outputs and their original Shift in fixed finite carriers.
`one_shift` identifies the first step from the original term. Models, source
Scope, cutoff and numerical covers remain explicit; no missing intermediate
worker is assumed. This is not yet environment lifting, replacement transport,
a raw-work bound or a consistency deduction.

The fixed-carrier offset construction now supplies actual intermediate
witnesses, so numerical induction can reuse original Shift scope preservation
without increasing carrier height at each step. Extend the same representation
to environments before proving replacement transport; keep actual worker
success and measured raw-code selection separate from accepted-output laws.

[Verification](verification/combinatory-goal5-internal-offset-coherence-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — one source-code bound for arbitrary offsets

`ArithmeticOffsetShiftTotality.shift_total` constructs a bounded auxiliary
offset-renaming output from every actual original Scope fact, for every
admissible cutoff and bounded offset. All six syntax clauses retain annotations.
The source-code induction reuses one fixed carrier, with an elementary bound in
the original codes and offset; it does not iterate a bound once per binder.
`ArithmeticOffsetShiftModels.universal` constructs the larger original model
and the offset model internally, with a bounded uniform certificate for all
source inputs within the supplied source-model bound. Only that original
source model remains an input. The auxiliary graph adds no original typing,
Shift or hereditary rule. Its original-Shift and worker bridges are still open;
this is not replacement transport, a runtime bound or a consistency deduction.

Keep the auxiliary construction separate from its original-operation bridge.
A uniform elementary storage envelope avoids the unproved height growth of
iterated loose shift bounds. It does not itself account for raw plan selection
or execution work. The next law must construct original Shift facts between
adjacent offsets, and those facts must feed actual hereditary constructors.

[Verification](verification/combinatory-goal5-internal-worker-transport-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — joint coherence and constructive transport are distinct

`ArithmeticHereditaryNaturality` closes one remembered finite-relation
induction over all 21 original hereditary clauses. `mapped_replace`,
`aligned_replace`, `apply_shift`, and `substitute_shift` construct the actual
original Shift of outputs from accepted source and destination computations.
The last law concerns substitution at zero. Binder/application proofs share
both replacement modes and retain annotations. Beta uses actual Push alignment
and the aligned replacement component, without presuming a successful
intermediate replacement. `universal` is a closed EA deduction of the joint
invariant. Finite models, numeric covers and BOTH worker facts remain inputs:
this proves coherence, not destination worker totality or consistency.

The simultaneous induction closes the beta equation without a missing
intermediate replacement. It does not construct the destination computation.
Keep that existence obligation explicit. For the construction experiment,
avoid iterating a loose one-step size envelope once per binder: its resulting
tower height has not been justified against original binary source length.
Investigate direct offset renaming and uniformly bounded iterated lifting.

[Verification](verification/combinatory-goal5-internal-worker-coherence-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — aligned lookup closes both insertion branches

`ArithmeticEnvironmentAlignmentShift.through_shifts` and
`ArithmeticEnvironmentAlignmentLift.lift` construct alignment under actual
EnvShift and binder lifting in the same four-clause auxiliary table.
`ArithmeticIdentityAlignment.identities` proves alignment of successive actual
identity environments at every admissible cutoff. `ArithmeticPushAlignment.at_zero`
constructs alignment at (Succ k,k) from the actual argument Shift and both
cutoff-zero Push facts. `ArithmeticAlignedLookup.lookup_transport` constructs
both lookup branches, below and above insertion; `lookup_naturality` in the
agreement module gives the actual Shift for every accepted bumped-index lookup.
Complete bounded inductions and closed EA universal deductions are included.
Finite models, source facts and numeric covers remain explicit. This is not
replacement totality or internal consistency.

The next hereditary induction tracks mapped and aligned replacement together.
Under binders, both cutoffs increase. At beta, cutoff-zero Push alignment
supplies the exact environment relation needed by aligned replacement.

[Verification](verification/combinatory-goal5-internal-worker-naturality-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — simultaneous coherence at beta

Separate accepted-output equalities cannot be composed through an intermediate
replacement whose success is unproved. The beta case instead requires a joint
invariant: same-input replacement under a pointwise map, and shifted-input
replacement under simultaneous insertion/output renaming. Substitution at zero
uses identity alignment at (k,k), extended by the actual argument Shift to
alignment at (Succ k,k). Prove these operations before the joint worker induction.

Pointwise maps and alignment share one four-clause finite least graph. The
pointwise component remains independent of alignment and has exact opcode
inversion. This avoids another oracle or an intermediate replacement premise.
`ArithmeticEnvironmentMapSeed.from_shift` constructs a pointwise map from
actual EnvShift. `ArithmeticEnvironmentMapShift.through_shifts` and
`ArithmeticEnvironmentMapLift.lift` construct transport and binder lifting
in the same fixed auxiliary table. `ArithmeticMappedLookup.lookup_transport`
constructs a destination value with both its actual lookup and original Shift;
`ArithmeticMappedLookupAgreement.lookup_naturality` identifies every accepted
destination lookup with that witness. Complete bounded inductions and closed
EA universal theorems are included. The four-clause graph also contains
simultaneous input-insertion/output-renaming alignment, with exact inversion
and both constructors. Its lifting and identity/Push laws remain open.
Models, source facts and numerical capacities remain inputs. These are
constructive operation lemmas, not typed totality or EA consistency.

[Verification](verification/combinatory-goal5-internal-output-renaming-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — input-shift coherence and constructive next boundary

The accepted equation is proved on source codes, independently of normality
or typing. The larger lookup carrier and separate fixed insertion carrier
supply its variable and binder cases. Output existence remains a separate
obligation. For output renaming, reuse the existing constructive shift-square
completion with a cutoff-indexed pointwise environment map; do not add a
replacement-success premise to the eventual typed totality theorem.
`ArithmeticReplaceInputShift.input_shift` proves replacement coherence under
literal source shifting and environment insertion, by complete bounded
source-code induction. The five constructors retain all annotations. The
closed EA deduction `ArithmeticReplaceInputShift.universal` quantifies the
actual model parameters and operation fields. Lookup and binder lifting are
constructed internally in fixed auxiliary carriers. The conclusion equates
two accepted replacement outputs; it does not construct the target output.

[Verification](verification/combinatory-goal5-internal-replacement-coherence-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — separate insertion and environment carriers

Keep the auxiliary insertion table's capacity independent of the environment-code
bound. Lookup transport takes explicit cutoff and destination bounds; shift
transport takes a cutoff bound and obtains environment bounds from actual shifts.
This allows the same insertion table to be used again under a binder, without
requiring a finite carrier to contain every tuple of all of its own elements.
The original two-clause insertion relation and hereditary program are unchanged.
`ArithmeticEnvironmentInsertionLookup.lookup_transport` constructs the two
lookup branches through literal insertion, by bounded numeric-index induction.
`ArithmeticEnvironmentInsertionShift.shift_transport` constructs insertion
between actual shifted environments by complete source-code induction.
`ArithmeticEnvironmentInsertionLift.same_table` composes shift and binder lifting
inside one fixed insertion table. The two-clause insertion model is itself
constructible. Its carrier is separate from the environment-code carrier;
explicit cutoff/destination and binder bounds prevent repeated capacity growth.
Original models, accepted source facts and numerical bounds remain inputs.
These are operation-coherence deductions, not typed totality or consistency.

[Verification](verification/combinatory-goal5-internal-environment-insertion-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — constructed replacement and input insertion

Keep source identities in one elementary carrier and construct output replacement
in a separate carrier. This discharges lookup/lift existence without adding
operation-success assumptions. Strict source-code descent checks every normal
constructor; the atomic wrapper reuses its case proof at the same source code.
`ArithmeticIdentityReplacementTotality.replace_identity` constructs literal
identity replacement on all normal and atomic-normal inputs by complete bounded
code induction. Actual lookup and binder lifting are constructed. The closed
`ArithmeticIdentityReplacementTheorem.universal` also constructs the finite
hereditary models and an environment whose identity and replacement facts occur
in the same output worker. Original syntax/normality certificates remain inputs.
Worker/table and auxiliary-entry/table storage heights are 66/71 and 93/98 above
the source normal carrier. These are not source-worker running-time bounds.

For input-shift coherence, use the pure auxiliary relation
`Insert(0,E,E&u)` and `Insert(k,E,F) -> Insert(k+1,E&v,F&v)`.
Prove lookup transport by numeric index induction, then its stability under
actual environment shifts and binder lifting. This relation has no external
semantic premise and does not alter the original worker. Repeated generic shift
bounds must not multiply tower height by an already-large intermediate code.

[Verification](verification/combinatory-goal5-internal-identity-construction-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — fixed elementary identity carrier

Identity construction now uses one padded envelope indexed by list length
and an upper bound on variable indices. Its bounded inductions construct
actual list and shift facts; no shift-success premise is added. This avoids
repeatedly applying a general envelope to the preceding list code. The
result keeps the original scoped-identity package and finite program.
`ArithmeticElementaryIdentityModels.universal` is a closed EA deduction
constructing the original scoped-identity package, including its finite models.
Bounded length induction constructs consecutive lists, their actual shifts,
and identities in one elementary carrier. The carrier and table-code storage
bounds have fixed heights 39 and 44 above the context length. The previous
supplied-tower theorem is unchanged. These are storage bounds, not the final
source-worker work bound.

[Verification](verification/combinatory-goal5-internal-elementary-identities-2026-11-17/CHECKS.md). Step 2 remains open.

## 17 November 2026 — identity equations and elementary construction bounds

One joint invariant derives identity replacement on normal forms and literal
application on atomic forms. Atomic-to-normal promotion fits the same carrier
because its wrapper opcode has a smaller code. The binder case uses the actual
shifted consecutive-variable invariant; the application case excludes beta.
[Verification](verification/combinatory-goal5-internal-replacement-laws-2026-11-17/CHECKS.md). Existence remains separate.

For construction, reuse the existing consecutive-variable and EnvScope relations.
Build lists with a padded envelope indexed by their length and an upper bound
on their entries, rather than repeatedly applying a general envelope to the
preceding list code. This should give elementary identity construction in one
carrier and avoid multiplying a tower height by an already-large context length.
The existing supplied-tower theorem remains valid and unchanged. This is a
resource refinement, not an added hypothesis on source proofs.

## 17 November 2026 — share the variable-offset argument

The two-clause consecutive-variable relation has actual finite least-model
existence. The newest entry decodes offset i; its parent starts at Succ i.
Complete Shift induction quantifies offsets through B+1 and uses the explicit
cover `query (B+2) W <= L`; the original Natural guard bounds the next offset.
Complete Identity and lookup inductions then give actual identity lookup.
[Verification](verification/combinatory-goal5-internal-identity-laws-2026-11-17/CHECKS.md).

Continue with one joint hereditary invariant: accepted replacement of a normal
input under consecutive variables at zero equals that input; accepted Apply
on an atomic input equals literal application. This is an equation for accepted
outputs. Keep constructing existence, readback and typed validity separately;
do not report the equation as totality.

## 17 November 2026 — use the same finite induction for hereditary uniqueness

The constructed truth-table candidate remembers original worker membership
and compares each accepted output with every bounded second output. All 21
clauses close it using actual syntax, lookup, EnvShift and Push uniqueness.
No normality or rank induction is needed for accepted-output functionality.
[Verification](verification/combinatory-goal5-internal-hereditary-laws-2026-11-17/CHECKS.md).

For actual identity lookup, use a separate two-clause consecutive-variable
list relation: at offset i the newest entry decodes i, and the parent starts
at Succ i. Prove Shift closure, actual Identity membership and lookup by
bounded induction. This design shares the offset argument and avoids requiring
an inverse lookup construction in the same carrier. The graph is auxiliary;
no source rule, primitive or target-assuming hypothesis is added.

## 17 November 2026 — merge accepted hereditary normality into one induction

Use the actual finite least relation and a bounded truth-table candidate
remembering original membership. One invariant covers Replace, Apply and
SubstituteForm; all 21 literal clauses close it. General Push normality is
proved separately by cutoff induction. This avoids an unnecessary rank
induction for normality of accepted outputs. Totality and typed preservation
still require their separate proofs. Functionality should use the same joint
least-relation method, with only original/hereditary model premises.
[Verification](verification/combinatory-goal5-internal-hereditary-normality-2026-11-17/CHECKS.md).

## 17 November 2026 — construct normal entry invariants before typed validity

The two-clause finite-list invariant stores literal external binary facts;
Normal uses its actual normalized-table slot. Complete lookup induction is
generic. Shift induction fixes the context size and descends on the source
list; identity induction descends on context length. Separate carriers and
explicit query bounds prevent identifying table codes or assuming head fit.
[Verification](verification/combinatory-goal5-internal-environment-normality-2026-11-17/CHECKS.md).
Single/lifted normality now follows from those deductions. Continue with general
Push and replacement laws before typed environment validity; none of these
results assumes successful replacement or typing preservation.

## 17 November 2026 — separate scoped construction from normal typed validity

Push functionality keeps ambient size and substituted term fixed; bounded
induction only decreases the cutoff, with two quantified output witnesses.
The beta operation needs cutoff-zero Push, now constructed from supplied-tower
identity availability and original Scope. Binder lifting constructs its actual
shift and fresh-variable scope. [Verification](verification/combinatory-goal5-internal-environment-laws-2026-11-17/CHECKS.md).

Normal typed validity remains a separate obligation. Use one reusable bounded
finite-list invariant whose entry premise is a literal binary fact of an
external model; Normal is a specialization. Its two constructors and least
model must be derived, then connected to actual lookups and shifts. This does
not assume successful replacement, typing preservation or source coverage.

## 17 November 2026 — derive identity capacities from the supplied tower

Use an actual numerical capacity schedule and construct both least models at
each stage. Its entire bounded induction is discharged. A generic EA theorem
bounds arithmetic expressions by syntax-computed fixed tower height; the
environment builder computes to 45. Read spaced digits directly from the
original supplied tower, avoiding a second table or a model-existence oracle.
The literal zero/successor row equations and fixed traversal prove the schedule.
[Verification](verification/combinatory-goal5-internal-environment-builders-2026-11-17/CHECKS.md).

The availability theorem requires rows through `45*(n+1)`. Returned model tables
are bounded by `2^(2*(B+1))`, where B is the terminal sampled carrier; this does
not identify table codes with B or finish the original-length work bound.
Constructed typed environments, hereditary preservation, source coverage and
measured raw-code plan selection remain obligations. Do not promote this
conditional construction deduction into the final consistency theorem.

## 17 November 2026 — source-bounded lookup witnesses

Shifted lookup and scoped lookup totality share the same enlarged query bound,
`query EnvGet [W;W;W]`, while every returned value remains bounded by W.
Both complete inductions descend on the original list code. This supports
constructed finite environments without assuming lookup success or an output
oracle. Existing functionality supplies comparison of arbitrary accepted values.
[Verification](verification/combinatory-goal5-internal-environment-lookup-2026-11-17/CHECKS.md).
Identity and Push construction and the normal replacement laws remain necessary;
these lookup deductions alone do not establish a typed environment.

## 17 November 2026 — shift finite environments with original-input bounds

Complete EnvShift totality constructs both parent and value witnesses. The
source environment code indexes a fixed-seed envelope; recursive output codes
are not reused as new envelope inputs. Original Shift totality and output Scope
supply each entry. Complete EnvShift functionality is proved separately.
[Verification](verification/combinatory-goal5-internal-environments-2026-11-17/CHECKS.md).
Next derive direct lookup transport with an actual shifted-value witness still
bounded by the source carrier. Typed environment construction and hereditary
preservation remain obligations. Do not instantiate these enlarged-carrier
lemmas with an impossible capacity from a finite carrier into itself.

## 17 November 2026 — finite list environments for the hereditary graph

Encode finite substitution environments using the existing GEmpty/GExtend tree
constructors as lists, independently of typing contexts. EnvGet is direct lookup;
EnvShift maps original Shift at zero. Identity and Push construct the actual
variable environments through that map. Replace follows the existing form worker;
Apply beta at successor rank calls SubstituteForm at its predecessor. The graph
has 21 positive clauses relative to original Scope/Natural/Shift certificates.
[Verification](verification/combinatory-goal5-internal-hereditary-2026-11-17/CHECKS.md).

Finite graph existence and all constructors are deductions, with no successful-
worker premise. Complete lookup functionality and scoping/index induction are
proved. Next derive shift and lookup totality in explicit enlarged carriers,
then construct the typed single/lifted environments. Do not confuse graph
existence with totality, native worker agreement, typing preservation or source
coverage. These remain obligations, as does measured raw-code plan selection.

## 17 November 2026 — joint insertion closes with original membership retained

The actual joint Wf/Typing property is now closed under every literal auxiliary
rule. The candidate stores original membership alongside the property;
positivity reconstructs original heads before applying induction. Hidden
classifier and application witnesses are constructed from original subject and
readback endpoint scopes. The Typing conclusion includes target context Wf.
[Verification](verification/combinatory-goal5-internal-typing-insertion-2026-11-17/CHECKS.md).

The next internal proof must faithfully encode normal-form hereditary replacement,
not assume a successful replacement oracle. Its native proof uses constructed
single/lifted typed environments and the old function's classifier for rank
descent when replacement creates a lambda. Joint insertion now provides the
binder typing transport. Raw typing and worker admission depend on this step.
No native theorem is treated as an EA deduction, and history-plan existence
still does not establish measured selection from the raw proof code.

## 17 November 2026 — derive all insertion envelopes from admissible bases

The finite admissible-base table and complete insertion envelope/scope induction
are now proved. Its actual Separation certificate supplies declaration bounds,
target Wf and independently constructed raw Context. Both insertion constructors
fit one fixed carrier; lookup no longer asks for a target Context premise.
[Verification](verification/combinatory-goal5-internal-context-base-2026-11-17/CHECKS.md).

For joint Wf/Typing induction retain original membership alongside the concrete
property. Positivity reconstructs each original head before installing its
induction conclusion; the candidate truth table is not a least model.
Return target context Wf alongside Typing. Hidden domain/body Shift witnesses
come from original typed SUBJECT scope; readback intermediates have endpoint
scope. General type-scope normalization is stronger than needed here. Fixed
carrier order and capacities are recorded in the typing-insertion workspace's
NEXT.md; concrete joint closure remains open.

## 17 November 2026 — lookup transport and bounded insertion bases

Lookup insertion now uses original Context serialization for the Code guards,
actual bounded shifted parent-type/index witnesses, and reverse ordered Shift
completion. Its complete induction runs on the original source context code.
The base relation is deliberately an arbitrary external guarded table; lookup
does not assume it is the target auxiliary least model.
[Verification](verification/combinatory-goal5-internal-context-insertion-2026-11-17/CHECKS.md).

For the joint Wf/Typing invariant, restrict base extensions to original bounded
fields using an actual finite Separation table. Each entry must carry actual
target Wf and independently constructed raw Context. This gives the initial
declaration bound needed to derive all insertion envelopes. A root envelope
alone cannot imply the smaller parent envelope when the Wf proof descends.
Nor can final target Wf be used to recover raw Context in a smaller model:
that would reverse the serialization capacity ordering. The scoped base/lift
constructors are proved independently of target typing. Next derive their
uniform closure for every insertion, then discharge the actual joint
least-relation invariant. No target theorem is assumed by this interface.

## 17 November 2026 — preserve original certificates through insertion

The joint WeakTarget/ReadN/ReadA proof uses complete induction on the ORIGINAL
certificate code. First derive both endpoint scopes. Construct each shifted
hidden intermediate from its original code, then reuse it in both recursive
premises. Beta reconstructs the shifted annotated application/lambda and the
actual original Substitute fact; discarded certificate-shape guards remain.
A record of arithmetic terms packages fixed source/scope/replacement/insertion/
output carriers. Its conditions are explicit existing model and capacity
formulas, with no semantic assumption hidden in the record.
[Verification](verification/combinatory-goal5-internal-readback-shift-2026-11-17/CHECKS.md).

Next use bounded context insertion and joint least-relation induction for
Wf/Typing. Include context preservation in the Typing invariant: the product
body supplies its normalized domain through its context, whose classifier need
not have a smaller raw code. Insertion at cutoff zero starts from an actual
well-formed target extension; lifting adds an actual Shift declaration without
assuming the lifted context is well formed. Preserve bounds in the original
context code and fixed seed throughout. These constructions remain open.

## 17 November 2026 — fixed original-source carriers close substitution transport

The accepted constructive insertion/substitution theorem retains the old
Substitute and input Scope facts in B, replacement scopes in V, inserted codes
in Z and the final substitution in W. The capacities are `scope_limit(B) <= V`,
`ShiftEnvelopes.limit(V) <= Z` and `SubstitutionTransportCarrier.limit(Z) <= W`.
Each binder replacement is shifted from its ORIGINAL old code in V. Reverse
Shift completion derives the new link; Scope serialization derives the original
Code guard. The coarse envelope is never iterated on an expanded replacement.
All source-code induction obligations are discharged.
[Verification](verification/combinatory-goal5-internal-substitution-2026-11-17/CHECKS.md).

For readback insertion, first derive input and output Scope jointly for
WeakTarget, ReadN and ReadA, by certificate-code induction. Original readback
certificates remain unchanged under insertion. Scope construction must cover
every hidden intermediate; no scoping or transport table is assumed. This is
still preparation for actual internal bounded soundness and the literal cut.

## 17 November 2026 — preserve the original Code guards in transport

The original Substitute leaves require `Code` on their replacement. Scope is
not that guard: Code is introduced only by the original Binary bridge. The
accepted serialization construction derives that bridge, with positive binary
witnesses, the original pair equation, bit-length bounds and a fixed input-code
envelope. Numeral and Scope induction share one bounded syntax interface.
[Verification](verification/combinatory-goal5-internal-transport-2026-11-17/CHECKS.md).

Reverse ordered Shift completion now constructs the missing binder link from
the other three actual edges and its new-head bound. For substitution transport,
keep source Substitute/Scope in B, old replacement scopes in a fixed larger
scope model, and all shifted original replacements in a fixed shift model.
Serialize those shifted scoped outputs in the final model for the required
Code guards. Constructive transport and its fixed capacities remain open;
neither agreement nor serialization alone proves substitution preservation.

## 17 November 2026 — construct normal readbacks; retain original lifting inputs

`ArithmeticNormalQuotation.quote_normal` now constructs scripts, including
their original ReadN/ReadA facts, rather than only comparing supplied scripts.
Atomic scripts use exponent `E(t)=2^(16*(t+1))`; normal scripts use `2*E(t)+2`.
The extra pair covers the wrapper. Six exponent slack steps cover binary
assembly, supplied by the original parent-code gap. All induction is internal.
[Verification](verification/combinatory-goal5-internal-contexts-2026-11-17/CHECKS.md).

For constructive substitution transport, first complete insertion squares in
the opposite direction. Then try constructing each lifted replacement from
the corresponding ORIGINAL replacement code, with fixed scope/shift/target
models. Reverse completion should recover the required binder link. This avoids
reapplying a coarse envelope to generated outputs. The complete construction
and its bounds remain obligations; this is not yet a preservation theorem.

## 17 November 2026 — bounded construction, not only agreement of Shift facts

The accepted `ArithmeticShiftTotality.shift_total` constructs an original Shift
witness from an original Scope fact and cutoff k<=n, in a single larger model.
Its output envelope is `u+16 <= 2^(2^(16*(n+t+1)))`. The elementary carrier is
fixed from the source bound B; binder depth uses the original parent-code gap.
No recursive output becomes the input to a new envelope in this theorem.
[Fresh verification](verification/combinatory-goal5-internal-renaming-2026-11-17/CHECKS.md).

Do not iterate this coarse bound to justify repeated lifted replacements in
substitution: the needed original-source invariant must cover those separately.
Next construct readback certificates for normal inputs (identity alone only
compares existing certificates), then transport readback and jointly preserve
context insertion and typing. These remain proof obligations, not semantic
premises or reasons to replace the original typing judgment.

## 17 November 2026 — fixed carrier for interchange; joint preservation next

Constructive insertion completion discharges its child query bounds from the
root bound. In substitution interchange, original facts stay in source carrier
B while the newly derived binder replacement Shift uses a single larger carrier
bounded by `invoke Shift [B;B;B]`. The public original-fact theorem constructs this
least model inside EA. No intermediate model or recursive theorem is assumed.
[Fresh verification](verification/combinatory-goal5-internal-interchange-2026-11-17/CHECKS.md).

For the next typing-preservation proof, explore joint context insertion and
WF/Typing preservation through the existing least-relation induction. The
context insertion relation should retain a valid base extension and original
Shift facts on later declarations. Lifting it under a binder requires no target
WF premise; joint induction should construct that WF evidence. This is a proposed
invariant, not a proved replacement for native derivation-size induction. Raw
subject-code induction cannot justify a recovered context classifier. Bounded
operation/readback witness construction and exact source coverage remain open.

## 16 November 2026 — distinguish insertion agreement from construction

Normal-input readback identity shares strict-source induction for normal and
atomic inputs; the atomic wrapper reuses the atomic case proof without a
same-source induction call. Ordered Shift commutation retains all four original
facts and derives output equality. Substitution under a binder additionally
needs the missing fourth Shift edge constructed from three edges, with its
new head bound. Agreement alone does not provide that fact. Concrete typing
preservation must use least-relation/derivation induction: a recovered context
classifier need not have a smaller subject code. The finite truth-table
induction helper preserves this obligation rather than assuming preservation.

## 16 November 2026 — recover original scopes with shared bounded induction

Typing normality uses the proved normal Lookup and cross-model readback
normality; the intermediate auxiliary model is constructed inside EA rather
than supplied as a semantic premise. One joint source-code induction recovers
original Scope for normal, atomic and typed subjects. Context-code induction
then recovers original Context from auxiliary well-formedness. The composed
typing-scopes deduction retains explicit polynomial capacities for the source
envelope. These are preservation components, not source coverage or soundness.
Continue with normal-input readback identity and annotated operation laws.

## 16 November 2026 — enlarge relative tables and recover contexts directly

Relative least-model inclusion is derived by internal induction, enlarging local,
recursive and external carriers with every guard retained. Typing recovers an
existing well-formed-context fact by strict subject descent; no newly constructed
Wf head or extra bound is needed. Lookup normality descends on context codes and
uses the actual enclosing Shift at each declaration. The combined source bound
V+B supplies one Scope-query bound and one sum of Normal/AtomicNormal-query
bounds, covering discarded intermediates. These deductions do not assert typing
preservation, worker admission or source coverage.

## 16 November 2026 — discharge readback induction before typing coherence

Atomic/weak exclusion uses smaller source codes. Readback uniqueness instead
uses the first certificate's code: weak-head functionality identifies expansion
intermediates, then the smaller continuation supplies readback agreement.
Both normal and atomic cases share one bounded induction property.
Normality uses a separate target carrier bounded by the sum of the two literal
normal-form queries on source-bounded fields. Every constructor has an actual
EA deduction and explicit head bound. These results do not assert readback
existence, typing preservation, successful worker admission or source coverage.

## 16 November 2026 — separate auxiliary relations from original syntax facts

The normalized typing/readback program has its own finite least relation.
Recursive premises refer to that relation; external premises retain literal
guarded facts of the ORIGINAL syntax/checker relation. Both table bounds and
all local-variable bounds survive inversion and construction. The 40 concrete
clauses distinguish weak readback from strong checking, including the syntax
of discarded beta certificates. Weak-head functionality uses original
Substitute functionality and discharged smaller-source induction. Finite-model
existence and these local laws do not establish auxiliary source coverage or
typing/worker preservation; those must be derived internally next.

## 16 November 2026 — bound new facts and separate substitution carriers

Original finite-model closure introduces a fact only when its literal head fits
the carrier. Numeric witness existence now derives that bound explicitly; EA
halving and bounded value induction construct Positive witnesses, then Natural.
For Scope weakening and Shift scope preservation, every recursive target head
fits below its parent, including the binder's successor context length. This
leaves only the new root bound in the final deductions.

Substitution can shift a replacement that is later discarded, so the final
output cannot bound all intermediate scope queries. Use a source carrier B and
a larger target carrier covering `invoke Scope [B;B]`. Original source facts
bound the fields; prove least-model inclusion internally, then use the larger
model for constructed scope facts. This is a preservation proof strategy, not a
claim that substitution or full bounded soundness has already been proved.

## 16 November 2026 — quantify changing operation parameters in induction

Shift functionality descends on the original input term code and quantifies
all bounded cutoffs, so binder recursion can use the successor cutoff.
Substitution also quantifies the replacement: its binder first shifts that
replacement, with agreement supplied by the proved full Shift functionality.
Lookup descends on the context code and quantifies its index. Actual child
facts supply every parameter/output carrier bound. Do not retain recursive
functionality as an extra semantic premise. Original clause inversion retains
all witnesses and guards, and source constructors share the same case proofs
where their clauses agree. These are concrete EA deductions, not an implicit
port of native operation correctness or a soundness/consistency theorem.

## 16 November 2026 — preserve the original trace's witness bounds

The predicate-only flattening already bounds original existential witnesses
and arithmetic graph values by w. Retain these bounds when eliminating the
graphs. Bounded clause induction then applies directly to original traces;
the clause head bound follows from its literal table digit. EA also derives
p <= w. Neither this implication nor the finite positive model's existence
supplies semantic preservation or Bottom exclusion. Those concrete laws and
literal `derives [] C^(2S)` remain the unchanged step-2 endpoint.

## 16 November 2026 — explicit context plans and internal tower prefixes

Include two shared-table facts per original context declaration: its raw
classifier and pruned readback. Add the subject and its normal-type classifier;
at most four subjects occur in each literal producer record. This gives a
complete finite batch of at most (8F+8) queries per recorded call. Plan existence
does not claim a measured raw-code selection algorithm. Serialize every original
field and the complete emitted history explicitly, retaining eager failures.

The arithmetic tower certificate uses a separate workspace bound M, a digit
width and a coded table. Its bounded matrix checks the initial value 2 and each
successor exponentiation. The terminal digit is the exact claimed value B;
M is not substituted for B. Existential workspace witnesses can be reused when
restricting a prefix. EA order/prefix deductions then recover its new endpoint
from the last row and prove downward closure. Native coding agreement and actual
EA halving/doubled-cut downward closure now pass. Actual bounded soundness remains
separate. For internal row soundness, use the digit witnesses already supplied by
each row: derive their uniqueness first, without a new division-totality premise.
Current evidence is in `_build/consistency-history-work-20261116/checks/`;
fresh acceptance is pending, and step 2 remains open.

The original digit predicate is internally equivalent to a bounded certificate:
all quotient/remainder witnesses and the digit value are bounded by the table.
Use a bounded universal row invariant and actual EA course-of-values induction.
The generic trace theorem consumes explicit universally quantified laws for the
finite program's clauses; constructing those laws for the concrete operational
invariant is mandatory. Native program correctness is not such a law. Stable
sources are frozen for fresh audit while continuation modules are checked in
the separate `consistency-internal-rows-20261116/sources` draft workspace.

For INTERNAL table construction, use bounded finite collection, not the native
trace-completeness theorem's unbounded finite collection. EA now constructs
quotients/remainders, total original digits, and appends one digit while retaining
every earlier row. Bounded induction collects witnesses <=V into a literal table
below 2^((V+1)n). The bounded row relation and its actual witness deductions remain
explicit. Finite truth tables follow by classical case distinction inside the
original EA calculus. These constructions do not supply the normalization or
Bottom-exclusion clause laws; those concrete deductions are still mandatory.

## 16 November 2026 — complete table costs; syntactic Bottom threshold

Measure the existing binary enumeration, failed parsing, guards, ground labels,
table saturation/encoding and one query. Put the raw code-size gate before
parsing; exact re-encoding proves the same universe without repeated serialization.
Cover the actual measured translation's producer history directly, without
identifying it with the decorated cached translation.

Use Bottom-claim syntax alone for the short-input comparison: code size >=19
gives original binary length >=64. The chosen cubic height already fits p/2
there; no finite small-input allowance or source soundness is needed.
[Construction](verification/combinatory-goal5-horn-construction-2026-11-16/CONSTRUCTION.md).
Whole-history query and original field-serialization costs still need composition.
In particular, data volume is not a serialization-time theorem. Actual EA
deductions remain separate and mandatory.

## 16 November 2026 — one source budget and one auxiliary table

Normalize only Keep-right metadata; contract the raw annotated core through
Keep-left wrappers. Unrestricted sharing coverage survives both operations.
A single initial descendant budget therefore bounds all original reducts.
Complete fields recover hidden binder declarations using closure under reducts.
Retained sort literals and context grades give full support 2L+2 for every
actual queried witness; annotated traversal introduces no depth factor.

Use ONE finite table in original binary length for every producer call and
classifier. Charge enumeration, failed parses, guards and ground construction
separately from saturation. This native coverage is not an EA deduction.
[Construction](verification/combinatory-goal5-raw-memory-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — charge initial auxiliary assembly to original syntax

Reconstruct actual memory from complete scopes/fields with fixed Horn overhead.
Readback and codomain assembly each cost 2R+297 height; classifiers cost R+280.
Charge recursive construction only to ORIGINAL raw syntax and declarations,
then compress ranks before the binary-length comparison. Initial actual memory
has height 12L²+1315L+126. Do not apply this syntax recurrence to expanded
producer reducts. [Construction](verification/combinatory-goal5-source-assembly-2026-11-16/CONSTRUCTION.md).

For repeated queries, investigate actual memory coverage with normal metadata
sharing. Unrestricted normal-result coverage bounds fields/scopes, not nodes;
it does not by itself finish intermediate-field preservation. The next draft
removes the normality restriction from literal raw lean renaming. These are
proof obligations, not assumed simulation laws. [Next work](verification/combinatory-goal5-source-assembly-2026-11-16/support/NEXT.md).

## 16 November 2026 — include all scopes in finite auxiliary coding

Term-field maxima alone omit binder scopes. Track actual premise scopes
separately; shared memory coverage preserves their maximum despite duplicate
Keep payloads. Derive every context/term/readback rule code from fields F,
scopes K and grade support R. Trim scripts and derive their bounds from profiles.
The actual-memory estimate adds R+200 to an existing height h; expanded proof
depth is not a tower-height parameter. Original-L F/K bounds remain to prove.
[Construction](verification/combinatory-goal5-auxiliary-scope-2026-11-16/CONSTRUCTION.md).

For the next structural scope proof, use target scope plus ORIGINAL input
constructor count. Lookup should rename the original declaration proof directly,
not repeatedly estimate enlarged weakened outputs. Constructor count is bounded
by already retained input memory. [Next proof](verification/combinatory-goal5-auxiliary-scope-2026-11-16/support/NEXT.md).

## 16 November 2026 — compose normal metadata before bounding raw outputs

Use one descendant-node budget for the original raw-substituted lean memory.
Pointwise image reduction and normal-result comparison cover computed metadata;
raw syntax recursion reuses the budget, including across binders. Actual single
substitution uses the normal result of argument memory, which covers its canonical
normal witness; equality of those memories is unnecessary. All output witnesses
are compared by proved syntactic field uniqueness. [Construction](verification/combinatory-goal5-lean-transport-2026-11-16/CONSTRUCTION.md).
Original-L bounds and genuine EA deductions remain separate obligations.

## 16 November 2026 — compare normal results, retain variable types

Hereditary memory coverage uses the resource Keep(image, substituted variable
TYPE), whose fresh-binder and single-beta instances are constructed. It compares
normal results without requiring intermediate duplicate-payload simulation.
Child and parent application memories may normalize after different pass counts.
A qualitative existence-of-passes lemma uses a node gap to an existing normal
result; that gap never sets a quantitative tower height. Final hereditary and
readback bounds use the original input memory and substitution/input allowance.
All actual output witnesses are compared by syntactic lean uniqueness, including
different output types. [Details](verification/combinatory-goal5-lean-environment-2026-11-16/CONSTRUCTION.md).

Raw-subject output fields and original-L producer bounds remain open. Compose
normal metadata coverage through the original raw-substituted memory before
introducing any bound on an intermediate expanded proof. Actual EA deductions
remain separate from these native theorems.

## 16 November 2026 — omit repeated context payloads from normal memory

Use lean auxiliary memory for normal hereditary substitution. Complete field
coverage still includes the ambient context. Actual weakening now renames that
memory literally. Compare shared payloads at normal results through a common
pass count, not by an unrestricted intermediate-reduction simulation. Quietness
lowers the initial allowance to zero; only the substitution rank sets the new
pass count. The remaining environment invariant must retain substituted variable
type payloads. Full output simulation remains to be proved.
[Construction](verification/combinatory-goal5-lean-memory-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — separate image nodes from proof metadata

For normal non-lambda images, keep image node budget K separate from the complete
field ceiling B. Binder entry reuses B; product normal-domain evidence is the
strictly smaller witness already present in its body context. Syntactic field
uniqueness transfers the bound to actual output witnesses. This does not cover
lambda images. Test lean retained memory for the remaining normal hereditary
case; its coverage/simulation remains to be proved.
[Construction](verification/combinatory-goal5-neutral-fields-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — reconstruct complete memory from a shared table

Use finite Horn row order to reconstruct bounded auxiliary memories, then
transfer bounds to actual witnesses by syntactic memory uniqueness. This removes
an independent expanded-proof-size premise once local field codes are bounded.
Do not treat supplied F as an original-source bound, or native reconstruction
as object-language EA proof data.
[Construction](verification/combinatory-goal5-horn-memory-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — use canonical normal auxiliary metadata

Prove retained memory/field/constructor shape independent of proof choices
instead of assuming proof irrelevance. Renaming and all classifier witnesses
preserve the actual field maximum. All extra retained payloads are beta-normal;
administrative reductions preserve their fields. The memory maximum exactly
matches the existing auxiliary maximum. Use this restriction in substitution
tracking; do not apply an unrestricted duplication/reduction simulation.
[Construction](verification/combinatory-goal5-auxiliary-shape-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — bound local facts and prune readback tables

Charge constructed substitution and shifted context lookup, even for invalid
enumerated candidates. Use successful readback profiles to bound every local
instance, then trim only ignored weak payloads to remove arbitrary script size.
Table serialization and saturation have explicit fixed tower overhead. Keep
candidate enumeration/validation costs separate, and do not confuse this with
an original-L bound for every auxiliary typing field or with EA proof data.
[Scope](verification/combinatory-goal5-horn-resources-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — share auxiliary proofs through finite Horn tables

Keep existing auxiliary typing and readback, but represent their deductions as
shared finite tables. Enumerate scoped local instance codes and check only local
guards; full readback is represented by premises, not run on arbitrary candidates.
Finite saturation removes proof-tree duplication from the size estimate once
all local field codes are bounded. It does not prove those original-source field
bounds or replace actual EA derivations. Preserve all original source/checker rules.
[Construction](verification/combinatory-goal5-finite-closure-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — compact query metadata and retain grade witnesses

Trim only ignored weak traversal payloads, preserving original strong checker
certificates. Charge path-prefix copying as well as serialization. Derive each
reached context allowance from checked focus. Application grade uniqueness uses
checked function/product data, removing an unnecessary original equality witness;
lambda casts use bounded normal-order comparison. Keep actual EA deduction data
as the exit criterion. Shared proof tables may avoid expanded auxiliary proof
duplication, but do not dispense with bounds for all generated term/script fields.
[Scope](verification/combinatory-goal5-query-coding-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — apply independent allowance to the actual checker

Cover all six original checker clauses directly by auxiliary packets, carrying
literal grade and context lookup bounds. Use arbitrary reduction and scope
preservation to keep allowances tied to the source. The actual recoder and binary
transport now use independent endpoint profiles; classifier grade coherence uses
auxiliary uniqueness. Preserve all 25 public statements in the two revised files.
Subject allowance alone does not bound construction of stored normal fields;
retain classifier grades for codomain substitution and complete construction.
Compact existing query metadata with trim_step before serializing paths.
[Details](verification/combinatory-goal5-allowance-paths-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — reuse complete fields with independent safety

Keep the existing typing-memory representation and substituted-memory worker.
Prove their safety using auxiliary normal types, normal zero allowance and
actual raw environments. Replace only the proofs of the supported profile and
normal-replacement profile; preserve all 23 public statements and the old raw
compatibility interface. Arbitrary-step allowance preservation is next, to
keep later profile heights tied to source allowance rather than expanded size.
[Construction](verification/combinatory-goal5-independent-fields-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — derive the profile inside the auxiliary judgments

Use the independent redex allowance and normalized binder contexts for
quantitative descent. Retain the original memory syntax and pass. The new
substitution invariant covers discarded fields and avoids original context
conversion/type-rank uniqueness. This closes an independent native profile,
not its coded EA proof. Reuse the existing complete typing memory next;
do not duplicate its field-retention construction.
[Construction and evidence](verification/combinatory-goal5-normalized-descent-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — cover existing histories with paired scoped subjects

Keep the existing history representation and eager/failure behavior. A
substitution call carries original and substituted subjects in the literal
original contexts, plus the argument and selected declaration in the shrink.
This invariant closes under the actual worker clauses and supplies the
conditional callback's application. Source checker equations cover original
premise calls, including Conversion's single executed child. Connect these
locations to the costed query worker; distinguish query execution from path
assembly and the cached producer's output equation from history identity.

Next use the auxiliary normal-type system for independent rank comparisons;
its structural uniqueness and raw substitution do not use original type
stability. A qualitative interface is not the full auxiliary construction
bound or an EA proof. [Details](verification/combinatory-goal5-worker-coverage-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — construct query paths and count complete execution

Use scoped zippers to lift literal local steps into original whole-root
reductions. Descent increases retained depth; expansion preserves it. This
bounds a successful chain's actions directly by the source profile and removes
an independent action-count premise. Include actual beta substitution in the
expansion charge, cost the StepCode-to-parallel conversion and compute the
final address with a linear accumulator. Mapped zippers are proof metadata;
the same raw traversal executes after replacement and outer embedding.

For actual substitution calls, use a paired invariant on original and
substituted subjects in their actual contexts; carry the argument and selected
declaration as well. Keep raw success-conditioned reachability separate from
independent bounded grade coherence and EA deduction data.
[Details](verification/combinatory-goal5-query-reachability-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — retain actual scopes and complete classifier data

Preserve both cache layers through raw transport and filling. Bound scoped
premise extraction using context-plus-proof mass, including full equality
interiors, rather than repeatedly adding the binder context to a loose bound.
Prove the filler's rank invariant from successful raw execution without native
profiles. Query answer serialization explicitly includes its scope, grade and
original certificate. Keep supplied-focus bounds separate from actual producer
reachability; preserve the before/after-substitution distinction in the next
source-root invariant. [Details](verification/combinatory-goal5-query-context-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — bound raw execution independently of typing

Instrument hidden endpoint/type substitutions and all recursive visits and
packet operations. Bound outputs and work on arbitrary raw inputs, including
failures. The recurrence iterates a fixed polynomial; its exponent grows with
instruction weight. Compose actual trace outputs, then the existing equality
filler. Keep supplied trace execution distinct from trace construction and
producer-proof query coverage. Native profiles remain external until an
independent internal coherence argument is supplied.
[Details](verification/combinatory-goal5-skeleton-work-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — transport auxiliary structure before filling equalities

Keep every original typing field; replace equality interiors by placeholders
only in auxiliary computation. Exact output equations strengthen existing view
and transport lemmas without changing their 14 prior public statements. Strip
invariance permits composing actual path outputs. Fill equalities afterward by
the costed original witness constructor. Raw skeletons are not asserted checked.
Native rank/profile arguments remain separate from independent internal
coherence. The producer uses transport in its correctness proof, not its own
execution; quantitative coverage must follow those actual local grade uses.
[Details](verification/combinatory-goal5-typing-skeleton-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — compute equality witnesses without old spans

Use costed original normal-order steps, traces and syntactic comparison to
replace conversion witnesses directly. Preserve typing structure and literal
producer output. Next compute transport's auxiliary typing skeleton without
materializing old equality interiors, then fill it by the proved recoder.
This is auxiliary metadata, not a new source/checker rule. Native endpoint
profiles depend on rank coherence: keep their native existence/cost results
separate from the independent coherence proof needed inside EA.
[Details](verification/combinatory-goal5-equality-execution-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — separate structure, literal ranks and equality witnesses

Charge all typing fields in structure_mass while bounding equality interiors
from endpoint profiles. Keep current-term size K independent of expanded
proof mass in the power recurrence. transport_rank counts the computed
product sort and stays at a fixed allowance. This closes original-source
reduct witness existence without iterating a tower at expanded span height.
The two cache layers and equality replacement preserve the original producer
output. Next cost direct bounded endpoint reductions rather than general
shortest-classifier search. This does not yet internalize native profiles,
cover all producer queries, or close step 2.
[Details](verification/combinatory-goal5-structure-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — completed declarations and separate transport resources

Retain complete binder annotations at variable occurrences: original memory
substitution then supplies general beta's actual conversion classifier.
Completion has a single-exponential bound. Restrict the sharing relation to
duplication of existing Keep payloads: duplicating arbitrary active terms
fails compatibility with application. The proved pass comparison does not
yet simulate mixed sharing/reduction histories. Before extending it, test
typing-structure mass separately from equality-witness interiors; the latter
cause the old transport recurrence's growing tower height. Original checker,
producer, typing fields and final quantitative/EA obligations stay unchanged.
[Details](verification/combinatory-goal5-memory-context-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — distinguish literal grades from conversion-span support

Use the original classifier's R+1 literal-grade bound, independent of depth,
to initialize native typing memory in binary source length. Do not confuse
it with the existing depth-dependent conversion-span budget. Actual certificate
substitution uses core image memories; source type payloads restore the output
types, including under binders. Literal beta is tracked, but general beta also
retains the annotation-conversion classifier. Test retaining binder annotation
memories at variable occurrences to supply that payload through ordinary
memory substitution. Full output simulation and actual EA deductions remain
the step-2 obligations. [Details](verification/combinatory-goal5-typing-carrier-2026-11-16/CONSTRUCTION.md).

## 16 November 2026 — retained memory is a candidate global field invariant

Use the existing external memory calculus to retain auxiliary typing/context
fields, preserving original annotated erasure. Grade support bounds its
normalization and all substituted descendants. Prune weak readbacks in actual
auxiliary proof data before coding; ignored payloads need no assumed bound.
Output-field simulation and source-length initialization remain obligations,
not consequences of memory safety. Consider a source-sized decoration of the
original sixteen-rule proof to avoid presupposing a bound on expanded auxiliary
data. [Scope](verification/combinatory-goal5-typing-memory-2026-11-16/CONSTRUCTION.md).

## 15 November 2026 — preserve rank across auxiliary field substitution

Convert normalized environment types to original TypedSub by induction on the
original context; do not assume raw substituted target typing. Keep the rank
allowance separate from field size. Actual hereditary/raw readbacks have
fixed grade-dependent tower overhead; ignored weak-script fields are pruned.
The remaining global invariant must track all internal fields and compositions.
Retaining typing fields in the existing memory calculus is the next experiment,
not yet a proved simulation. [Details](verification/combinatory-goal5-field-provenance-2026-11-15/CONSTRUCTION.md).

## 2026-11-15 — account for every comparison-list checking operation

Compose exact normal-step/equality instrumentation with existing standard
program execution and original code parsing. Use counted original reductions
to bound all intermediate endpoint encodings; do not assume a target size.
The complete program/list checker on scoped endpoints fits a fixed tower
overhead and original-length bound. Raw endpoint decoding remains the existing
term-parser interface to compose at the final raw-code boundary. Next resolve
internal auxiliary fields/construction, not already closed comparison costs.
[Construction](verification/combinatory-goal5-trace-work-2026-11-15/CONSTRUCTION.md).

## 2026-11-15 — bound grades from raw syntax, not expanded proof size

Neutral normal spines and raw syntax bound every auxiliary classifier grade.
Normalized-context grades are charged to the raw source context, giving 2L
support after compression. Compare to the original PTS/memory argument at
that grade to derive readback fuel, then reuse the already constructed source
spans and full pullback lists. Native source-root bounds do not bound all
internal fields or yield EA deductions. Ignored weak-script payloads require
bounded replacements before using a finite proof universe; do not claim a
bound for arbitrary junk-bearing auxiliary scripts.
[Construction](verification/combinatory-goal5-normal-grade-2026-11-15/CONSTRUCTION.md).

## 2026-11-15 — encode complete standardization witnesses

Standard witnesses now store finite counters and constructor programs rather
than copied Rocq proofs. Complete pullback lists retain every intermediate
program and have an actual checker. Original binary source length controls
the initial program bound; elementary expression envelopes add fixed tower
levels for list codes and standard-program work. Full trace checking still
needs its normal-step, comparison and decoding costs. Do not use an expanded
auxiliary proof's mass as the height of a later tower. Next test grade/field
support through auxiliary construction; the finite bounded-proof-DAG idea is
a proposal, not a proved source-coverage or resource theorem.
[Construction](verification/combinatory-goal5-standard-witness-2026-11-15/CONSTRUCTION.md).

## 2026-11-15 — source coverage preserves raw types and original strong checks

Normalized source packets now cover all sixteen original rules, including
conversion and dependent congruence. Strong substitution constructs both the
raw substituted type classifier and its strong readback. Context/readback
uniqueness aligns premises; original source spans control equality comparison.
No source/PTS/checker/producer or A/C/J change. Next cost the intermediate
standardization and full auxiliary construction before EA internalization.
[Construction](verification/combinatory-goal5-normal-source-2026-11-15/CONSTRUCTION.md).
## 2026-11-15 — original strong admission follows the auxiliary preservation proof

The unchanged strong N/A/W workers now succeed from auxiliary typing, including
discarded fields. The old selected classifier and transported normal product
classifier justify the same original rank schedule. All original checks remain.
[Construction](verification/combinatory-goal5-normal-strong-2026-11-15/CONSTRUCTION.md).
Next construct source packets with raw-type classifiers and actual strong type
readbacks. Restrict coherence joins to source-written equality spans and the
explicitly bounded induced congruences. Prove whole-construction resources
before EA deductions; neither auxiliary admission nor existing output bounds
closes that gate.

## 2026-11-15 — separate auxiliary preservation from original strong admission

The normal-form hereditary construction passes. Remove strong-check fields
only from the newly introduced auxiliary rules and add actual typing of the
normal argument. Weak readbacks then transport independently of strong
admission; every classifier and normal-value typing field must still be built
from the original source. Raw substitution and full original-step preservation
now pass, closing that auxiliary dependency cycle. Original strong checks and
workers remain unchanged. [Proof and next construction](verification/combinatory-goal5-normal-hereditary-2026-11-15/CONSTRUCTION.md).
Original-source bounds and EA deductions remain separate unproved exits.

## 2026-11-15 — replace the auxiliary application's circular computation field

Existence in the dependent substitution square is now proved. Store its weak
readback in the auxiliary application rule; retain original strong argument
acceptance and all classifiers. Revise only this task's auxiliary files and
preserve their original source versions. No original source/checker/PTS or
A/C/J change. [Construction](verification/combinatory-goal5-type-readback-2026-11-15/CONSTRUCTION.md).
Next use rank descent for normal-form hereditary substitution. Raw preservation,
strong admission and source coverage must still be constructed, not assumed.

## 2026-11-15 — use bounded forward readback at the substitution-success gate

The annotated standardization experiment passes. Forward beta transport
preserves the old normal-order expansion budget and supplies a weak script
with elementary serialized size. [Construction](verification/combinatory-goal5-standard-readback-2026-11-15/CONSTRUCTION.md).
Next prove a successful weak readback at the reordered dependent substitution,
using the existing replacement worker and the common raw expression. This
would justify revising the newly introduced auxiliary application's computation
field without a circular appeal to a higher grade. Keep the original source,
PTS, checker, strong worker and A/C/J unchanged. The new bound does not itself
complete typed preservation, source coverage or EA internalization.

## 2026-11-15 — isolate substitution success from conditional algebra

Auxiliary renaming, weakening and classifier extraction now pass. A precise
remaining gate is success of the recomputed application result type under
substitution. Its domain grade need not be below the replacement grade;
conditional naturality is insufficient. Test bounded forward readback
preservation before changing the auxiliary typing representation. Do not
replace original strong acceptance by weak script success or assume source
coverage. [Construction](verification/combinatory-goal5-normal-type-preservation-2026-11-15/CONSTRUCTION.md).

## 2026-11-15 — separate algebraic readbacks from strong admission

Successful normal-form substitution now has composition, application and
binder/argument compatibility laws. Explicit weaker readback scripts prove
those equalities without confluence. They omit discarded-field checks and
must never be passed off as accepted original normalization certificates.
[Construction](verification/combinatory-goal5-normal-type-algebra-2026-11-15/CONSTRUCTION.md).

Test finite auxiliary typing with raw annotated subjects and normal types.
Literal uniqueness and local product/lambda/application grade views pass.
The representation retains domain/codomain and result-type classifier data;
its source compiler must construct all of it. Next prove renaming and the
mutual preservation/admission construction, then all-sixteen-rule coverage
and original-source bounds. No original PTS rule, checker or A/C/J changes,
and no assumed normalization of types, are authorized by this experiment.

## 2026-11-15 — use canonical readback to test simultaneous source normalization

Both readback tests passed: same-input uniqueness and cross-input coherence
of successful application/substitution workers. Factorization through explicit
normal-form operations avoids general joins for those comparisons. It does
not establish success from the source rules or from normalized inputs alone.
[Construction](verification/combinatory-goal5-canonical-readback-2026-11-15/CONSTRUCTION.md).

Next test simultaneous normal evidence for terms, types and typed equalities.
An auxiliary invariant must retain all original source obligations and derive
its own coverage; normalization of types may not be assumed. Keep the original
six-rule target typing judgment and all sixteen source rules unchanged. The
source-dependent supplied-tower estimate and actual EA deductions remain the
step-2 exit. Do not repeat generic parallel-transport recurrence work without
a new source-bound argument.

## 2026-11-15 — bound parallel transport; test canonical certificate readback next

The local grade counterparts now return bounded original packets. Their
comparison still builds common-reduct packets using an explicit recurrence;
iteration does not yet fit the original-source tower. Keep that distinction
and all original checker/PTS/A/C/J definitions. [Construction](verification/combinatory-goal5-parallel-transport-2026-11-15/CONSTRUCTION.md).

Test full canonical readback from already accepted positive normalization
certificates. Their head step is deterministic, so agreement for the same
subject can be attempted without arbitrary conversion transport. Next test
whether successful application/substitution workers respect readback. Only
after those tests should a simultaneous compiler for normalized terms, types
and typed equalities be adopted. It must prove success for every accepted
full source; it cannot use an assumed normalization theorem for types. This
experiment leaves step 2's original-source resource and actual EA exits intact.

The reviewed graph-model papers do not supply annotated dependent grade
coherence or the required arithmetic bounds; no semantic conversion was added.

## 2026-11-15 — use source formation premises and one finite payload layer

The full source's written formation/equality premises give bounded local
grade comparisons before expansion. These facts do not establish arbitrary
reachable-state coherence. A finite extra cache makes every stored classifier
main-cached; it avoids an infinite requirement on classifiers of classifiers.
Initialization, substitution, binder changes and finite weak paths preserve
this invariant using only original rules. Reuse the existing path runner and
mass recurrence. [Construction and limits](verification/combinatory-goal5-source-coherence-2026-11-15/CONSTRUCTION.md).

Keep the supplied-tower comparison open: the finite-path recurrence alone
does not fit it. Bounded parallel transport for grade comparisons is next;
then source-wide witness/code/work bounds and actual EA deductions are still
required. Correct the earlier literature wording: a non-elementary upper
bound is not an established lower bound for every joining construction.

## 2026-11-15 — cache main premises with original reflexive conversions

The recursive cache uses only existing Conversion rules. It preserves the
original checker, fields and producer output; it does not preserve the
recorded execution history or recursively annotate classifier payloads.
Renaming/substitution and actual weak-step transport preserve this invariant.
[Construction and limits](verification/combinatory-goal5-hereditary-cache-2026-11-15/CONSTRUCTION.md).
The initialization and local-step bounds are freshly checked. They do not
justify feeding a repeatedly enlarged support radius into a tower-height
estimate. Use the full source's formation/equality premises for grade
comparisons where possible; source-local facts still require a whole-run
closure argument. Keep the actual EA deduction as step 2's endpoint.

## 2026-11-15 — separate source depth, retained spans and erased mass

The local classifier estimate is now checked: support `Q+R*h`, depth
`E+h^2`, and mass `(2*M+4)^(3^h)` under the stated input/environment bounds.
Full-source initialization is quadratic in span support and linear in depth,
including rank compression and the original binary input comparison.
These bounds are distinct from expanded compiler mass.

For beta transport, retain the given target classifier and construct bounded
equality witnesses from the projected spans. The result's literal next
classification returns that classifier, so this particular next call does
not reconstruct an expanded body. All returned packets still pass the
original six-rule checker. [Checked construction](verification/combinatory-goal5-transport-depth-2026-11-15/CONSTRUCTION.md).
Do not extrapolate this root-cache result to recursive producer calls or
claim numerical coding/work bounds from a structural mass theorem. Those
composition obligations and the EA deductions remain open.

## 2026-11-15 — cost the needed transport on full-source reachable states

Keep the EA → H → specified J route and its literal A/C target. The failed
fixed-support invariant is not a blocker to the original-source-dependent
Stage-2 specification. A source-depth classifier bound is the next local
candidate, to be composed with initialization and repeated typed transport
as one work contract. No additional stage is declared complete.

Use the compiler's existing classifier/equality packets and retained short
spans where they avoid rebuilding evidence from expanded trees. A quantitative
invariant on all full-source compiler outputs and their reachable states is
enough; derive coverage and closure rather than strengthen source acceptance.
Bound the required witnesses and operations in original binary length, not
the current expanded input. A polynomial tower height is sufficient, not an
extra restriction; enlarge the earlier resource constants when justified.
The three rank lemmas and required reduction steps are the interface. General
shortest-classifier search and a separate bit-runtime theorem are not new
prerequisites. Caching alone does not supply coherence or the resource proof.

Audit the specified interpretation interface early, while leaving its actual
implementation in Stage 3. Existing functional R deduction preservation is
not automatically the fixed H/R/WF composite. Keep this gap separate from
bounded EA soundness and from the direct route's native K-to-J comparison.
[Detailed argument and completion criteria](verification/combinatory-goal5-roadmap-2026-11-15/REASSESSMENT.md).

## 2026-11-14 — retain spans, but reject support-only classifier closure

Use the additive support predicate on original raw certificates and the
R+S uniqueness theorem: they preserve useful parallel evidence through
substitution and projection without expanding and re-counting equality trees.
They do not by themselves close typed transport.

The actual classifier reconstruction has an unbounded family of rank-zero,
support-one inputs whose outputs require growing support. No larger fixed
radius repairs this candidate invariant. The proved raw erasure returns the
literal old classifier and grade, so this is not a failure of a surrogate
implementation. Pointwise environment agreement keeps its proof closed.

Track source depth/provenance as well, or change the classifier construction
and prove a source-sensitive bound. Do not describe the counterexample as a
lower bound on all classifier algorithms: the same development constructs a
constant alternative classifier for every example. Do not claim it disproves
the supplied-tower estimate or the EA route. Stage 2 still exits only with
actual EA bounded-soundness and exact cut deductions; generic coding cannot
repair this failed mathematical invariant.
[Construction and scope](verification/combinatory-goal5-span-budget-2026-11-14/CONSTRUCTION.md).

## 2026-11-14 — retain parallel heights when reifying typed transport

The three rank-transport lemmas now have checked original-certificate
counterparts. Their proof builds classifier certificates, reductions and type
comparisons instead of invoking native typing metatheorems. This is a
qualitative reification milestone, not bounded EA soundness, and does not
change stage 2's exit criterion.

Keep the short common-reduct span distinct from its sequential EqualityCode
erasure. Congruence and simultaneous substitution use maximum span height;
product projection preserves it. Erasure has a proved structural size bound,
but counting its Reduce leaves again loses that useful height. The next
invariant must carry short evidence through the whole transformation and
relate it to the original input. Do not substitute expanded certificate mass
as the supplied tower's height, or treat the native existential constructions
as object-language EA deductions. The exact A, C, cut target and J are unchanged.
[Construction and outstanding bound](verification/combinatory-goal5-certificate-transport-2026-11-14/CONSTRUCTION.md).

## 2026-11-13 — count conversion paths before arithmetizing typed transport

Use the original annotated parallel-reduction diamond to bound conversion
witnesses. Each Reduce leaf contributes one parallel round. Rectangular
composition adds the side lengths, and each parallel step has an exponential
node bound. This handles arbitrary raw conversion intermediates without a
normalization premise. The resulting finite instruction traces have an
explicit structural mass bound.

Keep the height tied to the original explicit equality derivation: its binary
length bounds the conversion round count. Renaming and raw substitution keep
that count; replacing equal arguments introduces the subject-node factor.
These proved operation bounds do not yet bound every later typed-transport
derivation in terms of the original input.

For typing inversion, strip conversion wrappers once and retain their composed
link. Use an optional link so a direct constructor needs no copied reflexivity
term. The extracted constructor and link have joint mass at most the input;
all four relevant syntactic inversions share this implementation.

Keep the boundary explicit: native bounded conversion and exact inversion
are accepted, while typed stability, numerical trace coding, operation costs
and actual EA deductions remain open. Stage 2's exit criterion is unchanged.
[Construction](verification/combinatory-goal5-bounded-conversion-2026-11-13/CONSTRUCTION.md).

## 2026-11-13 — literal arithmetic program and independent EA trace deduction

Fix a finite arithmetic program for the existing full-source binary checker.
The auxiliary pairing `32+(x+y)^2+x` separates tree pairs from the 29 atomic
tags; explicit binary clauses connect it to the original input p. Each proof
table row cites only earlier rows. Clause-local variables are existentially
bound, and arithmetic-expression flattening witnesses every intermediate
below the single bound w. Thus A has free variables w and p only, with no
normalization certificate or correctness oracle.

Verify every clause's native meaning and construct computations for arbitrary
accepted source trees before claiming exactness. The independent EA calculus
then contains actual logical/equality deduction data eliminating the witnessed
arithmetic graphs. Its target is the fully specified functional arithmetic
trace formula, not a native Rocq Boolean term or an uninterpreted checker atom.
Standard equivalence with the original checker is proved separately.
The universally closed trace implication and the syntactic closedness/bounded
matrix of C complete the second stage-1 obligation.

Keep stage 2 distinct: bounded EA type transport and soundness still require
bounded invariants and constructed witnesses. Neither the native compiler
bounds nor the trace-correctness deduction proves that theorem. The specified
J and finite-ordinal target remain unchanged. [Accepted construction](verification/combinatory-goal5-stage1-2026-11-13/CONSTRUCTION.md).

## 2026-11-13 — compose execution through exact source-data erasure

Use the original constructor/word-operation model throughout. The executable
source relabeler retains every literal rule field and every premise; only type
indices and equality transports are erased. Prove exact agreement with the
existing dependent compression, and charge the explicit conversion to that
representation. The compiler then receives the same compressed constructor
data. Reconstruction, original support collection, distinct-label counting,
relabeling, binary decoding and compilation all contribute to the total.

The simple numerical codec conversion is linear in the numeric input, hence
exponential in binary length. Its checked bound is still absorbed by the chosen
polynomial-height tower; no optimization or machine-level claim is needed for
this native word-cost milestone. Adding translation work to producer recorded
resources/history raises the common height offset from 149 to 151.
The next obligation remains a literal arithmetic trace and an independent EA
deduction; none of these native cost theorems supplies that deduction.

## 2026-11-13 — reconstruct literal source rules without proof search

Replace `ExplicitProofReconstruction.build_rule`'s `eauto` with the sixteen
explicit constructors, preserving its type and the original independent
source/checker. Inspection of the old transparent term exposed a redundant
lambda conversion with copied classifier premises, three symmetry wrappers
around reflexivity, and two around several other equality rules. Those terms
were logically valid but prevented exact re-quotation and introduced needless
compiler work. Direct assembly now satisfies the checked arbitrary-input
`ExplicitSourceRoundtrip.reconstruction_quote`. This is an implementation
simplification, not a new source rule or a change to acceptance.

Compress product-domain rank support before compilation; it is bounded by
the original quoted tree and does not grow with copied certificates. Bound
the compiler's structural mass jointly with classifier/context packets and
equality evidence. The source footprint includes computed conclusions as well
as all written fields, and compression preserves it exactly. These are data
bounds; execution and the literal arithmetic trace remain separate obligations.
Instrument the compiler in Runtime's existing constructor/word-operation
model. Expose implicit binder shifts, substitutions and classifier scans in
raw data workers; prove exact output agreement with the existing packet
compiler. Congruence workers cache their two computed endpoints, with proved
agreement. Context closures are compared pointwise. This establishes neither
bit-machine simulation nor an EA deduction.
Incremental evidence: `_build/consistency-obligations-20261113/checks`.

## 2026-11-13 — separate proof size; prioritize arithmetic deduction

The [reassessment](verification/combinatory-goal5-reassessment-2026-11-13/REASSESSMENT.md)
keeps the literal `J(NAT(C))` endpoint and the full explicit-equality source.
Use EA bounded soundness, first-order H transfer and the specified interpretation
as the primary route. The native K-to-J comparison is required only by the
direct route; it is not an entry condition for the arithmetic proof. A checked
transferred deduction and an implementation of J remain final obligations.
Retain the native design and all its proofs; no native impossibility is claimed.

Separate expanded certificate input size from subject size. The new theorem
bounds actual producer resources/history by `tower(k+4*m+18,2)` when source
input is at most `tower(k,m)` and subject encoding size at most m. Thus stage 1
may use a polynomial-height tower compiler bound with a separately small
source-rank support, instead of requiring a polynomial compiled tree. A constant
k gives the stronger elementary special case; k polynomial in original length
also leaves the resulting height polynomial. These
bounds must be proved for the actual compiler; they are not supplied by the
raw binary codec or by the new conditional quantitative interface.

Stage 1 still needs the exact arithmetic trace and compiler/rank/work bounds.
Next implement that joint compiler bound, then the trace formula/correctness.
The first hard EA test is bounded selected-variable and lambda/application
transport, with explicit witnesses and induction bounds for the typing,
conversion and classifier facts used by grade descent. Native Rocq arithmetic,
unrestricted metatheorems and syntax-resource bounds do not establish those
object-language deductions or bit runtime. Do not expand another generic
iterator while this issue is unresolved.

The live plan has four stages: arithmetic source/bounds; EA bounded soundness;
checked H/J transfer; Hilbert/MM0 export/audit. Old native checkpoints remain
open. The note now uses this order, retains all proof links and the complete
MM0 appendix, and identifies the native construction as an alternative.

## 2026-11-13 — compile the full source; keep the interpretation boundary explicit

Use an independent Type-valued full PTSe source matching Figure 3.1 of the
explicit-convertibility paper. Contextual typed steps alone do not cover its
dependent congruences. Typing conversion must not acquire an extra formation
premise: derive the new classifier from the equality derivation.

Compile structurally to the original six-rule certificates. Carry classifier
certificates and context lookup certificates; construct binder conversion and
substitution at the raw certificate level. This avoids unbounded typing search
and exposes the data whose size must be bounded. Reconstruct derivation data
directly from Boolean acceptance instead of eliminating a Prop existential.
The old original-typing projection remains independently useful.

Fix a prefix-free binary encoding with the existing binary label codec.
Distinguish raw full-source size from elaborated certificate size. Do not use
the proved raw-tree bit-length bound to discharge `N <= L` for the compiler.
Do not pad the proof code or strengthen the checker to obtain a convenient
resource comparison.

Keep `J(NAT(C))` as the requested endpoint. Reading Visser's actual Theorem 5.1
reveals selected-model and Henkin branches in the cited H-to-R interpretation.
It cannot be replaced by identity on the native numeric carrier: a finite
model's ordinal indices need not equal ordinal values. Specify the actual
formula translation and domain/predicate transport before claiming a literal
native comparison. This is a remaining construction, not an impossibility
theorem. [Analysis](verification/combinatory-goal5-explicit-source-2026-11-13/INTERPRETATION.md).

## 2026-11-13 — test admission and the exact target before more machinery

Use the [reassessed plan](../../theories/self_consistency/README.md#current-plan)
as the current continuation order. Bring the full typed-equality predicate,
binary-code size bound and the direction K(C) -> J(NAT(C)) to the start.
Consistency transfer needs counterexample-preserving source/domain maps;
full bidirectional equivalence is not a blanket prerequisite. Do not replace
the fixed finite-ordinal target by a convenient Church-numeral sentence.

The quantitative source theorem's N <= L premise needs a codec proof or a
revised bound. Prefer a polynomial source-size bound in original bit length;
an unspecified elementary translation can be too costly for the available
tower height. Account for context packets, proof sharing and the concrete
machine's work, not just returned syntax.

Keep the direct route contingent on an actual source-sensitive application
and binder experiment with native initialization and typed grade descent.
Do not add generic folds while those clauses are absent. If a demonstrated
rank or source-transport obstacle blocks the design, use the existing
quantitative normalizer to construct an explicit bounded-arithmetic proof.
The alternative uses first-order H transfer and a checked translated deduction,
not a new higher-order comprehension development or a citation as an axiom.
Both routes retain the exact source and interpretation obligations. No proof
status changes merely because this alternative is planned.

Update the current Markdown roadmaps only. Keep the accepted note/PDF and
historical evidence unchanged; no proof compilation is warranted by this
documentation-only reassessment.

## 2026-11-12 — preserve jointly; retain the admission prerequisite

Use one native history with four substitution families and application.
Opening the checking algebra keeps endpoint motives in U4; a shared Boolean
algebra gives U4 guards and conditional preservation. Open the Gen algebra
to derive certificate generation. No output checking/truth is a history field.

Do not infer admission from the two normalization checks: the checked delta
counterexample refutes that implication for every stage and output certificate.
The original source checker excludes it. Move the context/classifier laws used
by the existing typed admission proof into checkpoint 1. Keep D independent;
do not insert successful execution, normalization or an unexplained application
callback as an admission premise. The remaining source-sensitive low observation
is not supplied by this conditional safety construction.
[Analysis](verification/combinatory-goal5-joint-native-safety-2026-11-12/ADMISSION-ANALYSIS.md).

For constructor verification, keep lifting and all three checking families
symbolic, then instantiate their actual proved terms by original substitution.
This changes verification structure, not the closed history signature or PTS.

## 2026-11-12 — fix the observation before iterating

Keep the existing tower graph and independent D. The extra rank in a
package carrying Gen:U6 comes from collecting an intermediate state. Fix
R:U6 outside the loop and use `forall x:C. Gen(x)->P(x)->R : U7` for P:C->U4.
Its endomorphisms fit the graph's existing U8 motive. The checked transformer
passes literal next code, generation and validity to the continuation; the
closed loop has uniform beta/count agreement. The binary-checker pair rule
supplies actual one-step laws. This removes the packaging obstacle, not the
remaining full-checker preservation and admission obligations.

Consolidate the live route into operational soundness/admission, literal K(C)
and required closure/separation, then exact target comparison/Hilbert-MM0.
Keep chronological experiments in the route archive; the note retains the
classifier boundary, established results and these open obligations. Do not
rebuild prefixes or raise the tower motive merely to package generation.
[Construction](verification/combinatory-goal5-continuation-resource-2026-11-12/CONSTRUCTION.md).

## 2026-11-12 — reuse resources instead of rebuilding tower prefixes

Define D negatively from independent number/order/cap guards and an ambient
tower. Under q<=p, compose order evidence and retain the same height and
endpoint. Native restriction, its literal beta law and the actual iteration
consumer preserve one interface under repeated use. This bypasses the prior
same-graph prefix-motive boundary without disputing it or assuming source
soundness in D. Standard domain realization and numerical comparison remain
external statements.

Use the graph's U8 motive for endomorphisms of a U7 state. The CPS state packs
raw code with a U4 invariant; native map requires an explicit one-step
preservation proof. It omits the existing U6 generation guard. Check generation
and actual machine operations before claiming this state suffices. A stronger
independent resource motive is an option if required, not a supplied proof of
those operational obligations. Identify the closure laws used by the
predicate-only checker before making all arithmetic closure a preliminary gate.
The broad native-domain/soundness stage and exact consistency target remain open.
[Construction and remaining obligations](verification/combinatory-goal5-tower-resource-reuse-2026-11-12/CONSTRUCTION.md).

## 2026-11-09 — distinguish native tower realization from domain closure

Retain the independently defined joint power/tower graph and its native
endpoint/input consumers. Standard binary witness construction now realizes
every external tower trace, but native universal totality does not follow.

Reject the direct same-graph prefix motive: both positive and negative
existence packages have exact rank U12, while the graph motive is U8.
Retained-child callbacks and opened U8 pairs also exceed that motive.
Raising the same indices together preserves these particular rank gaps.
Keep the checked U6 observer lowering as a possible stratified component,
without treating it as same-interface domain closure. This is a precise
boundary for the tested folds, not an impossibility theorem for internal
consistency. Before extending conditional all-stage native safety, resolve
restriction/resource admission at a single declared independent domain
interface; no source-soundness/normalization conclusion may be added to D.
[Construction and boundary](verification/combinatory-goal5-native-tower-2026-11-09/BLOCKER.md).

## 2026-11-09 — retain concrete tower prefixes

Use an explicit finite tower trace as the independent external domain
specification, at height floor(p/2). Restriction extracts an actual prefix and
endpoint bound. Ambient standard tower existence must not be used as a native
totality proof; the PTS trace constructors, predicate and closure remain separate
obligations. A fixed bounded interval cannot supply successor closure.

## 2026-11-08 — retain erased work in an external memory calculus

The accepted quantitative construction separates the input-only canonical certificate
bound from the measured worker implementation. Successful all-stage worker and
whole-source resources have checked fixed-height bounds in the actual returned
certificate cap. That cap is derived from original typing, never
an added source-admission field.

This derivation uses an external scoped `memory` syntax whose
`Keep(main,garbage)` payloads remain under binders and participate in every
substitution. A memory beta step retains its annotation and argument and adds
a fixed zero-sort marker. Erasure gives the unchanged annotated original term;
no original syntax, typing rule or reduction relation is extended. The raw
pass erases to the existing greedy pass, but quantitative transfer additionally
uses non-erasing memory, not merely agreement of normal forms.

The checked development proves exact substitution/renaming erasure, exponential pass
size, strict node growth per beta, and confluence of this external calculus.
Every original beta step lifts with exactly one counted memory beta. A memory
normal form therefore bounds both every original reduction length and every
reduct's node count. The separately checked CertificateHeight induction then
bounds every accepted positive certificate from that profile. Original typing
and all-occurrence rank safety now derive that memory normal form: each pass
lowers positive degree, and one final zero-degree pass removes administrative
redexes. This is independent of the existing final normalization theorem.

The resulting accepted theorem bounds both actual compressed source resources
and serialized history by `tower (256*(N+1)^3+18) 2`, where N is the original
serialized certificate size. The supplied-tower comparison exposes the exact
numeric interface (`N≤L`, `2^(L−1)≤z`) and its finite exceptions; identifying
the arithmetic proof codec remains a later obligation. Concrete native witness
bounds and a syntax assembler are quantitative results, not native admission.
The raw greedy counterexample remains a boundary for the simpler shortcut,
not a typed impossibility result. Fresh acceptance and full recursive kernel
checking passed on 9 November, with exact pristine assumption comparison.
See the joint-resources gate and STATE entry.

## 8 November 2026 — separate peak syntax from accumulated recorded resources

Use the existing polynomial primitive envelope `P(s)=16*(s+1)^5`, iterated
by independent certificate depth, to bound actual frame fields and local
syntax-operation charges. A strict child consumes one input enlargement;
accumulated history never becomes the next child's data cap. Retain actual
target failures, eager siblings, binder cutoffs and the rejecting callback's
recorded frame.

For stage-zero substitution and stage-one application, combine this invariant
with the accepted linear calls and quadratic output bound only at the end.
The resulting recorded-resource and serialized-history bounds are both
`2^(2^(7*s+9))` under the original input cap. This is a fixed-height base bound,
not a supplied-tower comparison for the whole source producer. Native auxiliary
witnesses, unrecorded transformed subjects, serialization time and bit runtime
are outside this resource contract.

Next extend jointly to stage-one substitution/stage-two application. Preserve
the actual classifier and callable-body information for higher grades, using
successful formation-grade agreement only after proving success. Bound the
original stored stage labels separately. Keep the independent D/K(C), native
admission and exact consistency-sentence obligations.
[Construction](verification/combinatory-goal5-positive-peak-resources-2026-11-08/CONSTRUCTION.md),
[remaining steps](verification/combinatory-goal5-positive-peak-resources-2026-11-08/NEXT.md).

## 8 November 2026 — use separate call bounds and exact stage-work agreement

Keep returned data and accumulated calls separate. Stage-zero substitution and
stage-one application have raw linear call bounds; stage-one substitution and
stage-two application have single-exponential returned-data and call bounds.
The callback's input cap uses its actual returned head certificate, with eager
failed branches still counted. These are not peak-syntax or runtime bounds.

Successful larger-stage execution preserves the full recorded tree after
removing only the numerical stage fields, as well as primitive charges and
call counts. Derive lower-stage success from original typing and independent
input checking before using this agreement. Keep the source producer and its
computable conservative allowance unchanged; analyse it at the actual formation
grade. Bound the original stored stage labels separately.

The next joint estimate should use the completed call bounds with an independent
syntax-depth/charge argument, then retain classifier-sensitive callable-body
information at higher grades. Scanning expansion history need not lower the
classifier grade. Neither these upper bounds nor finite raw examples establish
an unaffordable execution lower bound. Keep D/K(C) independent of success and
retain the exact predicate/domain and Hilbert/MM0 obligations.
[Construction](verification/combinatory-goal5-positive-refined-resources-2026-11-08/CONSTRUCTION.md), [review](verification/combinatory-goal5-positive-refined-resources-2026-11-08/REVIEW.md).

## 8 November 2026 — separate returned data from accumulated work

The whole-source coarse resource bound now composes the literal producer and
worker traces, including failure. Keep that accounting result, but do not use
its numerical majorant as an affordable tower bound: the checked stage-two
lower estimate transfers to the source envelope and already has doubly
exponential tower height. This diagnoses the bound, not actual execution or
feasibility of goal 5.

Separate returned-certificate and peak-syntax sizes from accumulated histories
before rebuilding the analysis around typing. Stage-zero substitution already
has a certificate product bound; stage-one application now has a polynomial
returned-data bound on every raw option result. Child histories contribute to
work totals but are not callback inputs. Test the sharper joint recurrence
first, and use original typing/formation grades if still needed. Reuse rank
compression; do not define D through execution success or rejection. Ambient
soundness witnesses need not belong to the relativized domain.
[Growth evidence](verification/combinatory-goal5-positive-source-resources-2026-11-08/GROWTH.md)
and [remaining obligations](verification/combinatory-goal5-positive-source-resources-2026-11-08/NEXT.md).

## 8 November 2026 — test resources before extending native execution safety

Move the actual all-stage execution and numerical resource contract ahead of
the proposed native five-family graph. Retain its shared U4 guard package as
a design; do not spend another gate proving conditional safety before testing
the admission resources it would need. Instrument the literal option workers,
including failure, with a declared eager sibling order and separately charged
syntax primitives. Record every actual input/output field. Preserve the fact
that an application expansion spine invokes at most one lower-stage substitution.

Main-call traces do not materialize the transformed subject at every ordinary
substitution frame. Its native index and the independent lifting/substitution/
checking witnesses need additional construction and bounds. Serialized field
volume is data size, not time spent encoding it. A numerical upper bound on
arbitrary raw workers may be too loose for the intended tower cut; use the
original accepted source typing and formation ranks to refine it if necessary.
Neither stage descent nor a named numerical domain establishes the needed
native closure, initial-segment or comparison laws. Define the actual D and
K(C) independently of successful execution/rejection and before proving their
soundness. Retain the final exact J(NAT(C)) comparison and Hilbert/MM0 check.
[Revised order and boundaries](verification/combinatory-goal5-positive-execution-2026-11-08/ROADMAP.md).

The eight-module accounting gate now passes fresh acceptance. Keep the numeric
recurrence independent of the workers, and discharge its generic callback
bounds by the joint stage induction. The application bound uses the lower-stage
function once; substitution iterates its same-stage application envelope by
certificate size. This yields a valid all-input bound, not a claimed fixed-height
tower estimate. Reuse existing rank compression and distinguish actual formation
rank from the source producer's conservative executable stage in the next test.

## 8 November 2026 — derive source checking from stage-zero execution

The complete raw stage-zero execution histories follow the actual three
`reject_app` workers, including operational failure. Successful execution
already entails source checking; do not add that as a separate history field.
Replacement checking supplies the independent input needed for returned
checking. The encoded returned certificate is bounded by input-certificate
size times replacement-certificate size; this is not a bound on execution
histories, term growth, runtime or native admission.

Use joint checking/lifting histories for binder substitution, keeping the
replacement certificate and Boolean answer literally unchanged. Independent
raw operation witnesses certify the beta square. Their checking and original
lifting consumers, and uniform standard realization, now pass fresh acceptance.
They do not provide generic transport from arbitrary separate Church-encoded
lifting and checking witnesses.

For substitution safety, derive both Boolean guards and low truth preservation
in one shared-algebra U4 package. An initial flat U5 package was checked, then
simplified by opening one Can2 algebra before packaging its two rank-2 values
with the rank-2 truth map. The map projection uses an explicitly inhabited
constant rank-2 family. The revised package is checked; its integration permits
direct U4 checking/operation motives and removes Unit4 padding. Derive source
checking as true, and retain
distinct neutral/selected atomic outcomes. A complete successful history is not
an extra original-source admission field. Native execution admission remains
open. [Construction and current limits](verification/combinatory-goal5-positive-substitution-2026-11-08/CONSTRUCTION.md).

Reuse large checked programs through original dependent substitution or typed
application spines. The literal lifting family, lifter and Boolean-guard
consumer fill their parameters with established typing proofs. Profiling the
candidate core found repeated constructor-family formation and assembly, not
a rank obstruction. Typed reuse and structural assembly now pass fresh acceptance. All twelve
modules have exhaustive closed reports, complete recursive checking and exact
pristine assumption agreement; focused checks remain separate development evidence.

For the next extension, use one mutual successful-history graph with an
application family, rather than nesting a complete earlier history as a field.
Stage can be erased from conditional safety, while exact external failure
agreement retains it. Application needs separate function, argument and output
Boolean guards: guarding only their conjunction loses component canonicality
needed by expansion. A flat shared-algebra package appears to retain U4, but
this new package and the common graph are unimplemented designs. Preserve
literal conjunctions without eta conversion. [Detailed next design](verification/combinatory-goal5-positive-substitution-2026-11-08/NEXT-DESIGN.md).


## 8 November 2026 — separate execution safety from native admission

Successful concrete all-rank application/substitution workers preserve positive
certificate checking without original typing, context or classifier-rank
premises. Use this smaller invariant for partial native execution safety;
retain original typing and resource estimates for successful source admission.
Do not duplicate the existing workers or infer termination from the partial
safety theorem. [Construction and source review](verification/combinatory-goal5-positive-native-2026-11-08/SOURCE-REVIEW.md).

The first native component is the literal lambda-return continuation after
its lower-stage substitution child completes. Compute the returned
`NExpand (WBeta da du) q` code with the existing branching carrier; construct
its checking trace from independent substitution and child traces, and derive
low answer truth separately. No complete output trace or output-validity
premise is supplied. False answers remain possible, and Boolean canonicality
is derived by folding traces rather than assumed as another field.

Use motive rank 4 and trace-fibre rank 16. Recursive constructors and complete
guard/frame types have rank 17, while `Holds` remains rank 1. The code program
has complete type rank 4 and output-tree size exactly
`6 + code_size da + code_size du + code_size q`; this is not a bound on the
whole worker's runtime, output growth, trace size or admission resources.

The partial ten-clause trace is not a total raw validator, and matching the
external grammar is not a native quotation-realization proof. No admission
bridge from rank-four generation to these rank-sixteen traces is proved.
An opened-algebra or bounded-history interface remains a possible next
construction, not an established solution or a general impossibility result.
Prioritize reusable worker transitions and iteration with that interface;
another isolated constructor does not finish the first obligation. Preserve
the three-step roadmap: complete the bounded native interface, derive internal
resource/source admission and separation, then close the exact consistency
sentence. [Remaining work](verification/combinatory-goal5-positive-native-2026-11-08/NEXT.md).
Goal 4 remains complete; goal 5 remains open.


## 7 November 2026 — positive certificates close external source admission

Use finite positive SN/SNx/WHR_SN certificate data and a Boolean checker,
retaining every original annotation and product field. Generalize the initial
rank-zero substitution/rank-one application pilots in one construction:
application at S r uses substitution at r; substitution at r uses the already
constructed application at r. Strengthen the atomic substitution invariant by
the original classifier's formation bound. This supports every cutoff and
well-formed open context, including dependent application and conversion.
[Construction and exact boundaries](verification/combinatory-goal5-stratification-2026-11-07/CONSTRUCTION.md).

The source producer recurses on the existing six-rule certificate. Its stage
budget is computed from literal product/context ranks and syntax nodes;
SortBounds proves sufficiency without invoking normalization. Variables need
no normalized context lookup; conversion reuses the unchanged subject's
certificate and never normalizes arbitrary untyped equality detours. Child
normalization certificates are generated, not supplied as new source fields.
The raw interface constructs an accepted output for every accepted original
packet; stage-one application to the typed Bottom probe yields external raw
Bottom rejection. This does not use the prior final normalization theorem.

Keep six general modules. Retire only this turn's two unregistered pilot
files after preserving their exact sources and all failed/successful focused
attempts. All 2334 prior proof files and original calculus remain unchanged.
[Independent source review](verification/combinatory-goal5-stratification-2026-11-07/SOURCE-REVIEW.md).

The next native target is an explicit resource-bounded relation with internal
admission on the required finite-ordinal domain, not an assumed total
fixed-rank producer over all standard proofs. The computed formation-rank
budget is not a bound on output size or runtime. The existing fixed-program
obstruction has explicit simulation/lower-bound and output-representation
premises; it neither automatically refutes every relation encoding nor
licenses an unbounded native implementation of these Rocq functions.
Keep resource sufficiency, exact typed-equality trace comparison and the
closed J(NAT(C)) inhabitant as separate remaining obligations. Goal 4 is
complete; goal 5 remains open.

## 7 November 2026 — stop the low payload attempt; specify typed equality

The [source-coverage pilot](verification/combinatory-goal5-coverage-2026-11-07/SEMANTIC-BLOCKER.md)
did not construct dependent application or its terminal connection. Direct
function membership over C:U3 has rank max(4,s+1), so neither a U0 nor a U1
Good payload can contain it. Coding the argument stack alone does not derive
an application law. This stops the attempted interface, not every direct
semantic route. A constructed lower-grade Boolean domain permits a U4-valued
product clause; its original-type meaning, substitution, conversion and guard
placement still require proof. The C:U3 rank calculation is design analysis,
not a new kernel theorem. Do not expand generic graphs to conceal this gap.

Advance the independent proof-format obligation with a finite mutually
inductive typed-equality candidate. Contextual beta carries checked certificates
for both endpoints at the same classifier; transitivity checks the literal
junction and classifier, and equality conversion has its own typed equality
between classifiers. The original six typing shapes and annotations remain.
Erasure drops this additional evidence and preserves accepted judgments,
subjects and classifiers in the existing checker. Reuse the existing finite
alphabet for scope-checked raw serialization; parsing remains independent of
acceptance. General packed inputs and bare closed Bottom certificates have
separate explicit formats.

These are external one-way translations. Standard dependent-congruence
comparison, a native compiler and the exact arithmetic trace predicate remain
open. The negative target needs a sound internal one-way translation, not full
internal equivalence. [Independent review](verification/combinatory-goal5-coverage-2026-11-07/REVIEW.md)
and [remaining obligations](verification/combinatory-goal5-coverage-2026-11-07/NEXT.md)
record the boundary. Goal 4 remains complete; goal 5 is not established.

## 7 November 2026 — use certificate descent and prioritize source coverage

The exact negative consistency target does not require a returned normal form.
Indexed relations may compose at their literal output indices; agreement with
an arbitrary separate extraction fold is required only by that implementation.
Sufficient history/resource evidence must still come internally from admitted
original proof data. A supplied successful-history premise would weaken the
target. [Reassessed dependency order](verification/combinatory-goal5-roadmap-2026-11-07/ROADMAP.md).

Use the existing worker's full certificate tree size as the independent
measure. Its actual suffix cancels between recursive visits; every successful
root and function-spine proof rewrite strictly decreases size, even without
acceptance. Accepted-input preservation then gives actual weak-head completion
with fuel equal to the input certificate size, an actual computed schedule,
and accepted endpoint at the same classifier with context permutation. The
Bottom-probe consequence uses the previous type-sensitive criterion, without
using original strong normalization. This is external termination on the
resource-accepted domain, not original-typing admission or native soundness.

Next test an original-context/classifier-sensitive product/application/
conversion invariant, with explicit dependent substitution and terminal
connection, before expanding generic producers. Fix the exact typed-equality
source predicate; a sound internal one-way translation of its accepted traces
to existing Bottom certificates suffices. Full internal equivalence is not a
prerequisite. [Concrete next pilot](verification/combinatory-goal5-roadmap-2026-11-07/NEXT-COVERAGE-PILOT.md).
The existing Good payload P:U0 cannot carry Bottom/Holds or a product-formed
invariant. Its proved plumbing remains; a rank1 payload variant and useful
source clauses are design obligations, not additional checked results.

## 7 November 2026 — couple Boolean case evidence with low semantic work

The direct Church pair of Can2 and conditional work has rank5. Use instead
`Good_P(b) = Pi Q:Bool->U2. (P->Q true)->Q false->Q b`, with `P:U0`.
Its fibre has rank3; the guard, conditional-work and conjunction consumers
have complete native types in U4. A state-quantified Good motive fits U4.
The conjunction keeps literal `and true c`; it does not assume eta conversion
for opaque c. Native core terms pass fresh compilation, exhaustive public reports and
complete recursive/pristine checking; their separate gate is recorded in the [conditional-observation commands](verification/combinatory-goal5-conditional-observation-2026-11-07/COMMANDS.md).

This replaces a proposed package, not the original calculus or a proved worker.
Good cannot carry C:U3 outputs, state functions or Scope. Generic upgrading
from unrelated Can2 and conditional work remains unproved: construct the
source-rule methods directly. Computation from a Church witness still needs
agreement with its displayed indices, or an interface delivering each actual
value together with its evidence. Test the same sufficient suffix interface
through two native steps before expanding another raw graph.
[Exact ranks, terms and remaining representation problem](verification/combinatory-goal5-failure-reentry-2026-11-07/PRODUCER-DESIGN.md).

## 7 November 2026 — distinguish execution, target analysis and failure status

Raw Analysis plus an exact-length replacement prefix is sufficient for the
literal worker's Done result and exact ordered log/suffix, without resource
acceptance. Root ArgumentAnalysis supplies that prefix. Thus genuine worker
errors are excluded on this raw analysed root domain, while a completed target
can still fail analysis or revive acceptance.

Keep accumulated false status separate from the target's actual residual.
Dead(index) is literally Bottom0: actual beta-false source validity enters it,
independent data operations still compute their results, and the same h is
retained. Do not package operational indices with a new unchecked projection
coherence claim or invent values after Failed. Scope and genuine operation
proofs remain independently supplied/constructed. The selected adapter reuses
existing projections and the actual source-Valid mismatch; its general typing
API has closed operational inputs and arbitrary open failure proof.

These results support the failure branch, not a complete native producer.
External finite composition is not a native schedule iterator. The successful
branch still needs compatible assembly and child guards within the exact ranks.
[Precise theorem scope and remaining work](verification/combinatory-goal5-failure-reentry-2026-11-07/FAILURE-PROTOCOL.md).

## 7 November 2026 — separate low output observations from iteration

Keep the proved same-classifier re-entry obstruction and every prior proof.
Add Obs0 with the literal Analysis/Arguments rules and operation guards, but
U0-valued result predicates. Actual Analysis4 lowers by Unit3 padding; low
Bottom fills an opened algebra. Fibres remain U12. This output-interface
repair is not a worker or re-entry theorem: `Valid(e) -> P` is U2 and target
Can2 is not supplied. Test a conditional algebra before extending assembly;
its varying C:U3 state cannot be quantified inside a U0 motive. Conjunction
validity also needs independent child canonicality, which a conditional
recursive hypothesis does not supply. A real application/substitution algebra
and returned reusable evidence are required. Reuse the existing U5 compatible
Walk algebra; its compatible case alone is not new worker coverage. The new
branch must handle actual worker failure using low validity after opening
the output algebra, without assuming a high Walk certificate there.

The new weak-head separation criterion uses original typing/conversion and
preservation without invoking normalization. Probe termination and native
internalization remain separate obligations; the identity probe shows why
the classifier must survive. Original-typing adequacy must cover all six
rules, not just the auxiliary resource checker. Goal 5 remains open.
[Exact interfaces, rank checks and next contract](verification/combinatory-goal5-reentry-revision-2026-11-07/REVISED-INTERFACE.md).

## 7 November 2026 — stop low-validity re-entry at a proved interface boundary

Opening the target algebra avoids some Church packaging rank increases, but
cannot repair the current re-entry interface. A concrete raw/native source
Analysis has a false comparison between actual classifier o and expected
`[]=>o`. In the context `h:Bottom0`, low Valid holds, while every target
Analysis at that expected classifier is excluded. An actual U4 index separator
would turn such a target into higher-rank explosion; original typed normal
forms rule that out for arbitrary terms. Preserve the accepted joint driver
and its independent compatible input fields; do not substitute desired
compatibility hypotheses for the missing derivation.

The next design must either independently construct stronger certificate
coherence from original typing/certificate data, or use lower-rank semantic
observations relating actual and expected classifiers. Check that design
together with re-entry and Bottom separation before expanding the producer.
Original typing of the object term alone does not exclude the example; the
stronger evidence must connect the chosen certificate to its construction.
This is a boundary of these inputs and this conclusion, not a general
impossibility result for internal consistency. [Detailed blocker](verification/combinatory-goal5-step1-boundary-2026-11-07/BLOCKER.md).

Keep the new implementation dependencies qualified. For the separator, check
an open comparison parameter and install the separately typed closed program
through original substitution; this avoids rechecking its large closed payload
at each binder. Retain the initial 90s timeout and exact source versions.

## 6 November 2026 — merge traversal with its semantic consumers

Use one independent Walk/Arguments graph for the seven resource clauses,
literal source/output and stream/log/suffix indices, both contexts and the
shared classifier. An extra residual `needs` conjoins only the consumed
replacement residuals. Its validity is an input to the forward map, while
target validity is a conclusion; no validity or computed endpoint Analysis is
a constructor field. The selected base Analysis is independent input evidence,
and a genuine lift chain supplies its current-depth interpretation.

Choose motive U5 before implementing traversal: one bundle retains source,
target and needs canonicality together with their SAME-U1 validity map.
Opening the existing U4 Analysis algebra and padding by inhabited `C -> C`
lets the endpoint consumers use that motive without higher elimination of
the old Analysis witness. Lift-chain input rank16 dominates graph fibre18;
complete actual consumer/recursive constructor types have rank19. All ranks
and actual programs have focused original-PTS checks.

Keep coverage separate from this conditional graph theorem. Shared classifiers
and same-bound-list context guards still need construction from accepted input.
Standard external realization does not provide a uniform native assembler;
the latter's complete motive must include streams, dependent outputs and
compatibility before selecting a source stage. The old U4 fold gives no
automatic U5 elimination. Fresh-binder substitution is compatible with the
ordered resource classifier, while the enclosing-binder beta counterexample
still restricts schedules. [Merged scope and remaining steps](verification/combinatory-goal5-native-walk-2026-11-06/MERGED-PLAN.md).

Do not solve re-entry merely by increasing both motive stages. For the literal
staged schemas, direct materialization followed by endpoint consumption would
require `p >= max(18,w+2)` and `w >= p`. The
[rank calculation](verification/combinatory-goal5-native-walk-2026-11-06/RANK-REVIEW.md)
excludes that architecture; it is not a checked staged implementation or a
general impossibility result. Investigate opening the target algebra before
source elimination, with actual output equations and fully checked motives.

Separate long constructor reflection from its short installation proof for
bounded feedback. In endpoint installation, direct structural evaluation
congruence avoids normalizing large closed graph payloads; native definitions
and existing theorem statements are unchanged. Preserve all failed probes and
timeouts. The current fresh audit freezes actual dependency bytes against this
task's baseline, while observing unrelated edits outside the closure; it does
not rewrite the earlier failed global guard or weaken kernel/pristine checks.

## 6 November 2026 — staged raw graph and the environment rank boundary

The same seven concrete operation witnesses install the six-rule typing graph
at every external motive stage. Do not infer stronger elimination for the fixed
operation certificates from this graph staging. The heterogeneous product-input
package accepts actual supplied A/B values and eliminates dependently in their
raw rank indices; construction of those values from recursive certificates is
still a separate semantic obligation.

Reject the proposed same-level universal-entry Church environment/global TypeSem
motive combination. Original product inversion and sort-rank uniqueness prove
that its environment rank e satisfies e>=s+3 while its relation fibre requires
s>=e+2, independently of every method body. The concrete open template context
discharges the relation-formation premise. This is a boundary of that encoding,
not an impossibility theorem for full coherence/CPS. Staged environments,
independent value carriers and environment-specialized motives remain candidates;
they must construct zero-lookup transport and dependent substitution instead of
placing those desired laws in a record. Native conversion paths still include
untyped intermediate terms. These five checked modules are now registered after
the base audit passed, with separate fresh1097-declaration proof checks and
strict scoped reconciliation now passing. The original global comparison's
failure on concurrent unrelated SC Dune additions remains unchanged. Exact
additive projection and unchanged compiled sources justify scoped acceptance;
the concurrent modules are excluded. A separate additive SI alias makes the
existing CI stage reach the new audit without altering proof inputs.
[Exact private versions and review](verification/self-interpreter-raw-certificates-2026-11-05/worker-product/FROZEN-MODULES.json).

Rocq timing also isolated repeated expensive checking in three renaming and two
lookup proofs. Reuse their existing independently proved target-sort theorems
with the original-typing sound head-conversion checker. Preserve every native
program, theorem statement and proof terminator. Full private modules pass
161.912s/191.019s with45/36 closed reports; the measured application/step costs
fall157s->11s and338s->16s. These exact proof-only changes join the two earlier
replacement changes in the staged preservation audit, with no broad exemptions.

## 6 November 2026 — independent annotated source substitution and scope reuse

The source-substitution and certificate-traversal capabilities remain necessary
for the chosen operational route, but their separation is an implementation
choice. The next general traversal may be built together with its semantic
transport. Old-carrier replacement and the concurrent self-interpreter pullback
through `down` do not compute an output on C1 or provide its generation; no
upward bridge or self-interpreter dependency is assumed.

Use `Subst k v M M'` with the CURRENT lifted replacement. Its six clauses cover
all original annotated syntax: selected variables return v, other variables
reuse inverse index lifting, and each binder transforms its annotation before
recursing under a successor cutoff and genuine zero-cutoff replacement lift.
Construct generation and output by actual folds, using only independent input
generation and operation guards. In the selected clause the input replacement
is itself the result; no generation of a separately computed output is assumed.
Motive U4, fibre U14 and full recursive constructor/consumer rank15 are checked
separately; these ranks do not provide stronger semantic elimination.

For standard-input scope, reuse the original-term `scope_witness` and transport
its type along actual output-fold beta and `down_quote_beta`. A second old-carrier
cutoff generalization would duplicate that same standard-only result, so its
uncompiled draft was removed and retained as review evidence. Neither arbitrary
native scope preservation nor a generation-to-scope implication is claimed.
[Necessity and exact prior-contract review](verification/combinatory-goal5-source-substitution-2026-11-06/NECESSITY.md).
The [accepted closure and evidence](verification/combinatory-goal5-source-substitution-2026-11-06/COMMANDS.md)
retain an unrelated concurrent InternalReplacement change explicitly: the old
global guard remains failed, while all69 actual inputs and70 compiled objects
are exact. Separate reviewed reconciliation preserves1807 other prior sources
and excludes the outside edit from acceptance. Neither proof checks nor the
original sealed runner are changed to resolve that concurrency.

## 6 November 2026 — native typing certificates at stable raw indices

Use the existing finite structural tree encoding in BranchingCarrier's U3
carrier, with a direct normal quotation sharing one algebra binder spine.
Conversion leaves the raw subject literal; application uses an independent
scope-aware original substitution certificate. The six original typing clauses
retain lambda annotations and the exact max(S a,b) product rank. Conversion
retains all seven original step clauses and unrestricted finite symmetric paths;
scope guards do not require typed intermediate terms.

Reuse exact original annotated lookup/replacement through the native downward
carrier bridge, proving its beta agreement only at standard quotations. This
does not assume an inverse or no-junk theorem for arbitrary carrier inhabitants.
Construct product-rank arithmetic independently from native numeral/successor
certificates. Keep operation programs symbolic in checked templates and apply
them with NamedSpine/original substitution, avoiding repeated normalization of
large closed dependencies. A typed operation record supplies program typing,
never semantic decoding or coherence. Whole-source realization, uniform normal
certificate payloads and the dependent semantic decoder remain separate gates.

After Rocq `-time` isolated repeated checking of already sorted replacement
result types, reuse the existing proved head-conversion checker with independent
target-sort lemmas. Preserve all native program definitions and theorem headers;
acceptance records the exact proof-only exceptions instead of claiming that every
old proof file is unchanged. For ReplacementRealization, prove the existing
named type shapes through symbolic assembly and renaming equations, keeping
large closed operation programs opaque to the computation. All its11 program
definitions and11 theorem headers remain unchanged. Literal recovery remains staged: positive-number
witnesses eliminate at rank1, and natural-number witnesses at rank4. Use a
rank1 finite state and actual rank4 padding, rather than assuming a higher-rank
eliminator from the certificate's own type rank.

## 5 November 2026 — reuse index lifting in the inverse variable position

The independent unselected clause stores `Index.Lift k j i`, rather than a new
inequality oracle. Eight explicit indices retain both source endpoints and the
exact proof/stream/log/rest. Generation uses the actual index consumers, reversing
input/output positions correctly, and independent data guards for labels/streams.
Payload projections fold the constructor using exact-rank inhabited padding.
Constructor/fibre rank 12 and full consumer rank 13 are checked in original typing.
The method motive remains U6; consumer type rank 13 does not supply elimination
into Analysis fibres in U12. Choose and check the stronger semantic motive
before fixing the general traversal encoding.

Standard realization constructs the inverse index edge and uses original
`push_other` to obtain a genuinely scoped output variable. Scope is proved
separately; generation does not imply scope, acceptance or arbitrary no-junk.
The selected-only argument driver remains selected-only. Next, construct raw
annotated substitution on the resource carrier; the old U0-fold replacement
relation and downward carrier bridge do not supply an upward inverse.
[Next contract and reuse boundary](verification/combinatory-goal5-unselected-2026-11-05/NEXT.md).




## 5 November 2026 — derive schema support; keep raw-indexed certificates distinct

Derive endpoint support from CoherenceLawProvision.schema.declaration_rename,
using the canonical environment. Do not assume it separately or silently allow
schemas to inspect later witness fields. Construct schema path libraries from
actual typed fields; arbitrary separately instantiated endpoint banks still
need an embedding argument. Consequently adding current-style schemas cannot
establish completeness for all recoverable open codes. This theorem does not
identify the actual source producer's image or refute every replacement interface.

Iterate one final witness in one fixed context to distinguish action depth from
value/result ranks. Preserve actual typing, normal codes and a shared typed
recovery; normal whole interfaces use explicit independent normal-prefix data.
Do not identify those ranks with the full source quotation budget.

A displayed source index alone leaves semantic fibres free to depend on the
transported value. The more structural candidate is a native indexed Church
encoding of the original typing/conversion graph: conversion preserves the raw
subject index literally, application uses raw syntactic substitution, and
semantic transports occur inside the decoder. A homogeneous native raw carrier,
six original-rule constructors, substitution/weakening, universe/rank closure,
actual dependent decoder and common normal fold must all be constructed. Existing
ChurchSyntax has an externally scoped HOAS code type, and FullSource certificates
are metalevel data; neither is already this native interface. Do not add decoder
soundness or conversion coverage as a substitute premise.
[Detailed review and primary-source limits](verification/self-interpreter-full-coherence-2026-11-05/DESIGN.md).

## 5 November 2026 — independent iterated zero-cutoff lifting

The chain stores zero/successor structure and genuine one-step AnalysisLift
edges sharing exact source/context endpoints. It fixes the selected sort,
replacement certificate, classifier and literal residual. Neither endpoint
Analysis, Gen nor Valid is stored. Consumers fold the chain using separately
checked original-PTS one-step programs and independent base evidence. The last
edge already constructs its own endpoints, so the successor algebra may ignore
its earlier Analysis/Gen induction result without assuming the desired output.

The Analysis(base)→Analysis(final) motive needs exactU13; the chain fibre isU16
and its successor/full consumer types areU17. Generation uses a separately
inhabitedU12 padding domain to reach motiveU13, never cumulativity. Uniform
realization chooses one residual syntax before arbitrary renamings/cutoffs,
then specializes it to every repeated zero shift. Equality of Boolean results
alone would not establish the literal residual index needed by composition.

Standard integration proves exact lift_term/lift_context endpoints and original
source scope and applies the actual consumers alongside the selected witness.
It does not extract semantics from arbitrary Selected inhabitants or construct
a total native chain producer from Num/Gen alone. General traversal and forward
low validity remain separate gates. Preserve the rejection-revival and ordered
binder-classifier counterexamples.

Public type sorting uses small open templates and ORIGINAL typed substitution.
Concrete named applications explicitly reduce map/fold_left while keeping large
closed graph terms symbolic. The existing rules, programs and prior1793 proofs
are unchanged. [Frozen candidate](verification/combinatory-goal5-lift-chain-2026-11-05/FROZEN8.json).

## 5 November 2026 — native selected occurrences and exact stream threading

The independent selected clause has seven indices: cutoff, original source,
input proof, input stream, output proof, ordered use log and remaining stream.
Its constructor fixes a selected variable/rvar pair and a nonempty stream,
returns the first replacement literally, records its label/proof pair and
retains the tail. Genuine numeral and input-generation witnesses are supplied;
no output Analysis, generation or validity premise is added. Generation of all
seven endpoints and actual payload folds have complete type rank11.

Use a plain-list append relation for logs. The existing context append requires
numeric occurrence indices and cannot accept arbitrary resource labels as its
first fields. The new relation derives endpoint generation from its constructors.
An empty/cons argument driver shares each child's exact remaining stream with
the next visit and appends its use logs in order. Complete generation and
output/suffix fold types have rank13. Native standard applications are typed;
constructor beta and finite-list induction identify the exact outputs and
suffixes without traversing inserted proofs or returning the output index as
an implementation shortcut. Equal labels still occupy distinct slots.

This argument driver is instantiated with selected-variable visits. It does
not yet cover arbitrary source syntax or establish Analysis/Valid transport.
The eventual general mutual driver should reuse or open this child algebra;
do not relabel this finite component as general substitution. The rank6 motive
used for generation/data folds does not directly eliminate into rank12 Analysis.

The next semantic component is independent iteration of zero-cutoff lifting.
One existing lift at cutoff k is different from k zero-cutoff lifts. Retain
the same proof, classifier and literal residual, construct final Analysis and
generation using actual existing consumers, and check complete chain ranks
anew. The [next contract](verification/combinatory-goal5-native-substitution-2026-11-05/NEXT.md)
records exact original-source/context agreement and subsequent soundness gates.

Explicitly instantiate native constructor beta lemmas before composing them.
Implicit application expanded large closed encodings and hit two180s feedback
timeouts; explicit arguments made those inference steps complete immediately.
No statement, calculus rule, proof-checking requirement or timeout limit was
weakened. The fresh inventory scanner also distinguishes term-level `with`
from genuine mutual declarations, with positive and negative fixtures.

## 5 November 2026 — computed occurrence transport before native realization

Keep the raw transformer pure and source-directed. At the selected variable
it returns the supplied proof literally; a binder raises the cutoff and an
application visits the function before its repeated argument premises. Inserted
proofs are never recursively traversed. Structural errors, short streams and
unused entries have explicit outcomes; success does not certify arbitrary
replacement labels. No infer/analyse or target-acceptance oracle occurs in the
computation.

The correctness invariant retains the actual source certificate, an arbitrary
untouched suffix, the exact ordered type/proof use log and the computed context
splice. Replacement validity is checked independently against the original
argument. Original subst_at handles all annotations; the same replacement
certificate checks the correctly lifted argument under binders. The public
root theorem reconstructs these inputs from any accepted raw source certificate
and proves acceptance of the exact returned proof. It does not select a fresh
certificate via infer_complete.

Use a separate total source-only execution for supplied finite function-spine
schedules. The certificate driver retains argument lists and feeds its computed
output into each next step, including newly exposed root redexes. Schedules
cover exactly the established weak-head paths; this gives neither an algorithm
finding a terminating schedule nor preservation under arbitrary enclosing
binders. Ordered resource classifiers and the previous rejection/binder
counterexamples remain unchanged.

These are external algorithms and proofs. Their successful checker equations
do not furnish internal comparison truth, native output generation/Analysis,
or a low-rank validity term. Construct that native traversal independently,
with output graphs and validity as conclusions. Full native regularity is still
an optional stronger reverse interface, not a prerequisite to the compatible
forward finite-frame transport.


## 4–5 November 2026 — compatibility before general resource substitution

Retain the classifier discarded by a function-position proof rewrite.
`ResourceSubstitutionRevival` shows that naive substitution can change a false
source residual into an accepted target at the same context and result type,
even with well-formed declared resource types. Thus unrestricted preservation
of rejected candidates is false. This strengthens the earlier order-change and
positive-to-structural-failure examples without changing the resource checker.

The fixed-head parser recognizes its exact proof shape independently of
acceptance. Source inversion recovers both child analyses; the source's actual
comparison truths imply the required replacement classifier. Construct the
target graph and its context in the opposite concatenation order, proving a
permutation instead of assuming exchange. Under independent compatible child
analyses, both checker outcomes agree. This is equality of evaluated residuals,
not literal residual expressions. External regularity derives the extra type
check from accepted resource derivations; it is not a new input premise.

For the general external theorem, use one supplied replacement derivation per
literal context occurrence, with output context the ordered concatenation.
Mutual induction on the independent resource rules handles binders by inserting
the local variable witnesses and shifting supplied replacement derivations.
Keep this derivation construction distinct from an executable raw proof-stream
rewriter and from its native fixed-rank implementation.

Literal classifier preservation under arbitrary enclosing lambdas is false
for the unchanged ordered resource checker. `ResourceSubstitutionBinderOrder`
proves that no target certificate realizes the source classifier in the closed
example `lambda z.(lambda x.x z)z`. Preserve the order information and use the
proved root/function-position path theorem as the next operational specification.
A general contextual route would need an explicit resource-type equivalence;
it cannot silently quotient arrow domains by permutation. Weak-head preservation
alone has not yet been shown sufficient for original-PTS adequacy or conversion.

Separate forward construction from reverse outcome preservation. In a
compatible function-head frame, forward validity only discards source checks;
it does not require full Analysis regularity. Arbitrary accepted-source coverage
still needs internal compatibility/shape reconstruction: external
`code_eqb_correct` is not an internal transport term. It is not yet proved that
forward preservation alone suffices for original-PTS conversion or consistency.

The stronger reverse interface needs to restore discarded type checks. Its
native regularity route requires comparison-truth transport for type validity
and Bound/Outer/Append preservation of declaration validity; existing context
graphs certify shape only. The desired low conclusion fits the Analysis motive,
but constructor closure is still unproved: existing type-automaton interfaces
require higher-rank generation guards. Do not insert those guards into the low
motive without a checked rank argument. See the
[contract review](verification/combinatory-goal5-triple-2026-10-30/recovery-2026-11-04/substitution-review/REVIEW.md).

## 30 October 2026 — fixed binder transport and general substitution boundaries

Keep the finite triple frame independent: two child analyses, one middle
cutoff-zero lifting driver, three independent diagonals, three actual cross
comparisons, and genuine Bound/Outer plus four ordered Append witnesses.
Derive both middle endpoint analyses and generations, all three domain
generations/self-traces/truths, and every Boolean guard. The complete frame
has checked full type rank15. Standard instantiation constructs every operation
certificate and shares one NamedSpine proof across endpoints and validity maps.
The wrapper Boolean remains literal; only its Holds observation converts.

Do not generalize this finite same-context/positive-endpoint interface
unchanged. ResourceSubstitutionOrder proves an accepted original beta example
whose free context order changes; ResourceSubstitutionFailure proves that a
positive false source analysis can become structural target failure while both
checkers reject. General substitution needs explicit occurrence order and
outcome evidence, or a justified narrower compatibility interface with proved
accepted-case coverage. These are local boundary results, not impossibility
theorems for the consistency programme.

Keep source/rank definitions, generic constructor typing and actual parameter
installation separately reusable. Measured constructor computation/replay
requires one unchanged scoped360s check (265.788s); forward typing similarly
passes216.595s after an unchanged scoped360s retry. The default stays180s and
all timeouts are retained. Fresh acceptance still requires full recursive VM
checking, complete public coverage and the pristine assumption comparison.

## 30 October 2026 — lifting before general resource substitution

Keep the next native driver independent of its desired endpoint analyses:
cutoff/index/source traversals, ordered context operations and comparisons are
constructor guards; target Analysis, generation and validity are outputs.
Use a separate recursive motive large enough to construct the existing
rank12 Analysis fibre, with two endpoint consumers instead of an existential
package at an unjustified rank. Derive C1 source generation constructively;
a C2 renaming witness alone does not provide it. The checked simultaneous
lifting motive is rank12, its fibre rank14, and both endpoint/generation
consumers have full type rank15. Keep the residual literally shared.

Abstract heavy closed programs as parameters of checked templates, then install
their actual typed values with original substitution. Separate full-type replay
from body replay; this keeps final focused checks within the unchanged180s
default. Use explicit Unit11 padding for generation, not an implicit rank lift.
Fresh build, exhaustive public checks, recursive VM kernel and complete pristine
assumption comparison all pass; proof factoring did not weaken acceptance.

The three-occurrence test retains the inner annotation as a fourth syntactic
substitution site, without counting it as a resource premise. External
fixed-spine inversion recovers the three child analyses independently and
proves checker-result agreement, including rejection and structural failure.
That theorem does not instantiate the native driver. Empty-arrow comparison
wrapping retains the literal two conjunctions; prove Holds transport without
claiming Boolean eta conversion or arbitrary-trace compiler coherence.

## 30 October 2026 — actual diagonal comparison in fixed duplication

Keep the two same-u child analyses independent and retain all four comparison
programs. Derive context shape and right-unit append from one actual Append
witness. Build both literal indexed endpoint graphs before deriving their Can2
guards. This is a finite constructor theorem, not inversion of arbitrary
Analysis inhabitants.

Use an independent atom/pair Diagonal(x,z) graph, with no Boolean answer or
truth field. Its result is the literal old comparator on Down x, Down x and z.
Opening the output algebra constructs Gen4 and the exact Trace; a low Same
consumer proves the result true. Replace redundant GenA/B and naked diagonal
result/trace fields with two such witnesses. Do not claim Gen4→Diagonal or
functionality of arbitrary self-traces.

Inverse validity derives both domain checks from the actual [A]⇒[B]⇒R check
and both self-comparison truths from diagonal evidence. The reusable residual
helper's nine Can2 parameters are all derived in the final fullU13 adapter.
Keep Valid:U1 and literal source/proof/residual indices. Standard raw endpoint
coverage and standard diagonal coverage are separately checked; their comparison
programs agree by beta conversion, not a claimed equality of proof witnesses.

New modules use qualified dependencies/imports, avoiding exported nested Module
aliases. Factor typing through checked open templates and original substitution;
keep all1712 prior proof sources frozen. Recorded replay costs justify scoped
360s checks, without changing the180s default or omitting kernel replay. The
recommended next route is a structural resource-substitution driver; arbitrary
native inversion remains a stronger alternative.

## 30 October 2026 — source-indexed operational resource graph

Keep source, proof, context, candidate type and residual program as shared
indices of two mutually Church-encoded analysis families. Include independent
C1 comparison and context-operation traces, not acceptance or output Can2.
Actual append/outer fibresU10 raise the graph to fibreU12 (motiveU4); high
fixed driver ranks are compatible with unchanged Valid:U1. The residual leaves
may contain the actual finite-state type checker, so graph closure/derived
Can2 must not silently require the older Boolean-leaf expression Gen4.

Source scope is a separate coindexed old Scope witness at Down endpoints.
Standard realization fixes the selected constant to a quoted natural. Neither
source scoping nor Num/Pos/Succ(Down i) establishes C1 generation of arbitrary i.
Success with a false residual, structural analysis failure, and scope failure
remain distinct. Native failure outcomes and original-PTS resource adequacy
are further obligations.

Separate arbitrary-graph canonicality from standard evaluator agreement.
The native guard returns Can2(Eval e), not Valid e; standard realization is
constructive Rocq existence from independent external Analysis. Raw failure
coverage remains external. Fixed erasure constructs both indexed endpoint
proofs, then feeds them to the guard; this does not invert arbitrary analysis
inhabitants. The two endpoints share selected/context/type, not source/proof/
residual. Native duplication/general substitution remain the next closure gate.

Preserve literal programs while factoring their typing proofs through checked
open templates and ORIGINAL substitution, or through prechecked named application
spines. Sorted-lambda checking requires an already proved original type formation
and literal domain matches. New bounded head comparisons have proved original
beta soundness; they do not add eta/cumulativity or replace the target judgment.

## 30 October 2026 — separate resource computation from its source provenance

Use a separate C1:U3 carrier with U1 folds for actual branching Boolean and
finite-state resource-type recognition; retain the old C:U2 and exact Gen4
level. Can2 is constructed from generation, not asserted for arbitrary Church
Booleans. Residual-expression generation includes both true and false leaves.
Open the output algebra before constructing transformed generation; retain
actual full ranks7 for residual transport and9 for occurrence-frame consumers.

Keep independent source resource typing, output-neutral candidate analysis
and analysis-graph rules. Contexts retain occurrence order/multiplicity;
duplication uses two distinct derivations of the same original u. Only
syntactically reflexive comparisons may be specialized; actual child/type
comparisons keep both operands and independent traversal programs. Erasure
keeps raw u and its annotation in the occurrence evidence but requires no
resource proof of either. Allow rejected and malformed inputs in coverage.

Native occurrence consumers use SHARED indexed endpoints. Canonical projection
beta does not imply arbitrary-frame projection/index equality. External
analysis/quotation and typed residual transport together are not a native
source-indexed interpreter. The next integration is a fixed-rank realization
and production of the existing independent Analysis/ArgumentAnalysis graph,
including context operations, comparison endpoints and failed executions.
No target acceptance, successful normalizing history or output generation may
be introduced as a substitute premise. See the updated
[coded-validity experiment](../../theories/self_consistency/LOW-VALIDITY-PILOT.md).

## 29 October 2026 — retain source origins; distinguish recovery from coherence

Contract consecutive conversion derivations before normal quotation, preserving
the identical annotated source judgment. Discard a chain only when its original
and final types are literally equal; otherwise compose its original conversion
path into one d_conv. Recurse through all six rules and context evidence.
This requires no target factorization premise and cannot increase repair counts.
Keep raw quotation as a reference; route the full three-fold representation and
intrinsic readback through CoherentQuotation.

Generalize last-witness separation to every motive level with a fresh arbitrary
family B:D_d->U0. Permit earlier witness-dependent equation endpoints, retaining
explicit prefix-support and typed-filling hypotheses. Do not infer arbitrary
acyclic-bank coverage or producer reachability from common recovery. A one-way
argument cast remains in the dependent codomain under the present application
interface; moving it to the function only relocates that obligation. A stable
syntactic-index/semantic-value separation would require a new substitution and
application interface, not an unproved strengthened source premise.

The repeated residual is not evidence of availability-dependent proof selection:
composed recognition depends on endpoint syntax, and the contextual fallback
has no descriptor lookup. A contextual memoizer is a separate reuse improvement,
requiring actual telescope-indexed eraser checks beneath binders. It cannot by
itself replace source-specific equations by a uniform operator library.
Rank-zero repairs can recur as Eq_0(C_0,...,...) : U2, so these rank formulas
do not supply a descending measure. Relative roundtrip action laws are a
plausible additional class; their production recognition and full closure remain
unproved. See the scoped [interface review](verification/self-interpreter-witness-provenance-2026-10-29/DESIGN-REVIEW.md).

## 30 October 2026 — distinguish exact algebraization from equiconsistency

The raw Hilbert Horn theory can be made essentially algebraic by replacing
relations with jointly monic witness sorts and inference rules with operations
on finite endpoint-equality domains. Preserve reduction as relational evidence;
quotienting raw terms by beta would add untyped subject expansion. The existing
typed QIIRT is a separate construction, not automatically an equivalent category
of arbitrary models.

For consistency, a simpler ordinary equational encoding replaces each relation
by a bounded-meet-semilattice value, with premise-meet <= conclusion equations.
Void denial becomes h(M,Void)=0; the extra0!=1 condition concerns that truth
sort. This preserves nondegenerate-model existence, not all model morphisms.
Do not infer nondegeneracy from free-algebra existence, or from a nontrivial
raw syntax carrier. An isolated marker-sort collapse law gives the alternative
nondegenerate extension of the exact witness presentation. These are analyzed
presentations, not new native PTS primitives or an internal consistency proof.

## 30 October 2026 — test generation replenishment on an actual transformer

Keep the existing C:U2 and add Gen4 at exact motive4, with explicit inhabited
padding for lower motives. The restricted identity checker and homomorphic
fill operation provide a concrete test: open the requested output generation
algebra before folding the driver and seed. Handle the seed's eta expansion
by a second constructor fold, never by adding eta conversion. Bind the repeated
seed proof once using ordinary lambda/application. Explicit reentry must feed
the CONSTRUCTED generation witness into a new driver; seed-only composition
would not exercise replenishment.

This checked example disproves a blanket inference that repeated generation
must raise ranks, but does not establish resource splitting. Its checker
provably ignores a rejected second premise. Use a new independent resource
checker for the two-occurrence `(λx.k x x)u` test, preserving separate argument
proofs and exact occurrence paths. Try an opened output algebra with explicit
joint endpoints before a higher-rank transcript. Neither Boolean equality nor
a raw joint record supplies endpoint transport or all-input coverage for free.
The erasing case must allow a divergent untyped argument with no resource proof.

## 30 October 2026 — literal arithmetic bridge and low-validity boundary

Interpret the exact MM0 projection guards and newest-first numerical traces in
standard naturals, then prove agreement with original annotated syntax and
Typing.typ. Scope,13-case lift/substitution,lookup,11-case conversion and6-rule
typing retain literal guards. Reconstruction must cover arbitrary accepted
codes and cannot add original context well-formedness. Remove the new Expr
scaffold after the literal adapter supersedes it; retain its source in evidence.
The independently checked MM0 universal theorem and native encoding theorem
complete goal4 at separate foundations, without claiming a Rocq MM0 verifier.

Proceed to the requested code/low-validity experiment only after that acceptance.
The existing resource library supplies structural lookup/growth, not the new
non-idempotent resource-typing beta theorem. Check an actual Gen4 and explicit
rank3-to4 padding before relying on the proposed formation calculation, then
construct/check a concrete resource certificate operation. Low-rank truth of a
Church Boolean does not by itself prove arbitrary outputs are canonical.
Generation and capacity must remain independent of acceptance and soundness.

## 30 October 2026 — actual classifier metadata in MM0

The compiler's intermediate atom alphabet admits the fixed K13 schema only
with its already proved literal52 derivation. This avoids recursive K metadata
construction while leaving both literal Hilbert axiom predicates unchanged.
Do not describe this intermediate alphabet as literally the55-rule catalogue.

For finite S application spines, obtain the domain metadata from the actual
classifier-code theorem for the already formed argument. Native uniqueness
aligns its classifier with the independently typed finite template. Actual
operand/family codes still have to be constructed. This permits a triangular
family recursion by prefix length and avoids duplicating the42 domain-prefix
replacement table. Use native typing to validate finite templates; converting
cached classifiers to arbitrary Hilbert target types would require independent
Hilbert sorting and must not be treated as free regularity.

## 30 October 2026 — concrete literal programs before finite replacement

Use a small shared open applicative syntax for literal61/66 constructions,
then close it into the actual Hilbert code type. Prove each finite operator
once with genuinely typed free variables and instantiate by original native
substitution. Finite reduction computation is confined to these fixed
operator templates; it is not a bounded normalization assumption for arbitrary
inputs. Retyping a forward program compares classifiers only and requires
independent typing of the unreduced program.

The polymorphic arrow is constructed codomain-first and transposed. This
avoids the cyclic canonical-stage replacement and the unproved generic
uniform-abstraction proposal. Full/sort stages use one dependent exact table;
domain-prefix programs use the same Program certificate interface. The
compact61 proof is an independent six-rule derivation translation, matching
the already checked Rocq and MM0 economies without assuming either kernel's
judgments in Agda. PA/MM0 literal55/52 equivalence is separate from original
source correspondence and from the future PTS-internal consistency experiment.

Classifier-only arguments may be replaced using beta conversion when an
independent forward computation proves that the literal operator erases them.
Actual runtime inputs retain forward reductions, including all surviving
annotations. DoubleMap specializes the existing dependent composition theorem;
the original first-S product prefix is a thin facade over the shared finite
table. Avoid exporting whole implementation modules through finite-case
aliases: doing so duplicated large dependency structures in Agda. Qualified
references preserve the same proof and computation endpoints without that cost.

Two-prefix value and product constructors share literal K/S application
infrastructure. Their substitution/naturality lemmas first compute on fixed
free-variable templates, then transport to opaque input programs. Supply exact
reduction endpoints and code scopes at concrete uses: inference otherwise
attempted to unfold generated programs, causing180s timeouts or an inverse-
expand metavariable failure. Explicit arguments restored4–5s safe checks;
neither checking limits nor mathematical hypotheses changed.

S3 and S4 exposure lowering share one three-prefix constructor. Its native
forward proof opens the supplied lambdas exactly, preserving an arbitrary
body; it does not run a fixed reduction budget on that body. Concrete finite
catalogue applications supply independent original input typing and exact
source reductions. This removes the duplicated S3 lowering proof while retaining
its public certificate and program endpoints.

Close the last S-domain family by a support theorem over the actual annotated
canonical code: every S-domain index5 atom is absent, at all rank parameters
and in every annotation child. Its independently typed raw realization can
therefore use only the already constructed S0–S4 replacements. This closes
all42 positions without a recursive replacement assumption. The public
NativeLiteralCompleteness facade instantiates the actual total domain table;
its literal66/compact61 completeness concludes propositional derivability,
not an untruncated extractor from arbitrary native typing evidence.

MM0 regularity uses an independently generated well-formed-context relation.
The original typing relation accepts scoped contexts and is not strengthened:
regularity for every merely scoped context would be false. Full weakening
and typed substitution retain their original unrestricted statements.

## 29 October 2026 — forward programs as an alternative to measured deduction

Preserve the literal61/66 catalogue and original annotated typing. First
construct native-typed applicative subject and classifier programs with exact
FORWARD reductions; original beta equivalence alone is insufficient. Structural
Agda graph compilation now supplies these over the accepted stage alphabet.
Induction on actual applicative codes recovers Hilbert typing using native
inversion/uniqueness and common forward reducts, with no native-typing rule
added to H. Finite atom replacement must independently certify raw program
typing; typed normal readback cannot be transported backwards through beta.
Keep the resulting cross-language and finite-catalogue obligations explicit.
Ordinary tree size and globally deduplicated vertex counts still do not
justify the missing general sharing-aware deduction induction.

## 29 October 2026 — exact Hilbert spines before deduction

Strip H+ subject reductions into a forward expansion path and major type
conversions into common reducts, retaining recursively typed argument codes.
Finite neutral-head shortening then uses original native normalization only
as its external well-founded measure. Exact head postponement preserves the
requested annotated product; confluence to some other product is insufficient.
Structural H+ type correctness uses the resulting actual product exposure.

Do not infer deduction from these results: its application case must abstract
generated classifier/family derivations. Partial neutral heads make a naive
lambda-prefix shortcut circular, while S duplication defeats ordinary
proof-tree size/height. Require a sharing-aware measure or proved alternative.

The user explicitly accelerated note cleanup: remove TyExact/LFS detours now,
retain accepted optional Agda code and useful reflection, and preserve distinct
finite-fragment contracts. Finish literal goal4 before the direct low-rank
validity experiment. The PA/MM0 metatheory slice is separate from that
PTS-internal experiment and does not supply its soundness theorem.

## 29 October 2026 — test universe closure before extending CPS coherence

Treat full dependent CPS as a new representation problem with independent
rank, universe, conversion and witness-action obligations. Do not infer
feasibility from finishing coherence, from a closed-instance rank budget,
or from positive dependent CPS results in stronger target theories.

Require an open X:U1 prototype supporting every arrow-chain instantiation,
actual coded application, and substitution compatibility. Then cover products
as terms and atomic/product view compatibility. Coherent stages or coded
closures may change the refuted literal-rank recurrence; their execution and
closure laws must be constructed. Preserve original typing, annotations,
beta-only conversion and every original source rule. Do not silently weaken
the requested semantic CPS result to an untyped syntax transformation.
The research note contains the precise literature comparison and four gates.

## 29 October 2026 — operator equations do not constrain witness actions

A partial filling may specialize all model operations to identity while leaving
coherence proof variables opaque. CoherenceSeparation proves that any composed
context path then preserves beta conversion if every generator does. An
originally typed normal transport at a constant motive supplies a formal
counterexample to completeness of the operator-only path interface.

The production dependent-index fixture exhibits the same residual in extraction:
four generic equation pairs normalize equally under partial filling, but the
fifth remains distinct and law-headed. Keep the distinction between this
extracted producer evidence and the checked generic nonfactorization theorem.
Do not describe it as an impossibility theorem for every finite library.

Next designs must control witness actions (e.g. naturality/constant-motive
laws) or retain provenance and delay index-affecting repairs. Identity
realization alone does not prove closure: further witness laws could themselves
enter indices. Do not add factorization to the source/state contract or impose
source-conversion invariance on constructor-sensitive observations.

## 29 October 2026 — lazy composed plans for nested repairs

Use a composed plan carrying its final judgment, typed root and rank. Install
only the product/universe schemas required by a repair; an eager rank bank
would burden small programs. Existing zero/one-loop cases keep their one-field
paths. Unbounded nesting uses the same two schemas at the result rank. The
recognizer returns its depth and literal factorization together. No source
factorization or identity-fill completeness hypothesis is added.

Expose the accounting change: one or two potential positions per repair,
rather than retaining the old exact equality. Actual fields remain separately
counted, and repeated installed schemas add none. These production changes do
not prove coverage of arbitrary beta bodies or substituted atomic caches.

## 29 October 2026 — compose value transports and reuse a finite bank

Use a path of original-typed normal context transports. Compose transported
values directly, retaining each context's actual motive rank; do not first
build an equality between coherence proofs. Compose normal contexts by neutral
substitution, so arbitrary dependent domains remain normal without lambda
application redexes. General product laws are used at A/B/f directly, with
proved reductions from the operator endpoint to the quoter's normalized casts.
This discharges generic specialization without another fused source shape.

A reusable schema has independent domain/endpoints typing, normality, variable
renaming and identity realization. The common provision/lookup implementation
checks actual declarations and actual erasers. A finite-list installer preserves
availability and adds at most one field per entry; reinstallation adds none.
No bank entry contains a source term, telescope or enumeration budget.
These interfaces are currently building blocks. Path synthesis/coverage for
all source repairs must be constructed, never assumed from recovery alone.
[Incremental evidence](verification/self-interpreter-compositional-coherence-2026-10-29/COMMANDS.md).

## 29 October 2026 — simplify presentation and test a direct code invariant

Do not make optional TyExact or another finite-fragment framework prerequisites
of internal consistency. Current production models do not depend on Exact;
the finite Horn/table/normalization backend is already shared. Consolidate
generic positions/cases through transparent compatibility wrappers if useful,
without identifying raw aliases/overflow with deduplicated typed fibres.

Mark the main note's standalone LFS-target argument and search detours for
removal/reorganization after the consistency proof, retaining the actual
guarded-model/Horn-reflection/decoder results. Their denials currently depend
on external canonicity, so an H_<omega table port is not an independent
internal-soundness argument. No set-theoretic port is prioritized.

For the requested PTS-only route, test raw resource/G proof codes with low
Boolean-checker validity and a separately justified generation driver. This
could keep input/output at the same fixed interface and avoid both literal
functional rank growth and repeated high-to-low proof elimination. Prove
actual checker transport, exact ranks, Boolean generation and iteration;
the rank calculation alone is not success. A raw execution transcript may
provide structural resources only with source/program provenance and coverage
for malformed/rejected inputs too; accepted output, NF and absence of failure
must be derived. Fix the certificate checker before reusing the T^e tag lift.
[Full review](../../theories/CombinatoryLogic-rk/CONSISTENCY-ROUTES.md).

## 29 October 2026 — fuse identity-application coherence into one request

Represent the residual identity application by a whole operator K_r on C_r:
forward-universe after the product cast loop applied to the identity on
D_r, then backward-universe. This includes no particular code or local
source telescope. Independently check both law directions and reuse the
actual declaration/filled eraser with RealizedLawLookup.

Install the fused leaf directly, keeping the existing one-budget alignment
record and all potential-plan/request/width statements. A two-field provision
protocol is unnecessary for this class. The separate composition theorem
shows how a model can construct the fused law: product-loop equality must be
at max 3 (d+1), the actual sort of the equality-valued motive, while universe
coherence is at d. The proof and its motive are normal at neutral component
witnesses. Do not infer this rank increase by cumulativity, or equality of
functions by pointwise extensionality. Systematic specialization from the
generic A/B/f operator field is still a separate obligation.

Recognition constructs a literal factorization in the production recursive
and application paths. The existing universe recognizer and contextual
checker remain the fallback; no source derivation or local state acquires
a factorization premise. Preserve all three full-PTS folds and fidelity.

Repeated single identity applications now reuse one field, including different
codes, a binder-local use and rank one. Keep the nested counterexample as a
live probe: two product loops under one universe cast still allocate 1,1,
with endpoints 1/173. It identifies a missing recursive context factorization,
not impossibility of a finite law library or a failure of source coverage.
[Evidence](verification/self-interpreter-identity-code-coherence-2026-10-29/COMMANDS.md).

## 29 October 2026 — install and reuse whole universe-code laws

Use two independently realized equalities between the whole code-roundtrip
operator on C_r and its identity operator. Neither field mentions the repaired
code or source telescope. Avoid assuming same-level Leibniz symmetry or
function extensionality. Construct the normal motive `lambda o. El_r(o x)`;
the actual filled eraser returns the literal payload.

Derive the global identity realization from the existing local state's
inherited-field equations; do not add a factorization hypothesis to the state
or source derivation. Allocate an empty-telescope leaf through the existing
original-typing checker. Reuse requires both literal indexed declaration
equality and the actual filled two-lambda eraser shape. A correctly typed
arbitrary equality proof alone would not establish literal erasure. Search
returns the actual finite index; Prop completeness only eliminates None.
Delay fresh allocation in a thunk so a hit skips the acceptance computation.
Preserve availability through arbitrary checked prefix extensions and lift
the global witness through local binders.

Install this recognizer after literal equality in both production alignment
callers. Keep `LocalCodeAlignment` and its public exact-budget theorems as the
fallback/reference implementation. Each alignment retains one potential plan
position; a reused law chooses Skip. The existing request/width bounds, all
six original source rules, all three folds and intrinsic fidelity keep their
statements. The numeric/capped route remains unchanged.

This is the first installed generic-law class, not full request factorization.
The repeated nonliteral-conversion probe still allocates a concrete field on
each run. Next derive that repair from product-operator coherence and a normal
typed composition with universe-code coherence, then handle nested contexts
and atomic provenance through substitution. The current alignment result
exposes one budget; any change needed for composing multiple provisions must
retain explicit plan/width accounting. No desired factorization may become a
source premise. Constructor-sensitive observations must remain separate from
semantic equality. [Evidence](verification/self-interpreter-universe-code-coherence-2026-10-29/COMMANDS.md).

## 29 October 2026 — use retained constructor provenance before transport

Reconstruct literal products from their independently typed child views and
literal universes from their model fields. Source sort uniqueness only aligns
the result rank; `retag_code` keeps the raw code unchanged. This avoids a
code-to-term-to-code roundtrip without requiring a new equality law or a
stronger source premise. Install it at `type_of_sort`, which also covers source
context quotation. Preserve other heads through the original terminal repair.

Keep the potential plan position as `request Skip`, preserving all existing
exact plan-length statements. Count active requests and actual width separately.
Prove substitution of the reconstructed constructor under model-preserving
substitutions; do not claim naturality of head-sensitive dispatch, since a
variable can become a sort/product. Retain original typing, normality, literal
recovery, all three folds and intrinsic fidelity.

The new cache counterexample proves non-convertibility of two normal roots
satisfying the same existing certificate. It is not an impossibility theorem
for propositional coherence. Construct atomic-root provenance, including casts
and substitution history, inside quotation. Do not assume the desired
factorization as an input invariant. The two new residual-request probes are
regression targets, not a completeness classification of all future requests.

Next candidate: whole-operator laws in both directions between the identity
on C_r and J_r(c)=term_to_code_r(code_to_term_r(c)). Realize these laws from
the fixed identity model, install them in a rank-indexed prefix, and construct
typed normal uses from the provenance of variable substitution. This candidate
is NOT implemented by the current milestone. Arbitrary conversion still needs
constructed source-reduction factorization. Keep semantic equality separate
from constructor-sensitive observations and literal annotations.

## 29 October 2026 — distinguish goal-4 bridges and prioritize the EA pilot

Treat the literal intro goal as authoritative: `source_hilbert_exact` relates
MM0-rule derivations to a Hilbert derivation relation, not to arbitrary original
typing. Keep goal 4 open until the original-to-catalogue direction and actual
MM0 correspondence artifacts exist. Template inclusion alone still relies on
the external Bunder–Dekkers theorem; formal completeness needs admissibility
or a complete Strong-to-literal rule interpretation.

For goal 5, reuse the real fixed-bound arbitrary-inhabitant refuters and
completed Agda fragments. Prioritize a bounded feasibility pilot of the draft's
resource separation, finite source packets and polynomial whole-G-proof
transport, leading to EA witnessed soundness and the stated transfer. The
stronger direct functional candidate's checked obstruction does not refute
this weaker auxiliary calculus. Keep direct M1/M2 as an alternative.

Preserve typed-equality T^e, predicate-only trace formula, finite-ordinal NAT
and the stipulated J. Current raw untyped equality certificates and proposed
Res/Adm consistency formulas require appropriate bridges; external agreement
does not identify internal sentences. Neither a generic Gödel objection nor
R interpretability alone settles feasibility. The precise gates, primary
reference and completion criteria are in the
[audit/plan](../../theories/CombinatoryLogic-rk/GOALS45-AUDIT.md).
This selects a research plan; it claims no new proof of attainability.

## 29 October 2026 — laws of whole operators before specialization

Use Eq_d(O,L,R) for the complete A/B/f cast-roundtrip operator L and identity
operator R. Its field depends on ranks/model parameters, not source terms or
telescope shapes. It is an additional model law: no inference from arbitrary
pointwise equality or arbitrary product-law evidence is asserted. Construct
its identity witness by beta reduction under the operator binders and fixed
law-value normalization; never normalize the supplied source payload.

Inline the typed syntactic context into the equality motive. This keeps
transport normal with neutral fields and avoids administrative beta redexes.
For varying dependent result types, use the whole type family as the motive;
its dependent telescope domains may mention the operator hole. The required
predicate rank is the telescope product rank, bounded independently of length.
All construction/substitution and literal-erasure equations are checked.

Keep this prototype separate from the current allocator until constructive
factorization is available. The current cache certificates assert original
typing, normality and identity recovery; those facts do not supply the new
operator-use derivation. Application alignment already compares different
presentations of reflexively equal source types. Retain code-generation
provenance as a constructed invariant, preserving original-input coverage.
Current analysis fillings keep the identity base but have not been ported to
a new generic-law signature. Preserve structural observations and intrinsic
fidelity; do not impose source-conversion invariance on syntax observations.
[Evidence and research-note boundary](verification/self-interpreter-operator-coherence-2026-10-29/COMMANDS.md).

## 29 October 2026 — share prepared quotation and local plan execution

Retain a dependent prepared record with the actual realization, state and typed
judgment; construct its filling-normality invariant by the existing plan
normality theorem. Keep original accessors as specifications and prove literal
projection agreement by reflexivity. Prove generic cached contracts, including
projecting the native Type-valued well-formedness witness from the cached state.
All three assemblies prepare once; Boolean packaging now abstracts structural
witnesses during elaboration, with the original constructive entry point.

Move executed prefixes and composed embeddings outside index lambdas. Stage
judgment/view advancement before individual inputs, and bind one mover before
variable lookup. Explicit target arguments prevent hidden repeated execution
in extracted dependent arguments. No record equality axiom or altered source
premise is used. This is local sharing, not memoization across distinct calls.

All source probes now pass; three complete payloads still time out. The first
final-sort preparation remains inside context quotation. Next combine execution
and embedding in one proved result before addressing the separate coherence/
derivation-independence obligations. Full dependent CPS is unchanged.
[Proof, extraction and timing evidence](verification/self-interpreter-shared-quotation-2026-10-29/COMMANDS.md).

## 29 October 2026 — stop normal rounds with raw-input agreement

Keep the shared fixed-round algorithm and its cost model unchanged. Add a
self-interpreter normality guard before each remaining round, and prove exact
agreement for every raw term/fuel using normal reduction identity. Put nf's
first guard outside its budget argument so strict extraction avoids context
scanning on already-normal terms. Typed correctness/completeness are inherited
through raw equality; the acceptance criteria are unchanged.

Construct stopped reduction paths directly in Type. This keeps certificates
executable without endpoint transport through opaque equality proofs. The old
fixed-round trace API remains. No cost theorem for the optimized algorithm is
claimed. Nine source probes and all34 readback probes pass; four60s timeouts
remain, including every final three-mode payload. Profiles support sharing a
computed quotation and executed plans as the next refinement, with literal
projection/endpoint agreement. Small generic coherence and full dependent CPS
are distinct mathematical obligations.
[Evidence](verification/self-interpreter-early-normalization-2026-10-29/COMMANDS.md).

## 29 October 2026 — cofinal bounded normal fragments

Goal3 restricts the actual generated `PTSNormal` carriers, using one cofinal
natural-number grade. Unary payload counts every annotation child, rank,
universe label and finite index; telescope depth plus declaration maxima bounds
contexts. Explicit fields lie below the grade, derived catalogue ranks below
grade+2. Bound witnesses are irrelevant so inclusions and existing closed
whole-value computation remain definitional. Relevant bounds are recovered by
decidable comparison, without unsafe irrelevant projections.

Output grades are prefix maxima over complete finite raw input lists. They
depend only on input grades and cover both subject and dependent classifier;
they do not inspect the particular output to select its grade. This deliberately
coarse construction reuses the direct hereditary algorithm and makes no
efficiency claim. Exact accepted finite ordinals are obtained by checked
deduplication/filtering and the proved generated/checked equivalence, including
empty fibres. Native finite table programs code heterogeneous values; actual
unquotation is separately typed in each represented fibre. This is a family of
fixed-grade programs, not one internally quantified all-grade evaluator.

## 29 October 2026 — separate Boolean decisions from certificates and share selection

Compute `convertibleb` directly from the same bounded normal forms; prove its
equality with the former `join_attempt` Boolean projection on arbitrary raw
inputs. Keep the explicit joining/trace API. Expose raw conversion soundness
so checker proofs need not unfold the computational implementation. Their
inference/acceptance definitions remain unchanged. Bind `extend`'s accepted
list once and reuse it for all record fields; certify the literal projections.
Extraction confirms these optimizations survive erasure. Sharing is local to
one call, with no cache or altered acceptance condition.

Four previously timed-out probes now pass, including explicit conversion and
reducible annotations. Separate profiles make no `join_attempt` calls and put
almost all remaining CPU time in `OpenCanonical.nf`. Next prove normality
shortcuts and early stopping agree with the existing bounded rounds on raw
syntax; preserve explicit trace endpoints and keep cost claims scoped. This
does not establish a general runtime bound or a finite coherence law library.
[Evidence](verification/self-interpreter-shared-checking-2026-10-29/COMMANDS.md).

## 28 October 2026 — omit literal alignment fields and transport terms

Add explicit `Skip` to the existing budget interface. Its accepted list is
empty and its signature/filling/insertion projections are definitionally the
original ones. Select it by original annotated syntax equality after deriving
rank agreement from source conversion and recovery. Reuse the literal term
code; do not equate proof-bearing state records. Unequal codes retain checked
singleton allocation. Keeping the plan shape preserves previous repair bounds;
`active_requests` sharpens them by assigning zero to skipped nodes. Existing
view/cache movement still performs work. All three fillings and intrinsic
fidelity retain their proof bodies and statements.

Bounded extraction shows a large improvement for variable/lambda examples,
but larger source and final-payload probes still time out. Separate profiles
locate repeated checking; `convertibleb` constructs `joining` certificates
before discarding them in extracted execution. Next prove an agreeing Boolean
decision and share accepted requests. This diagnosis does not supply a finite
generic coherence library or a general runtime bound. Preserve the checker,
source rules and fresh assumption/fold/fidelity audits through those changes.
[Evidence](verification/self-interpreter-literal-alignment-2026-10-28/COMMANDS.md).

## 28 October 2026 — expose the actual lawful-handler and cost contracts

Use the actual Strong dependent carriers in PTSNatural, with original six-rule
quotation and displayed four-sort equality/coverage derived from the complete
native interpretation. The finite243 certificate system reflects arbitrary
derivations at well-formed typed scoped endpoints; do not identify unrestricted
native Church functions with those external finite derivations. Native folds
accept arbitrary typed premise inhabitants and explicit ranks. Respectful target
elimination additionally takes a typed motive/method algebra and its equation
beta specification. This is the advertised lawful-handler realization; no
native no-junk, function equality or automatic history-independence claim.

Instantiate the normalizer obstruction with the actual Readout so raw typing
and annotation coherence are derived forward. Keep the independent language
lower bound and deterministic-machine simulation explicit. Its elementary work
bound belongs to the documented encoding/observer and whole-program redex
budget, not just outer type rank. Both interfaces now occur in final743 fresh
acceptance. State the499-module/54,822-line adequacy footprint rather than a
compression claim. [Final evidence](verification/combinatory-relational-core-2026-10-28/README.md).

## 28 October 2026 — select the requested equality, preserve the numeric route

Factor equality-block soundness through an arbitrary finite accepted list in
SelectedEqualityFields. Generalize CheckedEqualityLayers.budget with Requested
scoped candidates; retain Budget and its three numeric projections. Ordinary
request_budget uses the singleton selector. Scope mismatch or failed original
acceptance produces no field. allocate_original derives acceptance from the
existing independent telescope/endpoint evidence; it does not search a complete
catalogue. Each accepted allocation adds exactly one field. numeric_context and
numeric_fill preserve the literal old numeric construction; capped quotation
still uses those projections.

The external ordinary plan now contains requested equations, not just numeric
bounds. This is an explicit interface tradeoff, not a rank-only signature claim.
All existing interpretation and intrinsic-readback theorem statements remain;
the decoder already handles arbitrary contextual equality declarations.
RequestedQuotation proves that every generated six-rule plan uses singleton
requests and bounds its field count by context/program repairs. For the latest
representation those are INTERMEDIATE derivations. This is neither a linear
user-term size bound nor a cost bound for checking, normalization or generated
annotations. Keep literal-alignment elimination, a finite generic law library,
derivation independence and full dependent CPS separate.

Thirty-seven extracted probes pass, including one actual non-leaf lambda
quotation/recovery. Four 60-second timeouts prevent a general execution claim.
Do not infer their cause without a profile. Both UTC and monotonic readings are
retained where they diverge; do not count unexplained gaps as compiler cost.
[Evidence](verification/self-interpreter-requested-coherence-2026-10-28/COMMANDS.md).

## 28 October 2026 — recover fidelity from the existing payload itself

Keep the five-field constructor program and normal quotation unchanged.
Parse the maximal leading lambda telescope; the body's proved neutrality
makes this exact. Its initial k+2 carrier declarations identify the base rank.
Reconstruct later Leibniz witnesses by turning their literal dependent product
spines into reflexivity lambdas, retaining annotations. Prove beta agreement
with the actual normal filling through all equality layers and quotation plans;
do not replay candidate enumeration or consume its stored filling.

Leave the five handlers open. The reconstructed body is beta-convertible to
its constructor program, whose branch heads, annotation children and closed
sort/variable leaves determine the literal source. Prove this grammar stable
under every original beta reduction; confluence then gives intrinsic fidelity
across plans, even for reducible annotated sources. An exact finite successor
search supplies an executable reference decoder with eventual success and
unique results. Fuel bounds path length, not cost; efficiency remains open.

The original representation and internal recovery/size/normal-form laws are
retained. The decoder is external and is not an additional typed fold.
Derivation independence is a converse property and is not inferred. A timed
profile isolated expensive unfolding at the assembled code projection; prove
that projection with generic package witnesses first, then instantiate it.
No checker setting changed. [Evidence](verification/self-interpreter-intrinsic-readback-2026-10-28/COMMANDS.md).

## 28 October 2026 — constructor-sensitive closure analysis

Retain the existing source closure plan, source indices and rank padding.
Decorate its branches with product/lambda/application labels and supply three
separate handlers of the existing branch type. Family plus leaf makes five
abstract fields. The new traversal equals the previous program when these
handlers coincide, so recovery and size reuse their established laws. The
existing open quoter supplies one normal code for all three actual fillings.
No answer or separate raw syntax tag is appended to the code.

Compress normality/root information to three states: nonnormal, normal lambda,
normal nonlambda. A nonnormal child's root is irrelevant. Encode them as the
three projections at U0→U0→U0→U0, of rank1. Both children must be normal;
application additionally requires the function to be normal nonlambda. Source
annotations are inspected, and context-closure lambdas do not set the source
root flag. Normal typed fields, beta computation and the exact original-step
normality iff are proved; no host traversal occurs during the object-language fold.

Construct the context and program derivations directly in Type, reusing the
previous parametric packaging pattern. Preserve all old proof files and APIs.
The stage bound is unchanged. This observer is intentionally sensitive to source
beta redexes; it supplies neither semantic type conversion nor intrinsic fidelity.
Next develop a structural decoder of the actual payload; full dependent CPS and
smaller coherence remain separate obligations. [Evidence](verification/self-interpreter-normal-form-2026-10-28/COMMANDS.md).

## 28 October 2026 — construct contextual quotation witnesses directly

Keep the existing contextual signature, source plan, abstract program and
representation contract. Add independent Type-valued derivation data for those
literal terms. Telescope formation comes structurally from the supplied context;
source derivations supply the pointwise operators and every plan node. Conversion
uses actual finite paths. Numeric and syntax equalities align indices; native
Prop typing is not eliminated to manufacture derivation data.

`ContextualAnalysisAssembly.assemble` constructs the intermediate context and
program evidence and returns the representation itself. Its caller supplies only
independent source context/derivation data. `original_coverage` uses completeness
in Prop solely to connect arbitrary original proofs to that supplied-data API.
The prior Boolean assembler and all existing proofs remain unchanged.

Keep the packaging proof parametric in its intermediate witnesses, then apply
it to the computed witnesses. Rocq -time isolated a slow recovery-typing conversion
when their implementations were transparent; abstract packaging compiles in
17.200s after the previous interrupted build and bounded diagnostic. This is
proof elaboration, not a final-quotation performance result. No checker weakening.

The next normal-form interface should supply the three branch constructors as
an ordinary finite argument or separate handlers. An analysis can carry normality
and a lambda-root flag; application inspects the function root and all branches
inspect both children, including annotations. This remains a design to prove,
separate from intrinsic fidelity and full dependent CPS. [Evidence](verification/self-interpreter-contextual-assembly-2026-10-28/COMMANDS.md).

## 28 October 2026 — explicit operation data for the Church natural model

Keep identity, composition and substitution actions as finite binder-free
constructors in goal1's encoded data. Native operations then build those
constructors and their indexed certificates at one data rank; proof recoding
is homomorphic. Interpret the delayed data externally into the existing
finite-image certificate backend. Goal2 retains its canonical normal data.

A computed-index identity shortcut was checked only as a diagnostic and not
adopted: fusion of its data evaluator with lowering on arbitrary open Church
inhabitants is not beta conversion. No parametricity or no-junk principle is
assumed. The delayed evaluator instead recurses on literal syntax children
under an already evaluated context; no weighted measure or fuel is required.

A semantic equality definition alone does not complete the native quotient
interface. Add finite representation/equality certificates and prove actual
delayed-to-base roundtrips, equation transfer and elimination. The22 checked
point programs do not discharge these remaining adequacy obligations.

## 28 October 2026 — close every child to interpret dependent syntax structurally

Use C_G(t)=lambda G.t and S_G(T)=Pi G.T. A lambda's body closure and its closed
abstraction coincide; a structural interpreter receives the body as an
ordinary child without choosing a source inhabitant. Telescope profiles come
from supplied independent context evidence. Pointwise product/application
operators have original typing, recovery and substitution laws.

Pad closed types to a common rank. The abstract interface has three fields:
F, leaf, and branch : (X→Z)→F X→F Y→F Z. A branch's source recombination map
is a program argument; its children are body/annotation or function/argument.
Application retains the literal source argument for its dependent result index.
Recover uses identity F and applies the map to the first child. Size uses a
constant numeral carrier and computes one plus BOTH counts. Conversion adds
no syntax node. The generic fields store neither source bodies nor answers.

Quote the single abstract program through NormalOpenQuotation, preserving its
contextual coherence under both normal typed fillings. The FINAL signature
includes base/equality fields beyond the three abstract fields. The checked
stage bound is max 2 (1 + source budget); source size is unbounded. The new final
coverage proof still obtains quotation evidence through Prop completeness;
a direct Type-valued assembler is the next obligation. The previous Boolean
assembler is unchanged. Size does not establish intrinsic fidelity, an
annotated normal-form test or full dependent CPS. A finer structural observer
can add a constructor discriminator or separate branch fields; no such extension
is claimed checked here. [Evidence](verification/self-interpreter-contextual-analysis-2026-10-28/COMMANDS.md).

## 28 October 2026 — isolate forced patterns before restructuring the fold

Compiler tracing locates the full native fold's heap failure in normalization
of the S classifier clause's forced pattern, during the second termination pass's recursive-call extraction. The first
no-dot graph check completed; the initial tail-only diagnosis omitted it.
Factor the singleton certificate match at generic basis h from the finite
classifier table, retaining its exact source type child. Do not infer a
termination defect from this resource failure or disable any checker phase.

Native Church proof recoding now shares one algebraic implementation for two
concrete maps; the old program and operations remain definitionally equal.
Head views, finite tag dispatch and CPS dependent packages support internal
operation handlers. Their checked typing/beta laws are distinct from a full
natural-model operation or a no-junk/dependent-projection theorem.

## 28 October 2026 — direct source context view and explicit Church rank shifts

Source Con has only empty, extension and set truncation. Its set-valued view
into Maybe(ΣΓ.Σr.TyΓr) therefore proves extension injectivity and disjointness
directly. Use this for source context/environment alignment and four-sort
Church correspondence; a native context-injectivity premise is unnecessary.

Native Church operations use proved data/proof recoding at explicit fixed
input/output ranks. The new lowering programs act on arbitrary typed native
inhabitants, with constructor beta and indexed proof conversion. An external
certificate transformer is still separate from its internal realization;
neither recoding nor the identity-image data program completes Good→Sub.

## 28 October 2026 — structural analysis assembly and source probing

NormalAnalysisAssembly.assemble now returns the existing representation record
in Type from independent source derivation/context data. Signature/node/program/
bank data builders construct the same abstract program's intermediate witnesses
structurally, including actual finite conversion paths. No source rule or old
proof is changed; Prop completeness is used only at the original-judgment
coverage boundary. Opaque index equalities block plain VM evaluation; standard
extraction erases them. Six extracted intermediate-assembly probes execute;
whole-payload quotation performance is not established.

DependentObservationBoundary proves there is no original term inhabiting
Pi A:U0.A and no inhabitant of A in the context A:U0. Thus the strategy of
choosing a source value to probe every body callback fails, even as an external
choice over all well-formed open types. This is a restricted obstruction, not
a theorem excluding all deeper observers. A fresh-variable probe is typed in
the extended context and commutes exactly with substitution.

The next proposed interface closes EVERY subterm over its full source context:
C_G(t)=lambda G.t and S_G(T)=Pi G.T. A lambda's closed source/body and result
types coincide by the existing closure definitions, so its body analysis can
be an ordinary child at F(S_(G,A)(B)), without a source-value callback. Actual
uniform product/application handlers over telescope profiles, normal fillings,
rank bounds and fold equations remain to be constructed. This candidate is
not an implemented full structural algebra or full dependent CPS. The research
note records both the proof and these remaining design obligations.
[Evidence](verification/self-interpreter-analysis-assembly-2026-10-28/COMMANDS.md).


## 28 October 2026 — introduce product graphs before selecting their values

The singleton product graph required selecting/uniquely identifying generated
catalogue domains and folded codomains. Its direct telescope observer still
produced a nonstructural domain call. Use a truncated dependent image instead:
domain value/member, codomain value/member in the extended context, and native
product equality. Introduction is direct; only the ordinary structural Pi
clauses select and prove uniqueness using their actual source children. This
changes the proof representation, not source equations or native typing rules.

Package the proved product-substitution graph path, selected-value path and
functionality path together. A named opaque wrapper retains the small ordinary
input interface; a reexport alias expanded large dependent proof spines during
specialization. The package is constructed from checked native laws, not supplied
as an adequacy premise. Transport application classifiers through a fixed native
image, avoiding re-evaluation of a synthesized source `apTy`. Inline stored
application fields when a generated local function hides their structural origin.

The complete base interpretation is now accepted by unchanged fresh309:
1809.444s, exit 0, zero warnings, with all 676 project sources checked. The
stronger represented-equality extension also passed unchanged fresh checking
(1779.006s, zero warnings) and is installed. It is a new sound quotient law,
not a conservative extension. Concrete Readout/Operations remain a separate
acceptance step.
[Exact accepted inputs and installation](verification/combinatory-relational-core-2026-10-28/accepted309/frozen-base309.json).

## 28 October 2026 — Church operations are a separate acceptance obligation

The fixed128/135 indexed native Church families encode formation/typing and
all-sort equality certificates with actual constructors and dependent
elimination. Their external source-to-certificate maps do not implement
natural-model identity, composition, substitution action, Pi, El or application
inside PTS-rk. Construct those native programs on arbitrary permitted input
inhabitants before declaring goal1's Church realization complete. Preserve the
indexed setoid interface and explicit ranks; no closed existential-carrier
projection, native Church-function equality or no-junk theorem is inferred.

## 28 October 2026 — intrinsic Church certificates remain explicit

Native Tree/67-rule equality proofs plus relational Strong path transfer do
not alone encode the four intrinsic sorts. Add independent finite expansion,
original-six-rule typing and context/substitution certificates over the existing
binder-free carriers; no Native.Typ/checker premise belongs in that grammar.
Lambda/product shapes are proof-side expansion witnesses only. Source/certificate
maps and actual ranked Church formation, constructors and elimination remain
required. This preserves goal1's original acceptance contract.

Finite source-fold membership records hide repeated proof unfolding while
retaining their exact predicates. Reordering generic beta certificate bodies
inside the same mutual block is only an elaboration strategy; complete
constraint/coverage/termination acceptance still decides soundness.

## 27 October 2026 — classifier graphs and exact fixed-evaluator interface

Original Typ quotation retains Graph witnesses for BOTH subject and literal
native classifier. A Pi classifier graph exposes its actual source domain/body;
no source Pi cancellation or recursion on synthesized regularity is required.
Context lookup and ordinary constructor clauses are checked; conversion and
same-index/rank alignment still need faithful native readout.

The fixed-evaluator obstruction is for an explicitly specified compilation
interface: exact proof-free Surface.close input, faithful fixed Tree encoding
of the principal canonical output, and one fixed original typed program. Its
work and elementary bounds are proved. The external language lower bound and
literal pipeline machine simulation remain ordinary named parameters. Deriving
this interface from a representation of normal-model operations still requires
admissibility/raw soundness of compiled input; do not erase that dependency.

## 27 October 2026 — equivalent S-classifier child accepted

StrongCombinatory S now follows the existing K/P singleton-classifier pattern.
S-guarded supplies the singleton automatically; its old classifier/beta interface
is preserved. Existing endpoint guard independence replaces four computational
refl comparisons; generic closed-head distribution handles S reindexing.
All eight replacements and all importers passed the default safe aggregate508.
This is distinct from the still-held additional independent Eq-lift law, for
which conservativity and actual native interpretation have not been established.

## 26 October 2026 — rank-stable Church equation interface

Use a setoid Church realization at externally fixed carrier/motive/law ranks:
source equations produce native equality between the results of each explicitly
supplied lawful handler. They do not assert Leibniz or beta equality between
Church-function inhabitants, parametricity, function extensionality, global
no-junk or induction over every native inhabitant. Finite indexed Eq/Image
Church proof families and their actual typed method telescopes remain required,
as does equivalence to the principal intrinsic source.

Represent result equality by a Church pair of forward/backward Eq_k proofs.
Symmetry swaps them; composition and congruence retain k independently of
source proof depth. A one-direction primitive law at equality-rank(a,k) can
be lowered forward and reversed once using the checked ranked symmetry rule.
The pair has actual original formation/typing/elimination/forward beta laws;
no eta is added. This replaces proof-depth rank escalation without weakening
the equation/elimination obligation. See install495 and its frozen sources.

## 26 October 2026 — actual encoding length; smaller original-source bridge

The concrete non-normalizing Church encoder uses the established SKSource and
its proof-free View. Ground literals are excluded by Pure; binder annotations,
computed simple types and every four-child output annotation are retained.
A finite-alphabet prefix serializer gives unary payload length, including
catalogue finite exposure indices. The checked bound is elementary in original
input nodes; this is not a measured machine runtime theorem or raw compiled
native typing proof. The whole-program redex-bound/cost premises remain explicit.

Goal1 source completeness now targets interpretation of ORIGINAL annotated
syntax using total quotient abstraction/type codes. Its graph has actual
substitution and guarded beta preservation, but total Typ quotation needs
constructor-aligned native classifier descriptions and typed conversion
coherence. This avoids assuming source Pi cancellation and is smaller than
preserving source displays through all four-child hereditary metadata repair.
The previous displayed-source prototype is retained as scratch. The Church
realization remains a separate native setoid/handler telescope with actual
Leibniz law terms and explicit predicate ranks; external Agda model paths do
not turn into internal equality proofs automatically.

## 26 October 2026 — public generated normal interface and finite path endpoints

PTSNormal now exposes independent generated carriers; original semantic laws
are transported through data-preserving equivalences. Whole inferred-value
composition uses subject uniqueness, avoiding expensive dependent path casts;
equality decision maps the established decision instead of dependent matching.
A polymorphic two-binder public computation checks whole values and decoded
types by refl. This is not an economy claim based on short wrappers: the
runtime membership graph and full semantic dependency graph are distinct.

Finite beta primitives now store their actual two term endpoints, constrained
by singleton certificates to the old expressions; old wrappers and their
computed classifier laws are retained and compared. This changes neither the
equation set nor source premises to native ones. It allows native recursion on
actual children, resolving I1/K/I7 boundary elaboration. Full interpretation
remains incomplete. The cost obstruction still requires concrete elementary
source encoding, literal payload accounting and a uniform whole-program rank
bound; native quotation, which normalizes, is not an elementary input encoder.

## 26 October 2026 — generated normal membership independent of original typing

The normal carrier now uses mutually generated Good/Form/Has over literal
binder-free canonical codes. Source constructors mention only those judgments,
pure hereditary operations and literal code equality. Independent SNOC
substitution validity checks the tail before its dependent last image. Native
soundness and structural-quotation completeness prove equivalence to the
previous checked carriers; they are not constructor premises. Irrelevant source
certificates preserve generic whole-record definitional round trips. Reuse of
checked algebra laws is justified by that equivalence and does not change
relevant computations. This is not an economy claim about the full dependency
footprint, nor completion of the separate strong-source Church realization.

## 26 October 2026 — explicit finite endpoints preserve structural source recursion

Primitive finite decoding paths now carry their actual subject and RHS type
as children, with singleton certificates fixing BOTH to the existing literal
finite expressions. K/P primitive atoms likewise carry their exact classifier
child. The old public decoder/atom signatures and computed classifiers remain;
exact-endpoint and primitive/derived agreement lemmas are checked. No arbitrary
law premise, new equation or original typing rule is introduced. This exposes
structural recursion to Agda; the weak reference source remains unchanged.

The total representability graph proves mere existence of raw source frames
and trees for every quotient point/path. Unique quotient values can then be
extracted to obtain total abstraction and type quotation while their raw
representatives remain truncated. This supplies source operations, not native
soundness: source guards still require the independent native quotient fold.

Public canonical equality can compare subject codes alone: original normal
uniqueness reconstructs the entire classifier/rank. Quotation/readback is a
whole-value retraction; direct evaluation and original quotation agree through
their independently proved forward witnesses. Do not reverse beta reduction
to infer typing of expanded canonical annotations. That exact-code coherence
obligation remains separate from original typing of the normal readback.

## 26 October 2026 — one canonical result interface and ranked equality

The pure binder-free traversal chooses all inferred data before evidence is
transported onto it. Its public Value retains rank, checked type and checked
term; irrelevant check-success fields make open whole-value history equality
refl. Original annotated quotation shares this interface and proves beta iff
whole-value equality in any original well-formed context. It is an adequacy
map, separate from the direct evaluator.

Native Leibniz equality uses predicates A→U_k and actual original annotated
terms for reflexivity, transport and transitivity. Predicative symmetry consumes
an equality whose predicate level can contain the output equality; same-level
symmetry, cumulativity and equality reflection are not assumed. Reflexivity
transport/symmetry have literal original beta reductions. For the QIIRT Church
interface, equality-law arguments must be used by encoded transports: merely
passing proof arguments cannot make a neutral algebra's quotient laws become
native beta. These helpers are not yet a Church realization of the full source.

## 26 October 2026 — quote one abstract analysis program as an open source

NormalAnalysis now establishes full-PTS same-code recovery and an eliminable
Boolean abstraction test. Generic fields take actual source types/arguments;
analysis never determines a dependent fiber. All result families have the common
padded rank S j. Products as terms get a handler; conversion retains the
unchanged subject's traversal. The finite bank is rank-indexed, with both actual
normal typed fillings and no source-body/answer fields.

Reuse the existing FULL quoter on this one interpretation-independent OPEN
program. NormalOpenQuotation represents its context as well as its term; any
original typed source substitution lifts to the normal target context and
preserves normal filling values. Analysis parameters are LOCAL source variables.
The existing global base/equality fields stay fixed, and their contextual
witnesses already quantify over those variables. This avoids implementing a
second allocator or assuming recovery-only equations hold under observation.
No old quoter, original typing rule, annotation or conversion rule is changed.

NormalAnalysis.full_pts is a Prop coverage theorem with constructed representation
witnesses, original typing, normal fields/code and both beta equations. Its
closed actual_algebra/shared_fold uses the existing Algebra.fold. Intermediate
context/derivation witnesses come from existing completeness in Prop; a direct
Type-valued assembler remains an implementation improvement, not a premise of
the coverage theorem. Intrinsic fidelity, size/normal-form body traversal, a
smaller coherence library and full dependent CPS remain separate obligations.
[Source and acceptance evidence](verification/self-interpreter-normal-analysis-2026-10-26/COMMANDS.md).

## 26 October 2026 — expose finite application certificates by arity

Strong Spine now wraps an arity-recursive Unit/Sigma telescope in an inductive
record. Fixed saturation exposes its final application through projections,
including arbitrary certificates; the original done/step API remains. An
actual inverse equivalence with the previous inductive certificates preserves
run both ways. No term constructor, equation, native typing rule or eta is added;
weak Combinatory is byte-identical. KType local aliases use equivalent let form.
Proof-only mapSpine/retargetSpine operations are opaque to prevent expanding
certificate transport in every compiler comparison. All80 source importers
check with the exact new signature. Frozen spines16 records the failed tuple-
only inference and heap diagnostics, scope-only import adjustments and checks.

Original-term quotation separately recurses on annotated source TERMS, carrying
original Typ as a parameter. Context-last-change permits recursion under a
normalized domain without recurring on a synthesized typing derivation.
Canonical product exposure comes from original beta plus normal readback.
This constructs original-source adequacy witnesses; it does not replace the
independent binder-free executor with a native normalizer. Original contexts
map to actual checked contexts by a proved typed identity.

## 26 October 2026 — retain data and irrelevant deterministic-check success

For canonical Con/Ty/Tm, store the pure telescope/code and an irrelevant
success witness for the existing complete deterministic checker. Recover
relevant original Typ and metadata by inspecting the check result; the
irrelevant witness only rules out failure. Constructor-pattern access works
under --safe; do not enable unsafe irrelevant projections. This makes whole
record proof-history equality refl even at open inputs, while retaining the
original typing relation and all annotations. Native checking is proof-side;
normal-operation data comes from direct hereditary code. General substitutions
use the same carrier design and a rank budget computed from the source telescope.
The earlier full certificate backend remains shared implementation support.

## 26 October 2026 — type-indexed analysis and coherence checked in both fillings

The first source-plus-analysis instance does not need a term-value index in D:
a family over the source type suffices for padded recovery and a constant
eliminable Boolean carrier. SourceAnalysisFold validates those operations for
every FullSource derivation, including products as terms and unrestricted
original type conversion. Dependent application keeps the original argument
in its fiber. Root analysis may ignore a body callback; it does not acquire a
fresh inhabitant for general binder traversal.

Do not identify this externally specialized, reducible compiler with a shared
normal quotation. The latter must replace literal source indices by normal base
quotes and provide both actual constructor fillings. The research note states
this distinction in its abstract and new feasibility section.

Do not extend a recovery-only equality enumeration over analysis fields and
assume its equations transfer. SourceAnalysisCoherence gives an originally typed
normal Boolean counterexample. Its new paired realization/extend_equality checks
both fillings and constructs normal witnesses for one shared contextual field.
Base-only endpoints whose inherited fillings agree have the same checks. Prefer
that discipline for source coherence, with high motive ranks for analysis
transport. The new quoter must still prove all requested alignments admissible;
checking both does not itself establish their existence. No stronger conversion,
new axioms or alternative original typing relation.
[Source, checks and precise limits](verification/self-interpreter-source-analysis-2026-10-26/COMMANDS.md).

## 26 October 2026 — common target ranks and analysis over a source model

InterpretationRanks extends the preceding obstruction to ANY common typed
telescope program and its actual Algebra.fold fillings. Typed substitution
fixes the result-type formation rank; original type stability covers outputs
up to beta conversion. A new signature alone cannot combine direct literal
recovery with a higher-rank alternative. Explicit final recovery maps must
be part of the design. Actual normal recovering/constant-data families now
share kind U_a -> U_(j+1) by exact padding, with typed beta recovery.
These families are not a constructor algebra or a full-source quotation.

The research note compares staged semantic views, a source interpretation
with independently computed analysis, typed structural code and an extended
CPS target. Prefer the second as the next full-source experiment: generate
base values for dependent indices and analysis through the same constructor
payload, then prove recovery and an eliminable abstraction test for all six
original rules. The analysis must not determine dependent indices or be
forced to respect beta equality of different source subjects. No paired raw
syntax tag, whole-program answer field or new typing/conversion rule.

This is a design recommendation, not a constructed observer. A root test
may ignore lambda bodies; size/normal-form tests require real open-context
and fresh-variable support, since an arbitrary source inhabitant cannot be
assumed. Full recursive CPS still needs coherent universes and conversion
across type shapes. A finite stage for one application does not support all
future universe instantiations. Primary-source comparison confirms that the
Bowman et al. target uses additional rules unavailable here.
[Checked constraints, design comparison and evidence](verification/self-interpreter-design-space-2026-10-26/COMMANDS.md).

## 26 October 2026 — change the full-source interface before adding CPS fields

The current decoder has codomain U_s for the original source result-type
formation rank s. Its typed substitution therefore keeps that rank for every
actual algebra filling. Original type stability and sort uniqueness extend
the restriction to all beta-equivalent outputs. FullAlgebraBoundary proves
the obstruction generally, then excludes both modes of the retained-index
compiler and uniform positive-rank data observers. This is not a failed
choice of handlers or an insufficient quotation budget.

Do not continue trying to fill the unchanged full-source interface with
these computations. A redesigned representation must account separately for
target ranks and any padding/recovery maps, and establish full source
universe/substitution/conversion laws for the same new code under both
interpretations. Rank-preserving alternatives and explicit postprocessing
are not ruled out. The existing positive fragment results remain valid;
they do not constitute the requested full-PTS capability.
[Checked statements and evidence](verification/self-interpreter-full-algebra-boundary-2026-10-26/COMMANDS.md).

## 26 October 2026 — retain source arguments in recursive dependent CPS

A translated dependent function takes x:|A| and cx:C(A) separately, returning
C(B[x]). Its body is recursively compiled; application sequences the compiled
function and passes both arguments. Keeping the literal source index avoids
requiring an arbitrary CPS roundtrip inside neutral families. It introduces
no eta, target conversion axiom or changed source rule. Original contexts
are doubled constructively; the final compiler typing theorem consumes only
independent source derivations and their source well-formedness.

Explicit atomic/product shapes keep substitution and target ranks structural.
Atomic leaves remain atomic after substitution, even if a product is exposed.
Source beta conversion at atomic leaves and structural product congruence
induce proved target conversion; shape-changing conversion is not admitted
through a target-compatibility premise. This yields recursive dependent
computation before the unresolved normal same-code quotation/algebra bridge.
Type-producing products and full source coverage/contextual simulation remain
open. The earlier full-source literal source-view bridge is preserved and
does not supply those missing CPS laws. [Fresh evidence](verification/self-interpreter-recursive-dependent-cps-2026-10-26/COMMANDS.md).

Version archives now store Dune files as dune.snapshot. Four byte-identical
renames in the preceding dependent-binder archive repair duplicate live
theory discovery; its frozen proof acceptance is unaffected.

## 26 October 2026 — one contextual source with native Pi-sub/application

The new parameterized contextual fold replaces the previous fragment in the
public ContextualGraphInterpretation/Examples modules. Its source now includes
literal Pi-sub and guarded application. The native recCon/recTy/recTm/recSub/
recRanked, type-preservation and substitution-preservation names, plus Source/S,
remain available through the thin public interface. Internal target-parameter
utilities move to NominalContextualApplication.ModelInterpret(model), its
Graph(composition).WithApplication(application), and the regressions' ForModel.
All old point and path computation observations remain checked, alongside
nonidentity Pi-sub and native application/classifier reflexivity examples.
No in-repository client other than Everything/Examples used the old helpers.

This retains one contextual Source rather than separate product/application
variants. It remains an independent fragment, not the full Combinatory C
interpretation; app-sub, atoms and their logical equations are still open.
The note's existing excerpt IDs now extract the actual raw preservation proof
and source beta-snd from their new files. Existing proof links remain via the
public interface. Frozen provenance: install217/contextual manifest and the
native S bundle; post-install aggregate checking covers the two interfaces.

## 26 October 2026 — native code laws through general action/image laws

The literal native model and application instance are proved independently
of source interpretation. Direct specialization of weakening/lifting code
proofs repeatedly exceeded bounded30/60s checks, even with explicit indices;
these failures are retained. The accepted replacement proves normal-code
renaming from arbitrary-input native reindexing soundness, and derives
literal lifted variable images from ordinary composition/pairing images.
All native action/image instances are proved from the existing original
native algebra. CodeLaws construction checks generically; its native instance
checks1.763s (scratch84). No model law or S classifier is assumed.

This separates proofs from expensive normalization of specialized native
operations during elaboration. It does not change terms, rank rules, target
typing, guards, conversion, resource limits or the theorem contracts. The
seven-guard generic S comparison is already proved; its actual specialization
and native atom-typing wrapper are the next step. See s-classifier-diagnostics
for exact versions, commands, rejected opaque-local annotations and timeouts.

## 2026-10-26 — source-view retractions for general dependent binders

Extend whole-carrier padding recursively through original dependent contexts.
The lowering/raising substitutions are pure syntax; source validity proves
their original typing. Their source-side composite beta-reduces every term
and annotation literally, yielding substitution, stage-change and conversion
laws without identifying arbitrary target computations by eta.

Generate each binder and its fiber together from independent FullSource
evidence. SourceBinderQuotation builds executable derivation data, then
reuses the existing normal quoter and actual identity Algebra.fold; reopening
and context recovery reach the exact source contractum and original type.
This discharges the literal source-view bridge, not recursive nonidentity
body interpretation. Inner constructors keep their source meaning, and the
old plan-dependent coherence interface remains. A shared dependent CPS
filling must still relate its computation carriers to these source-view laws;
the existing neutral-family and universe-rank obstructions remain applicable.
Fresh acceptance: [dependent-binder evidence](verification/self-interpreter-dependent-binders-2026-10-26/COMMANDS.md).

## 2026-10-26 — strong equality and nominal-carrier experiment

Define dependent runtime equality independently by saturated computation,
literal-image ξ, product-term congruence and replacement. Its native beta
soundness is unconditional; structural readback reflection plus confluence
proves completeness on the already-Strong carrier. The product rule compares
actual universe terms, not only El results. A separate theorem excludes
identifying any image with a variable. Full QIIRT paths and normalization into
the carrier remain obligations.

Native S-classifier and contextual Pi-sub experiments expose expensive
specialization of transparent native carrier aliases. A generic application
checks in1.817s; the same operation in the concrete template context times
out at60s, even with independent function/argument variables. Thin nominal
Con/Ty/Tm records with transparent projections make that concrete-context
probe pass in1.714s. A shared wrapper model is being tested in scratch, with
original native data/typing and transparent code projections. This is not yet
accepted as the full interpreter or a changed object calculus. See the
programme's s-classifier-diagnostics for exact candidate hashes/limits.

The nominal wrapper experiment alone does not prevent specialization of
native substitution inside dependent field types: a minimal lifting/code-law
record exhausts the unchanged3GiB limit. Pass an ordinary Model record to the
finite S template so its operations stay opaque during checking; keep original
native carriers and prove separate ordinary application/code-law instances.
This version checks all seven guards and exact whole-type agreement with the
original SType in2.996s (scratch check58). No source typing/interpretation
preservation or target-S premise appears in those interfaces. The native
instances remain obligations; this is not yet a live native S theorem.

## 2026-10-26 — recursive bodies through rank-raising computation families

Use F_a:U_a->U_(a+2), with value-arrow rank max(a+3,b+2), to construct
one normal quotation shared by padded Direct and fixed-answer-U0 CBN.
Independent Church-STLC derivations drive body/annotation recursion; actual
family and lambda/application fields are originally typed. A structural
target-rank budget fixes the finite telescope independently of source size.
All Church numerals use budget6 and109fields. Specialization reduces to
an explicit interpreter; CPS agrees exactly with PHOASCPS2.translate.
Reuse Algebra.fold and retain both target replacement and supplied-observer
source beta. No arbitrary CPS retraction or eta is used.

This is a recursive simply typed capability milestone, not completion of
the dependent occurrence/stage-plan programme. Ground O:U0 is an ordinary
algebra parameter. Source universe-binder quotation, neutral-family fiber
transport and general conversion remain open. The new codes do not inherit
old PHOAS intrinsic fidelity or translate_long's contextual simulation;
the existing full-source strong unquoter is preserved. Evidence:
verification/self-interpreter-recursive-bodies-2026-10-26/COMMANDS.md.

## 2026-10-26 — compact Hilbert basis and contextual decoding

Derive P4/P5/K12/K14 using independent Hilbert K/P application and subject
reduction; retain the 65-shape/55-rule sources as reference interfaces. The
61-shape/52-rule view has the same Hilbert judgments, but fewer PAx judgments.
Generate its MM0 specification from the reference and supply actual universal
MM1 derivations; do not maintain a duplicate specification or claim minimality.

Interpret literal contextual comprehension and decoding paths with ordinary
native laws. For pairing and reindexed decoding, extract guards from semantic
classifier membership, avoiding recursive calls on synthesized source terms.
Keep DecodeGraph opaque with membership/singleton/functionality lemmas while
leaving the native M.El value explicit. This fixes eager unfolding and retains
checked structural recursion. Reuse the partial K spine through KPrefix/Finish
without changing the existing KInstance API.

Canonical native witness reconstruction makes affirmative decision branches
ignore input proof history; it is not the direct binder-free normalizer.
Dependent spine exposure and ten annotation programs likewise remain components.
The retained I6/I7 schemes resolve a concrete self-dependent SKP quotation call;
this is evidence for considering the finite Hilbert basis as source atoms, not
an impossibility claim about SKP. An enriched source with recursive type-family
code children is still experimental: generated-spine reannotation and full
original-source completeness must be proved. The intended Church interface is
rank-indexed folds into quotient-respecting algebras; no dependent-induction
or unbounded internal evaluator claim is added.

Evidence: [Hilbert](verification/hilbert-compact-2026-10-26/COMMANDS.md),
[Agda and note](verification/combinatory-goals12-2026-10-26/COMMANDS.md).

## 2026-10-26 — literal contextual term composition

Extend the existing TermAction with ordinary target term composition,
parameterized by the same compose operation as TypeAction. The native instance
uses the independently proved M.tm-comp. Keep the source tm-comp unguarded,
with exactly the full signature's ty-comp classifier equation. Interpret its
carried classifier by displayed-image composition; derive coherence pointwise
from the child's coherence and membership by proposition-valued path lifting.
No recursive call interprets a synthesized classifier and no interpreter
preservation theorem is a field. Generic term action still need not equal
native substitution; the actual native instance does.

Four new reflexivity assertions check the literal source classifier equation,
interpretation to the checked native-law adapter, and nested/composed
nonidentity substitution codes. This is progress toward introduction goal 1;
Church realization, direct binder-free normalization and full-source adequacy
remain separate obligations. Evidence: verification/combinatory-tm-comp-2026-10-26/COMMANDS.md.

## 2026-10-26 — bounded Agda feedback and deduplicated evidence

Use one persistent isolated safe-check cache per worker, a bounded actively
polled run and one source/driver snapshot per content version. Keep the fresh
acceptance driver unchanged and run it after stabilization. Do not conflate
wall-clock gaps with compiler time: record launch/completion, monotonic
duration and result retrieval separately. The preceding 4h39m11s gap has no
established cause; no host fix is claimed. See combinatory-latency-2026-10-26.
No proof/PDF edits are needed for this tooling change. After repeated resource
failures isolate/profile the interface; keep handoffs concise and linked.

## 2026-10-26 — qualify dependencies instead of reexporting module graphs

Rocq timings isolated the outer interpretation's cost: imports29.571s,
helper aliases65.375s, module closing15.153s, other commands0.090s.
Use qualified dependency paths in the six new outer-identity modules rather
than nested exported Module aliases. Mechanical equivalence preserves all261
definitions/theorems and tactics; only52 helper-module reexports are removed,
after checking for repository callers. Pinned Rocq rejects Local Module;
it is not a solution. Existing earlier modules and all checking flags stay put.

Separate incremental feedback from fresh acceptance; reuse Dune's dependency
cache during editing, not cached assumption reports as acceptance. Keep compact
evidence and actively retrieve command completion. Measured compiler/kernel
speedup is4.15x; the historical multi-hour scheduling/retrieval gaps have no
established cause. No model settings or Air infrastructure were changed.
This reduction of duplicate work follows the official
[latency guidance](https://developers.openai.com/api/docs/guides/latency-optimization);
that guidance is not evidence explaining the historical execution gaps.

## 2026-10-26 — compute the carried classifier independently

Keep literal unguarded source term identity and universe substitution,
including their exact computed-classifier paths. Compute a ranked native
relation independently from the source term; prove its equality to the source
classifier graph and native membership separately. Relation families form a
set, whereas their membership fibres are propositions. Purely semantic
path-following helpers keep synthesized source endpoints outside the mutual
recursive call graph. This discharges the actual termination obstruction
without changing source guards, assuming preservation or disabling checks.

Abstract ordinary term reindexing alongside type reindexing. TermAction
contains native classifier action, term identity and universe substitution;
its actual instance uses M.subTm, M.type-sub, M.tm-id and L.univ-sub. Omit
the unused generic term/native-agreement field: it forces expensive native
unfolding even in source-free interface probes. The actual native operation
remains literally M.subTm. Generic action need not equal native action;
do not assert that stronger result. Unlike the unused term field, the
existing type/native-agreement field is used and retained. Graph totality,
functionality, source guards and source typing preservation are derived.

The combined 730-line candidate passes ordinary safe checking with all six
new reflexivity regressions; the complete fresh gate is recorded separately
in the current evidence ledger. No new module/import is needed. Independent
reviews confirm exact source signatures and noncircularity. Context eta-pair
probes remain unaccepted elaboration-order failures, not impossibility proofs.
Next extend ordinary term action with its native composition law and use
displayed-image composition for literal source tm-comp. Comprehension and
decoding paths, logical constructors, full S classifier comparison, source
completeness and equality reflection are still separate obligations.

## 2026-10-26 — close the source universe binder through generic constructors

Use one fourteen-field signature: K0/K8/K10, E0/u/E5/E8/E10, and
inner/outer product, abstraction and application triples. The inner carrier
is literally E0(u). Actual decoder beta at u5 proves the field conversions
to K5; no independent carrier equality, whole-example handler or desired
operation law is a premise. Construct both the inner family/identity and
the outer family/body. Inner parameters5/5/6/6 yield stage8; outer0/8/1/9
yield stage10. Both actual fillings use the same normal term/type programs
and Algebra.fold. The identity's original type is El10 of its FOLDED
product, not an independently selected carrier.

Retain the inner application field so the same signature represents both
applications. Compose the CPS observation laws using the explicit point
observer and lower-map continuation adapter; the proved lower(lift f)x
beta restores the point application. Never use outer observer beta as
arbitrary term equality. The resulting two-application observation reduces
to observation of the supplied element, with exact result El5(c). Direct
handler beta is stronger locally, but this is not literal strong recovery
of arbitrary unreduced source syntax or a function-eta law.

SourceOuterIdentity independently types the original closed identity and
its product, instantiation and application. The finite integration pairs
source/target typings and annotated substitution/computation equations;
its concrete chain instances use established source types and stage5 codes.
No relation between arbitrary independently supplied source/target elements
or full source grammar is asserted. Inner and outer source products both
have sortU2; this plan assigns decoded views u8/u10, proved nonconvertible.
That excludes identifying THESE views by beta conversion, not changed
encodings, explicit constructed transport or full dependent CPS generally.

Next acceptance gate: generate programs from independent SOURCE bodies
under an explicit occurrence/stage plan, and prove a reusable universe-
binder/instantiation rule. Couple it to actual typed view transport preserving
the selected dependent fibers under source substitution and conversion,
including neutral families. An already typed target body or another finite
closed example does not discharge this gate. Keep intrinsic fidelity,
recursive quotation and uniform fragment closure as separate obligations.

## 2026-10-26 — abstract reindexing, then realize it natively

The full source type-composition path passes ordinary safe checking when the
type-reindexing OPERATION itself is abstract during generic interpretation.
Composition supplies reindex, its pointwise agreement to M.subTy, and the
ordinary action law through TypeAction. The actual native instance sets
reindex=M.subTy and agreement=refl; F.pullTy-composition supplies the law.
The source remains independent, with the literal nested-to-composite ty-comp
and no additional guard. Displayed-image composition handles its graph;
totality, functionality, guards and exact ranked preservation remain outputs.

Generic type-identity coherence now targets Graph.action-id: native agreement
followed by the existing native identity law. All other old assertions remain
verbatim; three new reflexivity tests cover type-composition coherence and
actual nested/composite codes. Do not conflate this adapter computation with
judgmental equality of arbitrary proof-bearing native records. This solves
type-action composition, not the remaining term/comprehension/decoding paths
or full PTS interpretation. The unchanged complete fresh106-module gate also
passes23:30:04–23:37:40UTC,456s,exit0/zero warnings on25 October2026UTC.

## 2026-10-25 — construct the open source identity in one diagonal algebra

Identify only the input roles L=K and D=E in the nine-field product
signature. The resulting seven fields K/M/E/H/pi/ab/ap construct the
constant family, identity body, product code and application program;
neither a whole-example handler nor its body is an extra field. Both
actual fillings use the same Algebra.fold. The identity's original
typing has the literal decoded FOLDED product code as its classifier.
Keep supplied-observer beta distinct from arbitrary computation retraction,
function eta and literal Direct recovery.

Type the annotated source template independently. Its source substitutions
and the target substitutions are actual TypedSubs; prove their respective
substitution equations for exactly five pieces (type variable, product,
identity, argument, application), including classifiers and decoded types.
These paired finite naturality equations do not define a relation between
arbitrary source values and target computations or a recursive translation.
Ground chain codes still come from the separate closed grammar. The bound
2*k+3<=s is sufficient coverage, not a characterization of all stage-s codes.
Stage5 accommodates the local-rank3/5 instances; products use stage8 and
the fixed views u5/u8 under that plan.

Next close lambda X:U1.lambda x:X.x through generic operations. Define
the abstract inner carrier literally as E0(u), not as an unrelated K with
an assumed equality. Actual u5 decodes to K5, allowing proved conversion
of the inner fields. Outer parameters (a,b,j,k)=(0,8,1,9) suggest stage10.
This construction is proposed, not checked. Both inner and outer source
products have sort U2, while their target classifiers would be u8/u10;
closing the example will therefore not solve general universe coherence.
Existing code-index separation precludes simply identifying these views
by beta conversion. A different encoding or constructed explicit transport
is not ruled out. Full dependent CPS and recursive source quotation remain
open; no impossibility claim follows from this finite milestone.

## 2026-10-25 — substitution actions: checked interfaces, pending integration

Keep the literal source ty-comp, tm-id and univ-sub signatures. In particular,
tm-id has no extra guard; replacing it by a guarded constructor and canonical
alias without proving presentation equivalence is not accepted.

Factor the ordinary type-composition law through a generic TypeAction record
over abstract carriers/operations, instantiated with actual native operations
and F.pullTy-composition. This small interface and its Image helpers check;
it does not assume an interpreter, graph totality or typing preservation.
Full source-path integration is still pending. Separate native point values
from opaque, independently proved hProp witness/functionality adapters, and
share each adapter at both endpoints of any claimed definitional computation.

The tm-id continuation tests carrying a classifier family, its equality to
the literal source classifier graph, and native membership with the child.
That equality is a constructed result, not a premise. This avoids the known
synthetic-classifier recursion in principle, but the candidate has not passed
checking. Retain it as research evidence, not a new public theorem. Timeouts,
live highlighting and stripped process samples do not establish rejection,
acceptance or mathematical impossibility. Current sources override probes.

## 2026-10-25 — one actual nine-field staged dependent algebra

Package the generic whole-carrier handlers, not a closed example. The
signature has K/L/M:U2, decoders E/D/H at local indices a/b/q, a dependent
product-code field pi, and abstraction/application fields between
V(c,F)=Pi x:E(c).D(Fx) and H(pi c F). Keep q independent in the abstract
signature; actual fillings use q=max(j+2,k+1), a+2<=j+1 and b+2<=k+1.
The public function argument is in E(c). Padding is internal to the
product's decoded W; no equality with the old inside-computation padding
is assumed.

Construct actual lambda-wrapped fields and prove their generic/literal
type agreements by decoder beta conversion, with original sorted targets.
Both Direct/CPS fillings are actual TypedSubs. The same normal term/type
programs and Algebra.fold execute app(abs f)x for arbitrary open c/F/f/x.
Original result typing is literally El_b(Fx); computation is only the
supplied-observer forward beta law. No operation law is a filling premise,
and no function eta, arbitrary computation retraction, full-source CPS,
fixed-stage product closure or literal strong identity recovery follows.

Next acceptance gate: compose these generic fields with a universe/type-
variable binder. Use an independently typed SOURCE template, construct
both its term and type programs, and check substitution/classifier coherence
for admissible type substitutions with different generated local ranks.
Target TypedSub alone or a carrier/handler supplied for the whole example
does not pass this gate. Track later-stage products explicitly. Whole-carrier
padding repairs one argument reindexing law; observer beta cannot justify
conversion through an arbitrary dependent family. Recursive source quotation,
the small realized coherence library and intrinsic fidelity remain open.

## 2026-10-25 — factor native composition, retain arbitrary projection guards

Extend the existing contextual source by associativity and second-projection
beta. The primitive beta-snd accepts arbitrary p/q; computed typing follows q.
Derive the usual q from beta-fst and the pairing guard. Share the independently
proved opaque variable-graph helper at both beta endpoints; graph totality,
functionality and exact ranked preservation remain checked recursive outputs.

Parameterize the interpreter over four ordinary Composition fields, then
instantiate them by actual normalized composition and its proved unit/assoc
laws. Keep source syntax outside this module. No interpreter, preservation,
classifier or desired graph-totality result is a field. The public native
specialization retains the existing interface and point computations.

Regression checks use the same generic interface and its actual native instance.
First-projection/type-identity path clauses share opaque adapters of existing
native proofs; refl now targets those adapters, not external unfolding of the
underlying proof objects. The two new beta computations are pointwise in the
interval, avoiding expensive proof-path endpoint comparison without weakening
their computation statement. All eleven previous concrete-code tests remain
verbatim. Compiler timeouts are diagnostics, not mathematical obstructions.

Next add type-action composition in the original orientation. One ordinary
compatibility field is realized by M.ty-comp/F.pullTy-composition; combine
Image.image-compose/image-cong before the mutual interpreter. Totality and
functionality must use actual child witnesses, never recursive interpretation
of synthesized source subTy/comp. This next gate is a design, not yet a theorem.
Contextual decoding, term action and logical constructors remain separate.

## 2026-10-25 — preserve dependent fibers by padding the whole carrier

Do not turn an observer equation into literal fiber conversion. The actual
CPS staged down/up maps have a well-formed open counterexample: both F(x)
and El(F(x)) differ by beta conversion from their roundtrip counterparts.
StagedFamilyBoundary proves this with distinct annotated normal forms,
not only informal eta reasoning. It excludes this particular transport,
not all relations between fibers or all dependent CPS interpretations.

Instead use W=Pi y:Pad_j(A).Pad_k(B(force_j y)) for arbitrary open B.
Original typing and force(embed x)->x give actual dependent lift/lower and
lower(lift f)x->f x. In the existing code-family specialization, A=El_a(c)
and B(x)=El_b(Fx): pad the WHOLE computation carrier, not inside comp.
The domain Pad_j(El_a(c)) is not El_(j+1)(stage c). The local ranks are
max(a+1,b) and max(j+2,k+1), not source-sort interpretations.

Lift these function maps through actual Direct/CPS computations. Exact
pointwise observation with lambda f.h(f x) survives an arbitrary function
computation roundtrip; no function eta or arbitrary beta retraction is
claimed. StagedProductHandlers then constructs product/abstraction/app
operations with literal result El_b(Fx). The conversion to the older
product-computation type is proved. Its observer z:decode_b(Fx)->R differs
from the whole-result-carrier observer h:B x->R in the pointwise theorem.

Next package the GENERIC handlers, not a closed example, into one normal
signature. A candidate extends the three-code/three-decoder/product
interface with abstraction and application fields (nine fields total),
using q=max(j+2,k+1) for its output code rank. Keep all binder domains
explicit; construct both actual TypedSubs and a normal application-of-
abstraction program with same Algebra.fold computation. Do not assume
the handler laws as filling premises. This local integration precedes
recursive source quotation/conversion coherence and intrinsic fidelity.
Fixed-stage product closure and literal strong identity recovery remain
separate obligations.

## 2026-10-25 — stage changed value types and retain explicit observer adapters

The literal-decoder substitution obstruction is not a reason to abandon
staging. For i<=s=j+1, pad the decoded value type using D_j->A and return
that type as a code at K_s. Construct embed/force and typed computation
maps in both modes. Two source-chain instances at literal ranks3/5 now use
one normal represented binder at K5 with actual Direct/CPS fillings.
Keep this target-rank bound separate from a source-rank fragment bound.

State arbitrary map/roundtrip laws as beta observation equations with
explicit continuation adapters. The roundtrip adapter reduces to lambda
v.k v, not k; returned values do reduce forward to k v. Value retraction
does not establish a beta retraction on arbitrary computations. The shared
normal binder and its type are mode-independent; the general body theorem
only substitutes into an already-typed target body. It neither constructs
source translations nor shares arbitrary bodies across modes.

Next test an open dependent family, not another closed instance. The
existing product raises stage s to s+3; a later padding stage is possible,
but dependent fibers still require actual coherence under argument maps.
Observation equations cannot silently identify B(down(up x)) and B(x).
Derive a suitable relation/transport or change the family interface, without
assuming its application/substitution laws. Only then combine the separate
binder/product signatures and attempt recursive source quotation. Retain
original annotations/ranks, and never add eta or cumulativity to close this
gap. Full dependent CPS and literal strong recovery remain distinct goals.

## 2026-10-25 — extend the contextual quotient without assuming its interpreter

Extend the existing generated contextual source, preserving its original
guards and all public endpoints. Substitution terminality, both units,
first-projection beta and type identity now have native interpretation clauses.
For type identity, relate the image graph by the independently proved image
identity law; construct totality/functionality from the actual child type.
Five refl regressions check path computation to the actual native laws.

Keep source hidden context/declaration indices and the final ranked-path
preservation arguments explicit. The older batch timeout simultaneously
removed equations AND supplied these arguments, so it was not isolated
evidence against category laws. Native associativity has the correct source
orientation. Current associativity, arbitrary-guard beta-snd and type-comp
probes were stopped without diagnostics, not mathematically refuted. The
pinned compiler lacks debug tracing. Next isolate adapter checking from
dependent source-boundary checking; a generic semantic interface may contain
ordinary independently realized operations/laws, never graph totality,
preservation, an interpreter or the classifier being sought.

Already-normal native applications may be stored directly from original
typing and a raw normality proof. The NormalApplication helper proves exact
agreement with guarded application, its singleton-substitution classifier
and universe decoding. This does not finish the literal S telescope. Its
concrete specializations timed out even with term producers abstracted; the
checked operation-record-only prefix is evidence, not an active extra module.
No unaccepted S classifier or source quotient candidate remains in the build.

## 2026-10-25 — distinguish closed classifiers from open universe interpretation

Keep the executable closed universe/arrow grammar's two ranks explicit.
SourceProductViews.classifier uses the SUBJECT's local rank, not a universal
interpretation of its source sort. The minimal P:U1 therefore classifies
at E0(u3), while literal code(U1)=u1. Do not call that compositional typing
preservation or treat closed-code replace invariance as open substitution.

The failed fixed-view repair now has an original-typing obstruction, not
just a numeric mismatch. K_i and K_j are beta-convertible exactly when i=j;
in a well-formed context any q:K_j beta-decoding to V:U_p forces j=p.
Even arbitrary recodings cannot preserve the literal semantic type at a
different index. Legal substitutions P_n for X:U1 have semantic ranks2n+3,
excluding a fixed or finite K-index bank with that exact preservation law.
Do not inflate this conclusion into impossibility of all dependent CPS.

Next investigate staged codes with CHANGED decoded value types and actual
value maps. For the first two chain instances, Pad_4(V_P0) and Pad_4(V_P1)
are candidates at common rank5 using existing RankPadding; their common
type-variable binder and substitution/observation laws remain to construct.
Retractions on values do not give beta roundtrips for arbitrary polymorphic
CPS computations: prove equations with explicit adapted continuations,
never assume eta or shuffling. Only after this shared-binder gate extend
product staging/open dependent quotation and same-code term handlers.

## 2026-10-25 — contextual interpretation by relational images

Use a truncated relational image for the type graph of general substitution.
Graph typing of subTm carries the child's witness through a native ranked
Sigma path, rather than calling the interpreter on its synthesized source
type. Pairing guards follow from graph typing and image functionality at
the constructor's actual A/σ/t fields. Context extension selects the
structurally constructed type-graph centre. The mutual block now passes
termination checking; graph totality/functionality and contractible fibres
are proved, not interpreter premises. Exact computed-type preservation is
derived outside the recursive block; type substitution preservation is refl.

Keep this accepted independent contextual source's scope explicit: dependent
contexts, substitution/pairing/projection points, universes/decoding, U-sub
and set truncation. Category/comprehension, type/term action equations and
El-univ/El-sub are not yet integrated. Separate fixed-context quotient proofs
do not silently supply those missing clauses. Broader quotient batches
stalled during elaboration and remain unverified evidence, not mathematical
obstructions. Next isolate one source path and its native graph coherence
at a time; factoring against an independently realized semantic interface
may reduce elaboration cost without assuming an interpreter.

Native-code reflexivity tests must include dependent context declarations,
computed variable types, nonidentity closed substitution and dependent
pairing. They test actual semantic action, but do not replace all-input
preservation or source adequacy. The S support module is named ClassifierCodes,
not SClassifier: only its first guard and reusable literal code laws are
accepted. Full S classifier attempts timed out and are archived separately.

Never edit a shell driver while one of its invocations is waiting for a
compiler. Two redundant/stopped worker runs exposed shell-offset races;
record unknown compiler exits honestly and rerun independent fresh acceptance.
The original aggregate check driver is unchanged.

## 2026-10-25 — answer-polymorphic universe codes and local product indices

Use C_d^a(A):U(a+2) in both modes: exact-rank padding for Direct,
Pi R:U0.(A->R)->R for CPS. Since Ui:U0, K_i=C^0(Ui):U2 has an actual
decoder c Ui (lambda X:Ui.X):Ui. With El_i(c)=C^i(decode_i c), the
constructed u_i=return^0 U0 Ui:K0 satisfies El_0(u_i)->*K_i for every i.
This fixes the fixed-answer identity-callback restriction without any eta,
continuation shuffling, or generic retraction assumption. Observer laws
quantify over answers R:U0; arbitrary A:Ua is not automatically such an answer.

Generic coded products accept c:K_a and B:El_a(c)->K_b, form
V=Pi x:El_a(c).El_b(Bx):U_p, p=max(a+3,b+2), and return V as a K_p code.
The normal rank-pair constructor program lambda c.lambda B.pi c B closes
over seven fields, with both actual originally typed fillings. Its shared
fold is checked. Generic abstraction/application are constructed separately,
with dependent result El_b(Bx) and supplied-answer/continuation beta. Do not
call them a fold of the product signature until those fields are integrated.

Source-index coherence is the next gate: p=max(a+1,b)+2, not the source
product sort. The all-index universe equation does not make the local
constructor a source Pi translation. Test Pi x:U0.U0:U1 together with its
U1 view; construct compatible type-shape views/transport under both fillings.
Do not impose a source-sort-only rank map or assume the desired conversion.
The fixed-answer finite term signature remains a separate checked suite;
the existing strong unquoter and all preceding proof bodies stay unchanged.

## 2026-10-25 — one structural signature, explicit represented universe domain

The finite Direct/CPS suite now uses separate tabs/tapp, abs/app and
dabs/dapp fields. Expand the type redex and dependent identity in the normal
programs themselves; do not put the entire expression into an N field.
Use the literal universe domain H=E(u), with actual annotated identity
casts up:K->H and down:H->K. The dependent identity binds X:H and its
argument has type E(down X). This avoids silently identifying K with E(u)
in the abstract signature. Both concrete fillings derive the needed beta
conversion from the already constructed bottom-universe decoder.

Reclose all five programs over the SAME sixteen-field telescope. Common
normal type programs denote target carriers; D describes this particular
dependent-function shape, not a recursive quotation of the source product.
Keep that distinction explicit when reporting the finite feasibility gate.
The observer must execute the final common fold, not just the handlers or
a shorter-prefix fold. Its open laws and arbitrary original A:U0,a:A
instances are now constructed. CPS application sequences the function
computation at its argument; no generic CPS retraction or eta equality is
used. Direct forcing recovers the source RESULT, not unreduced source syntax.

Next generalize finite type shapes to source-product/higher-universe codes
with a reusable law library. Recursive quotation, intrinsic dependent
fidelity, literal strong identity recovery under the new signature, and a
full-dependent CPS correctness theorem remain distinct unproved targets.
Retain old proof modules unchanged as support/regressions; simplify the
public exposition without deleting their contracts.

## 2026-10-25 — literal semantic laws and hProp decoding coherence

Prove the literal fstS-id lifting/product and opened-P laws at the common
normal-model interface over an independent target declaration/domain first.
Only then specialize to the actual normalized substitution image or decoded
domain. This avoids repeated conversion through large normalizer records
without weakening the conclusion. Native image equality, beta and normal
uniqueness prove the exact laws. P's public instance derives all opened/result
guards from the ordinary domain guard and two arbitrary application
certificates. Lift's equation accepts the ordinary valid pairing guard.
Neither adapter takes its desired equality as a premise.

For source El/univ, equate the hProp decoding and universe graphs by their
actual semantic law; follow that law in structural totalTy. Functionality
gives contractible fibres, and computed typing is derived afterwards.
El-univ-coherence is refl. The independent minimal source still lacks source
contexts, general substitutions and dependent logical constructors.

The next full-recursion experiment should make substitution graphs truncated
relational images: Related(subTy A sigma,C) is the truncation of a semantic B,
Related(A,B), and C=subTy(B,recSub sigma). Choosing recTy A immediately would
reintroduce recursion on synthesized types in graph-type(subTm t sigma).
Use source-recursive graph witnesses and derive uniqueness/guards afterwards.
Context/setCon transports and termination of the entire mutual block remain
unproved; this arrangement is a next test, not an accepted full recursor.

Streamline the manuscript by stating interfaces, results and boundaries once,
instead of repeating a module-by-module chronology. Preserve the entire
introduction and future-work sections byte-for-byte, all existing proof
directives, full MM0 appendix and explicit native/source/encoding boundaries.
The authoritative proof inventory and attempt history remain in README and
evidence ledgers, not in the note's mathematical exposition.

## 2026-10-25 — decode the bottom-universe computation, not its eta expansion

Use fixed answer U0 for the first concrete dependent CPS pilot. Match direct
and CPS exact formation ranks with the existing rank-padding construction:
comp(d,a,A):U(a+2), not cumulativity. Set K=comp(d,0,U0) and
El(c)=comp(d,0,run0(c)); direct run0 is force, CPS run0 applies the U0
identity. This constructs El(return U0) ->* K. Decoding the represented
type-identity application computes on arbitrary open codes even though the
CPS code itself is only eta-expanded. Derive both literal annotated casts
from that beta equation; never add eta or continuation-shuffling conversion.

Keep actual operations, their original-source instances, and same-code
packaging separate. Direct observed tests reduce to the source result a,
not to the unreduced source application. They do not replace the existing
strong unquoter's literal recovery theorem. Finite type-shape indices and
answer U0 are explicit scope limits. A shared annotated-identity program
with N as a constructed type-redex field is a useful intermediate gate, not
full structural quotation of that type-application tree, universe syntax or
dependent abstraction. Do not mark milestone 1 complete until those cases
share the promised type/term quotations and concrete fillings.

## 2026-10-25 — use propositional graphs for identity quotient coherence

For the minimal computed-type quotient signature, take displayed type graphs
in hProp. Derive guarded term truncation from ranked sethood outside the
recursive signature, using explicit interval lambdas as in the literal QIIRT.
Structural totality and separate functionality make each total type fibre
contractible. Extract computed-type preservation afterwards; never recurse
on the synthesized source type or assume interpretation totality as a field.
Erase identity actions, then prove their comparison with actual native
substitution, including coherence of the source identity paths. This settles
identity/truncation paths only: El/univ, contexts, general substitutions and
dependent logical constructors remain separate gates.

At the common model interface, compare literal K/P classifiers with native
ones and retain both rank and type in transported atom fibres. Recover P's
family guard from arbitrary application certificates by semantic product
injectivity, not from the desired beta result. Keep generic congruences over
independent extension declarations opaque where helpful; safe opacity is not
a proof escape. Inferring a concrete instance's type can avoid repeated
normalizer conversion, but this does not itself prove every desired adapter.
Freeze only checked endpoints. The full literal lift/product and opened-P
specializations were not accepted this turn; preserve stopped candidates as
elaboration diagnostics, never as impossibility claims. No prior proof body
or original typing rule changes.

## 2026-10-25 — prioritize same-code capabilities over signature uniformity

Keep the paper about the current construction, not compatibility history.
Explain PHOAS by concrete abstract-carrier binding examples and preserve the
distinction between schematic operation displays and literal quoter output.
Use standard double-arrow heights with an explicit input-size premise;
do not equate fixed-height tetration with variable-top exponentiation.

The next gate is one small dependent signature with independently constructed
identity and CPS fillings. Test type-producing reduction within annotations,
U0:U0 and dependent application before attempting all-source quotation.
Require genuine open-computation CPS equations. Then replace exhaustive
identity-accepted equality allocation with a small realized law library and
derive intrinsic fidelity during the quotation port. Same-code operations
come before rank-only signature uniformity/self-application; demand-driven
allocation and performance work can accompany these milestones. These are
planned obligations, not new mathematical results or assumed algebra fields.

## 2026-10-25 — separate CPS computations from the old dependent decoder

Complete the Church-STLC source compiler first, using explicit generated
lambda expansion and beta simulation instead of adding eta conversion.
Preserve literal source annotations and reconstruct independent derivations
for substitution/reduction; do not claim derivation independence or intrinsic
fidelity for this new compiler. Its ranks depend on type shape, not merely
the source sort.

Keep both genuine dependent local alternatives: CBN families indexed by
computations, and CBV continuations receiving the actual value together with
the dependent result. The latter avoids silently identifying unrelated
fibers, but returning to a prescribed fiber still needs a proved transport.
Neither construction fills the old direct-style Tarski product law. Refine
the signature and quotation coherence rather than claiming arbitrary typed
handlers already form a dependent alternative algebra.

The checked CBN rank law excludes one target value rank per source sort,
not all finer/coded interpretations. A checked normal-form counterexample
excludes definitional continuation shuffling, not propositional equality
with additional constructed evidence. Next test actual universe and
type-producing-term bridges, including U0; they may not be assumed as fields
that simply restate the desired compiler.

For verification, isolate an exact Rocq snapshot when unrelated live Agda
work changes. Never relabel the failed all-language manifest comparison as
passed. Exclude archived Dune configurations from live discovery with a
sibling directory mask, leaving evidence untouched. The old audit wrappers
masked a failed index comparison; retain that failure and use strict FINAL
to distinguish preserved old entries from three newly observed intent-to-add
entries. A successful final comparison cannot stand for earlier failed
checks in the same function. Preserve all raw evidence and report the exact
focused verification scope.

## 2026-10-25 — displayed interpretation before full QIIRT elimination

For the minimal universe/decoding and identity-substitution point signature,
define displayed graph families instead of recursively interpreting the
synthesized source type. Structural graph typing derives decoding guards;
separate totality and functionality then yield computed-type compatibility.
The model interface assumes only operation laws, all instantiated by the
actual native normal model, never the new interpretation theorem. Keep this
positive minimal result distinct from quotient-path elimination and full
dependent context/substitution interpretation. Next test identity/path laws
and displayed-fibre coherence before enlarging the signature.

At the semantic interface, derive Ap from ORIGINAL application typing and
evaluate applicative trees through the existing normalizing operation. Use
normal uniqueness to prove arbitrary-certificate K/S equations; do not
require their result-type equality as a premise. Trees have semantic normal
leaves and hence are not a new binder-free PTS normalizer. P's normalized
opened-family result is checked separately from its exact ElApp adapter.

Singleton-substitution result typing is exact. The accepted lifting module
proves projection-based lift-as-pair and product naturality for arbitrary
valid guards. Literal fstS-id adapters were investigated but not accepted:
slow-elaboration stops are evidence about those formulations, not mathematical
obstructions. Preserve their snapshots and retain the narrower checked theorem.
No old proof body or original typing rule is changed. The combined acceptance
and archived diagnostics are recorded in the model-laws verification ledger.

## 2026-10-24 — stop the direct functional candidate at its checked rank obstruction

The M1/M2 pilot tests semantics before more source-consumer infrastructure.
Its direct reducibility clause has rank max(3,a+1,b); same-rank semantic
fibers and arbitrary product nesting cannot fit one fixed fiber rank.
Literal double-negation is not a repair. This rejects the tested functional
encoding, not every coded, stratified or continuation construction. Source
head invariance and normality-only application closure also fail concretely.

For conversion retain transport of an EXISTING normal reduct, not mere
agreement when both outputs happen to exist. The latter is not transitive.
Bi transport is an equivalence and follows natively from untyped confluence,
without typed/SN conversion intermediates. Its actual PTS algebra laws are
certified at fixed ranks with abstract NF/Down. Opening the result pair
algebra before eliminating input pairs avoids a spurious large-elimination
problem. These laws neither realize concrete NF/Down nor internal strip.
Bi is not unrestricted contextual congruence; keep literal step provenance.

Keep coded single-cut substitution as an explicit alternative, not a claimed
solution. Open the output proof algebra first, capture the substituted
argument derivation, and use raw context-extension data. Application must
construct annotated substitution composition and, when converting the
result type, its desired target's sorting. Original application has no
explicit target-sorting premise. Naive rank20 Replace-in-motive elimination
at12 fails; try higher-source/lower-target levels, equality certificates as
data for the original conversion handler, or joint graphs sharing endpoints.
All remain unconstructed. A stratified one-step proof also needs an honest
iteration/revalidation or whole-history argument for normalization.

At the user's stopping condition, report this precise candidate blocker and
leave M1/M2 open. Do not turn it into general impossibility, alter the original
rules, assume the missing semantics, or expand unrelated helper programmes.
SEMANTIC_PILOT and the roadmap record the actionable next equation/formation
and internal-strip obligations. Verification is in the newest STATE/BUILD.

## 2026-10-24 — put the semantic feasibility gate before more infrastructure

The streamlined direct roadmap has five open milestones: invariant/ranks,
dependent application and conversion pilot, independent source provenance,
all-rule closure plus operational resources, and final uniform BS assembly.
The missing semantic invariant is not hidden inside “uniform construction.”
Current concrete checker semantics certifies computed answers; it does not
by itself prove every Bottom query false. Current Horn Assignment is raw ->
U1, whereas Rule_X is U2. Rank-two refuters and the proposed rank-three N
need a separately justified consumer connection, not implicit cumulativity.

Continue the requested finite-fragment normalization route. Reuse native
normal-model coherence as a blueprint and the existing direct certificate
adequacy/backend. Do not require completion of the broader combinatory
QIIRT, dependent binder-free normalizer, whole-record definitional contract,
Hilbert completeness or MM0 programme. The latest combinatory plan records
a separate safe-recursion gate for its literal QIIRT interpretation.

Relational source witnesses with independent standard coverage can replace
a total internal parser or budget-to-whole-graph compiler. A fused source
fold can replace an explicit All-package. Neither relaxation permits
semantic soundness/rejection or successful normalization in admission.
Prioritize an arbitrary-input application/conversion proof; pursue N or
other local helpers only for a named obligation of that proof. Keep
resource elimination and internal comparison of consistency sentences
separate. Logical viability and exact-rank checks run from the outset.

## 2026-10-24 — independent guarded traces and a negative suffix fold

Add a companion comparison trace, retaining literal operands, Zip witness
and symbolic output. Its atom-left rule additionally takes the right
operand's one-layer View2. This guard has all-raw coverage independently of
typing and comparison outcomes. Pair clauses retain the original indices;
no agreement, acceptance or rejection is a field. Exact trace fiber rank
remains six. A direct rank-three Same fold connects the guarded trace to
the actual comparator. Using bare Trace (rank six) directly as the fold
motive is ill-ranked. Erasure by first opening the bare Trace's own predicate
and handlers may avoid that restriction; it is not ruled out, but is neither
needed nor claimed by this checkpoint.

Strengthen the local leaf refuter with an arbitrary Boolean suffix. Fold
the guarded relation using Unit2 -> IsSort(x) -> IsNotSort(y) ->
Pi k:Bool. Holds(and(b,k)) -> Bottom, at exact motive rank three.
Unit2 is inhabited Top -> Top. Pair/pair uses only the left induction
hypothesis with and(rightOutput,k), by beta associativity under Holds.
Final k=true uses the corresponding Holds-level right-unit law. Thus no
general Boolean canonicity, eta or high-rank Bottom elimination is needed.
The resulting type rank is seven; head invariants remain explicit consumer
inputs, separate from structural admission. Standard compilation is still
external. STATE/EVIDENCE record verification, rather than this design entry.

This does not project an arbitrary right-hand conjunction in the full source
checker. A possible next construction is Can2 of guarded comparison outputs:
open its predicate before eliminating the View2 leaf, then use the same
open-predicate closure pattern for conjunction. Fold the trace into Can2(b)
at rank three. This proposal is not compiled and would not alone establish
outer expression/source coverage, operational sufficiency or the All-package.
Its intended use is negative right-branch propagation: capture
`nq : Holds(q) -> Bottom` outside the elimination and use the rank-two motive
`P(p) = Holds(and(p,q)) -> Bottom`. The true branch uses nq; the false branch
is the identity on Bottom. This is not unrestricted positive projection into
`Holds(q)`, which would require an unjustified higher-rank Bottom elimination.

A weaker next target avoids Can2 altogether. Fold GTrace into
`N(b) := Pi q:Bool. (Holds(q) -> Bottom) -> Holds(and(b,q)) -> Bottom`,
at exact rank three. Open q and its refuter before the atom-leaf View2 fold;
the remaining motive `Holds(and(is_atom(t,y),q)) -> Bottom` has exact rank two.
Matching atoms use the supplied refuter, false tests the identity on Bottom.
Pair/pair uses `IH_left (and(right,q)) (IH_right q nq)`, with the already
proved Holds associativity. No padding or general Boolean case evidence is
needed. Transfer from Same(c,b) uses the rank-one predicate
`s |-> Holds(and(s,q))`, not the ill-ranked predicate N or Can2. These rank
calculations have independent mathematical review but NO compiled term yet;
prefer this weaker target before general Can2. Bare Run admits arbitrary
Boolean leaves and does not supply N: source construction must retain literal
Boolean/guarded-comparison provenance, never insert N itself into admission.

## 2026-10-24 — computational coherence and internal head observations

Use the improved combinatory normal model as a guide to necessary laws,
not as an already internal finite model. Its canonical-context adequacy,
normal product/rank recovery, application coherence and substitution laws
contain native typability and normalization. The abstract saturated S law
does not supply the remaining interpretation or source completeness.

NormalFormCoherence proves the computational projections in original Rocq
syntax, without equality of proof records or abstract QIIRT injectivity.
Original product inversion and sort uniqueness recover both component
codes and ranks, not injectivity of max. The executable bounded application
attempt preserves failure. Success gives normal reduction outputs; neither
totality nor an internal soundness inhabitant is inferred from this native
construction. Conversion, substitution and independent successful budgets
preserve its outputs.

The immediate internal negative consumer needs less than full endpoint
functionality. Construct a head observer and a separate complement by
opening Bool's selector before folding the raw carrier at exact rank zero.
View2 independently eliminates one raw constructor into exact rank-two
motives, with arbitrary pair fields and no recursive or semantic premise.
All raw trees receive admission. Its rank-five-type atom refuter uses only
literal false observations, never higher-rank Bottom elimination.

Fold the existing independent Rename graph into Boolean Same for either
observer. Explicit inhabited rank-eleven padding gives the graph's exact
rank-twelve motive; the full observer type has rank seventeen. The same
interface specializes to Shift, and a separate rank-thirteen-type fold
constructs whole-endpoint View2 from Scope. Retain executable standard
coverage and forward unfolding with the actual graph witness. A small
direct Same-to-Holds specialization keeps this module independent of the
expensive, unrelated comparison-trace constructor dependency.

Do not mistake whole-endpoint Scope for comparison-leaf provenance.
All scoped term constructors are outer raw pairs, so Scope alone already
refutes an atom test on that whole term. The two experimental compositions
with Rename/negative-head evidence were sound but redundant and were
removed before freezing. The reusable results are independent View2 plus
negative-head evidence, and transport of that evidence along Rename/Shift.
Connecting an independent comparison subfield to that endpoint remains
open, as do arbitrary Church Boolean case elimination, relevant replacement
laws, internal source/resource generation and the negative All-package.
Neither full proof-record equality nor a literal QIIRT interpretation is
an unconditional prerequisite for this weaker route.

Evidence: verification/self-consistency-combinatory-bridge-2026-10-24/COMMANDS.md.

### Next guarded comparison consumer — proposed, not kernel-checked

Do not require general Can2 Boolean guards at comparison joins prematurely.
A continuation-strengthened leaf goal is View2(y) -> IsNotSort(y) ->
Pi k:Bool. Holds(and(is_atom TSort y,k)) -> Bottom. Its expected full-type
rank is five, using the existing exact-rank-two view motive. A new companion
Trace may supply View2 at right operands of TSort atom leaves, or uniformly
at all atom leaves; standard quotation can construct these views independently
of acceptance. Existing bare Trace and whole-endpoint Scope do not supply them.

Candidate motive: Unit2 -> IsSort(x) -> IsNotSort(y) -> Pi k:Bool.
Holds(and(b,k)) -> Bottom, with inhabited Unit2 := Top -> Top. The hand
calculation gives exact motive rank three, trace fiber six, consumer type
seven. Pair/pair uses only the left induction hypothesis with continuation
and(rightOutput,k); conjunction associativity and final k=true are needed
only under Holds, by beta conversion, not eta or arbitrary Boolean naturality.
The literal guarded trace constructors themselves align the selected fields;
no full raw equality theorem is proposed. All rank/sufficiency calculations
here remain uncompiled design, separate from the frozen 77 proved endpoints.
This leftmost-head consumer does not extract arbitrary RIGHT conjunctions
in the outer source checker. That use still needs its own prefix evidence
or a different consumer, together with uniform generation/source provenance.

## 2026-10-24 — fold the independent comparison Trace into observation transport

Keep the existing Trace relation and its literal Zip/output indices unchanged.
Instantiate its rank-three predicate with Same(compare(x,y,z),b), using the
three already-proved local cases. The single closed agreement program has
full-type rank seven. Its application theorem needs only the original typed
arguments, not native wf or an object-level evaluator equation. Native wf
is constructed in the closed binder context solely for original subject
reduction when exposing the Trace telescope. This is not resource admission.

Same transports predicates of EXACT rank one. Taking Holds therefore yields
actual acceptance transport and conditional false-output refutation without
eliminating Bottom into higher ranks. Retain the supplied witness in forward
beta laws. Neither comparison agreement nor its negative specialization is
complete Bottom-checker denial or internal raw-pair-to-Zip generation.

Compose original typing rules with named application spines, known typed
handlers, symbolic closed shifts and explicit motive beta reductions. The
agreement module has no whole-value checker calls. Native lambda-shell
factoring for constructor proofs must preserve literal annotated syntax;
proof-time abbreviation of large contexts is not a representation change.
Constructor realization uses the checked expected-type helper: independent
type formation supplies lambda-domain formation by original product inversion,
literal annotation equality is checked, and the terminal body is inferred.
Its soundness conclusion is original Typed; it is not a replacement judgment.
All three families and standard quotation now compile. Optional native-shell
optimizations are retained only as partial scratch evidence, not shipped
results. Explicit closed-shift rewrites make the standard agreement/refuter
integration small without changing any term or premise. Earlier proof bodies
and all proof gates remain unchanged. Exact-baseline isolation preserves
concurrent Agda edits without introducing old-source hash exceptions.

The frozen-ZFC gate covers tracked documentation as well as proof sources.
The source-only snapshot omitted three Markdown files, so retain its failed
wrapper result. A separate source-only finalization reconstructs exactly
those committed documents, verifies unchanged checked inputs, compiled objects,
drivers and proof evidence, and reruns every remaining preservation gate.
Do not relabel that original run successful or weaken the frozen-directory
comparison. Future isolation designs must include all files covered by it.

Evidence: verification/self-consistency-comparison-traces-2026-10-24/COMMANDS.md.

### Next consumer design review — proposed, not proved

Trace agreement preserves Boolean observations for the SAME operands and Zip
witness; it does not identify raw endpoints or relate arbitrary distinct raw
folds. In CheckerSourceGraph.GraphVariable, thread the lookup output directly
into comparison. Neither global lookup functionality nor a total internal Zip
generator is justified as a prerequisite. CheckerHornGraph.correct_model and
FiniteCheckerInterpretation.bottom_claim_sound still give checker truth, not
the negative All package required by GuardedClauseAlgebra's adapters.

A small candidate is an actual leftmost-head observation and the conditional
atom refuter View2(y) -> IsNotSort(y) -> Holds(is_atom TSort y) -> Bottom.
View2 would be an independent one-layer raw constructor eliminator with exact
rank-two motives (29 atoms and pair(a,b), no recursive premise). Its proposed
fiber/type ranks4/5 are HAND calculations, not verified declarations. Each
constructor case would use a literal false head test or false atom comparison;
no arbitrary-rank Bottom elimination is intended. InternalCarrier.Good has
exact-rank-one motives and does not directly supply View2. InternalScope.Scope
has exact-rank-four motives (although its fiber is rank12): a whole-endpoint
Scope-to-View2 fold looks possible, but does not align arbitrary subfields of
another Trace with that scoped endpoint.

The existing Trace atom case leaves y unrestricted; InternalJointTraversal's
analog has the same issue. For a full negative head consumer, a candidate
guarded Trace could carry View2 at atom leaves and independent Can2(p)
Boolean constructor evidence at pair/pair joins. Can2 would justify
Holds(and p q) -> Holds(p) without assuming arbitrary Church-value naturality.
These guards must admit both Boolean answers and have independently proved
standard coverage; they cannot assert rejection or the target invariant.
Their sufficiency, exact ranks and best packaging remain unverified. No
impossibility of a bare-Trace proof has been established.

Separately, InternalRenaming's five literal constructor clauses suggest a
head-observation preservation fold, specialized to contextual Shift. Its
rank12 motive requires exact inhabited padding, not cumulativity. This alone
does not discharge comparison transport. Do not extend head preservation to
arbitrary Replacement: its variable rule permits arbitrary environment images.
These are next-step candidates, not additions to the frozen71-endpoint scope.

## 2026-10-24 — derived S endpoint and semantic logical substitution

Construct the S codomain square in its universal A/B/C/f/g/x telescope,
then construct the six-application spine in an arbitrary source context Γ
under a typed substitution into that telescope. The proof is generic in
the seven already-valid annotation guards; specialize only the completed
construction at SCanonical. This avoids expensive canonical guard unfolding
and concrete-context conversion, without changing any source equation or
using a compiler escape. The final 345-line module checks in 2 seconds
incrementally and 24 seconds with a fresh import closure. The public
applyS-beta assumes only ranks and ordinary telescope arguments, not its
result guard. Its equality is in the full typed fibre, not judgmental beta.

CombinatoryTransport compares explicit dependent annotation paths and maps
finite spines; it does not assume arbitrary source Ap uniqueness. The native
normal model separately proves U/El/Pi/application naturality with arbitrary
valid target guards/certificates and computed ranked outputs. Native lift
is used in Pi-sub; the exact lift-as-pair adapter remains a separate equation.
The source/model distinction and original annotated typing remain unchanged.

Safe recursor probes show that the tested direct and Sigma-bundled schemes
recurse on synthesized source types already with identity substitution and
no quotient constructors. Universe/El-only interpretation and actual context
HIT recursion pass. This is not an impossibility theorem. Next investigate
a displayed interpretation relation with safely proved totality/functionality;
neither its existence nor its path laws may be assumed. Preserve all diagnostic
failures and interruptions, including the unsuccessful canonical unfold and
syntactic-equality optimization tests. Final public sources use standard safe
checking; the existing check driver and earlier proof bodies are unchanged.

Evidence: verification/combinatory-s-integration-2026-10-24/COMMANDS.md.

## 2026-10-24 — genuine clause guards and concrete bounded-arity proof folds

Use the actual rank-four clause carrier and rank-six shared clause list.
ClauseDictionaryInterface adapts the telescope guard at exact element rank
four: Guard/Fill six, All four, elimination type seven. Endpoint membership
in raw support alone is not clause admission; it would admit forged edges.
Native lookup now selects an actual graph entry, with structural independence
from its arity proof and no proof-irrelevance axiom.

Separate zero/one/two-premise handlers avoid dependent position elimination.
All three handlers have rank seven and the positive Church proof family rank
eight. The fact constructor type is eight, not nine; unary/binary constructors
and arbitrary-proof consumption have type rank nine. Retain the exact clause
guard in the constructor and forward fold equation. No Church canonicity,
eta or cumulative embedding is used.

The rule fold is a genuine operation on arbitrary represented clauses. Its
fact case uses One->X(head), with One=Pi R:U0.R->R:U1 and its identity
inhabitant, so all three rule fibers have exact rank two. Supplied All
branches yield semantic handlers through the actual clause eliminator.
The adapters are conditional: they do not manufacture All, and unrestricted
clause lists may contain false facts. Neither the independent guard nor the
positive proof family contains a semantic result.

Standard source coverage is an executable recursive compiler for the
unchanged checker's expressions plus raw/Bottom bridges, not merely examples
or another abstract interface. Admission covers both claimed root answers;
proof generation yields only the computed answer. Original-typing coverage
uses certificate completeness, never external rejection. Syntax injection
extracts the explicit root source, including across different bounds; it is
not injection modulo beta. Literal generated folds reduce forward.

The next substantive work is represented source agreement and actual
negative branches, with independent resource sufficiency. Total deterministic
whole-graph generation remains optional if a relational bridge supplies
internal agreement and standard coverage. A fresh consumer alone cannot
discharge this obligation. One optional concrete next local result is the
existing comparison Trace's arbitrary-witness agreement, using its three
already-proved observation cases and standard quote_zip/symbolic_output
coverage. Its constructors and whole-type rank still need certification;
it would give positive comparison semantics, not Bottom denial. It is not
an unconditional prerequisite if another source bridge supplies those laws.

The first integrated audit correctly stopped on three independently edited
Agda files captured mid-development, before any proof compilation. Preserve
that failed run and its original baseline. Verify the retry in an isolated
source snapshot with a copied Git index; allow only the three explicitly
reviewed Agda hash updates in its successor baseline. Keep all Rocq/Dune,
additive-registration, pristine and recursive kernel gates unchanged. Check
live scoped sources against the verified copy afterward. Concurrent index
additions are observations to retain, not permission to restore user work
or claim byte identity. No new Agda verification, CI weakening, publication
or cleanup follows from this isolation.

## 2026-10-24 — derive logical guards and semantic certificate coherence

Keep source and target claims separate. Canonical K/P instantiation in the
literal QIIRT now derives every application and beta endpoint guard from
ordinary input typing. The dependent S endpoint still needs a two-stage
application naturality square, with explicit transport of dependent product
parameters. Native semantic Ap uniqueness does not prove that source fact.

In the normal target, recover dependent-product component codes by normal
constructor injectivity and recover their hidden ranks by ORIGINAL sorting
uniqueness. Do not infer injectivity of max. This yields proof irrelevance
of arbitrary semantic Ap certificates and hence result/type independence.
Preserve both rank and type in comprehension guards and atom fibres. Derive
pairing naturality for arbitrary admissible guards from the canonical law
and guard independence. Reuse existing native substitution soundness instead
of duplicating it in atom adapters.

The CPP 2026 paper's generic recursor (Section 3.7) explicitly uses a
TERMINATING pragma. It is not a safe implementation to import here. A literal
mutual interpretation and its computed-type coherence must pass termination
checking independently; the verified semantic components do not supply it
automatically. No unsafe pragma, added axiom, source rule or beta/eta change
is authorized. Redundant expensive projection/lift adapter aliases may be
omitted without removing the existing native component laws. No full-model,
Church-encoding or code-economy conclusion follows from these adapters alone.

## 2026-10-24 — native adequacy before a literal QIIRT interpretation

Keep the independent QIIRT and ORIGINAL six-rule native typing distinct.
SCanonical already constructs every S annotation guard; do not duplicate
that proof or count it as a new result. Derive application naturality by
constructing the canonical substituted Ap certificate and its result-type
path from the existing comprehension/type-action equations. This proves
canonical reindexing, not uniqueness of arbitrary application certificates
or admissibility of every logical beta guard.

Realize the exact dependent S/K/P atom types in annotated native syntax,
including the QIIRT's independent second K type and literal rank arithmetic.
Their all-index typing, sorting, normality and saturated forward beta laws
are semantic values, not a mutual recursor on the abstract QIIRT.

Prove context adequacy separately: IR normal contexts have injective native
decoding, decidable equality and sethood, and are isomorphic to normal
well-formed native telescopes. Normalize arbitrary well-formed telescopes
with derived identity substitutions in both directions. Preserve subjects
and exact types, not merely their erasures or a replacement checker relation.

The common normal interface uses the QIIRT substitution direction,
Sub Γ Δ = native SubNF (context Δ) (context Γ). Its computed-type fibre
must remember BOTH rank and type, not only a type-code projection. Decidable
original context checking may recover a well-formedness witness from mere
well-formedness; this is constructive and introduces no Choice principle.
Such an adapter is not itself the requested direct binder-free evaluator,
full natural-model recursor, strict whole-record beta quotient, Church
encoding or code-economy theorem. Keep those acceptance gates separate.

## 2026-10-24 — compute support from represented clauses before negative handlers

Choose a concrete data operation for4b, not another generic consumer. The
actual checker graph has at most two premises per clause. Encode its
nullary/unary/binary clauses over the ORIGINAL rank2 raw carrier, preserving
all endpoints. The clause carrier has rank4, its shared Church list rank6,
and the raw support list rank4. One actual support fold has full-type rank7.
Open the output list algebra before folding the input; never instantiate
the rank0 answer parameter directly at a rank4 list. Keep head-before-
premises order and duplicates, matching GuardedFiniteSupport literally.
Deduplication/index search is unnecessary for this operation.

Canonical correctness is full beta equivalence through an explicit lambda
common reduct, not eta inferred from applications. Faithful atom coding
retains expression operands, complete raw sources and claimed answers;
quotation and clause compilation remain syntax-injective. The premise bound
is proved for all actual clauses; compilation neither truncates nor filters
by whole-source checking. The seeded computed support agrees exactly with
the old finite graph support. Independent generated membership covers every
bounded source in both raw/Bottom modes and either answer, including
malformed sources. Source/budget-to-clause compilation is still external.

RawDictionaryInterface separately certifies exact E:U2 using the same list
helper, without altering the earlier E:U1 library. List/Guard/All/Fill have
rank4, finite elimination type5; specialization to computed support has
type7. Fill and membership depend only on entries and positions. All remains
a separately supplied package: these operations do not manufacture semantic
or rejecting branches. Never turn its existence into resource admission.
The concrete fragment/clause ranks6/4 do not fit UniformHorn's rank1 fields
unchanged. Next develop a rank-correct concrete proof/guard algebra (separate
arity handlers may avoid dependent position elimination), followed by source
agreement and actual negative-handler generation. No particular generic
interface adaptation is an unconditional prerequisite to the whole programme.
The next algebra must certify membership of the actual clause in its
represented clause list. Membership of its endpoints in raw support alone
is insufficient: it would allow forged edges between admitted atoms.
Read-only design check (not a certified construction): fold a clause into
the rule type One->X(head), X(p)->X(head), or X(p)->X(q)->X(head),
using an inhabited One to make the nullary case's rank uniform. A separate
clause-dictionary All package could then supply the three handlers. This
avoids dependent position elimination, but does not construct All; arbitrary
clause lists may contain false facts. Certify exact ranks and forward beta
laws before using this proposal in a proof or reporting it as implemented.

The alternate head-shape normalization idea was investigated, not formalized.
An app-to-arbitrary/binder-preserving overapproximation can retain rigid
heads, but naive positive preservation again demands elimination of Bottom
into an arbitrary rank1 observation. A negative motive or other justified
representation is needed; do not advertise that unbuilt invariant as proved.
This is not a no-go result. No CPS, publication or cleanup in this checkpoint.

## 2026-10-24 — distinguish fixed-bound proof assembly from uniform construction

Complete the proposed negative bridge at its exact ranks. Enum_2 has rank3;
the motive Holds(table q)->Bottom has rank2, so finite elimination avoids
instantiating original Bottom at a rank3 Horn proof. The bridge has full-type
rank5 and explicitly consumes a refuter; it cannot supply that argument.
For the reverse direction first eliminate Enum_2 at the rank2 motive
V(true_query q)->Holds(table q), then apply it to the concrete interpreter's
result. This handles arbitrary guarded q/proofs without a rank3 induction
motive, parametricity or eta.

Prove literal equality of the old finite-case guard and Enum_2 by identifying
their telescopes, not by assuming canonical-selector exhaustiveness. With
exact source/table/Holds/type agreement, the old rejection term composes
with truth coherence into an actual closed rank4 Horn refuter at every
external bound. Only this assembly imports old normalization/canonicity;
the two acceptance bridges do not. Fixed-bound refutation is restricted to
Bottom mode, not the ordinary raw checker, which has accepted certificates.

Correct the earlier overly strong proof-method requirement: external
canonicity may legitimately certify an actual PTS term's typing, including
a future uniform term if one is constructed. It cannot stand in for a
missing internal operation or quantifier. Requiring another independent
proof of every fixed-bound instance is not necessary. Separate completed
4a (fixed-bound assembly) from open4b (represented construction of concrete
tables/negative handlers) and5 (uniform bounded soundness); this does not
declare the previous stronger milestone4 requirement achieved.

Unconditional finite saturation constructs a positive evaluation model,
not a denial model: the latter additionally needs denials to be checked.
For the current checker graph, denial is exactly the missing rejection
fact, so least-closure machinery alone cannot discharge it. One possible
uniform proof route is internal head-shape rigidity under forward beta and
common-reduct transport, followed by the normal-term invariant in sort-only
contexts. Normalize the accepted subject, never demand normalization of
arbitrary conversion-certificate intermediates. Source endpoint coherence,
represented subject normalization and independent resources remain open.

Keep this checkpoint scoped: no CPS, unrelated Agda implementation,
publication or cleanup. Preserve existing proof bodies and all user work.

## 2026-10-24 — concrete checker graphs before all-budget abstraction

The current user requests progress toward milestone4. Instantiate the
existing IndexedHorn backend with the independent certificate checker's
actual finite local graph, rather than making dependent uniform clause
positions a prerequisite. Retain both root answers, all four conjunction
cases, local raw equality operands and complete source syntax. Native
Type-valued proof construction is independent of the graph model; original
typing adequacy supplies faithful certificates without Bottom-emptiness
shortcuts. No catalogue completeness premise is needed for this encoding.

Construct the Boolean graph model from local laws and its actual PTS clause
handlers. Interpret arbitrary open indexed proofs at exact proof rank3 and
consumer-type rank4. Compile finite source branches with Enum_3 at result
rank3; keep the empty-alphabet rank exception (producer type rank4/5), not
cumulativity. Canonical applications reduce forward, and source-query
syntax remains injective. Budgets, support, local tests and compiled branch
tables are still external. The deferred binary-table helper is preserved in
verification evidence but is not an active library side quest.

Crucial boundary: this model proves checker-evaluation correctness, not
logical consistency. Its BottomQuery(q,true) value is raw_bottom_check(q),
not automatically false. Construct an independent negative interpretation
from local semantic/normalization laws; do not merely repackage external
canonicity or add its result as admission. The naive positive acceptance
bridge also cannot instantiate original Bottom=Pi X:U0.X at a U3 Horn proof.
A proposed negative continuation uses separate Enum_2 and motive
Holds(check q)->Bottom:U2; its failed branch is identity, its successful
branch applies a separately constructed Horn refuter. The proposed bridge's
full type has calculated rank5 but is not yet formalized. This is a precise
remaining obligation, not a no-go theorem or completed soundness proof.

The latest request does not authorize publication or further Agda planning
implementation. Preserve unrelated dirty work; no commit/push/cleanup.

## 2026-10-24 — second-paper scope; planning only

The user requests a plan, explicitly not further development. The six goals
are three principal binder-free Agda presentations (Church-encodable
natural-model QIIRT; normal-form-first (Q)IIRT with closed definitional beta
agreement; cumulative whole-rank/length-bounded models with Church application
and native extraction), Hilbert/MM0 correspondence, partial finite models and
internal bounded soundness toward the specified consistency target, and an
indexed self-interpreter with source folds and typed CPS.

Record them in the paper's introduction and SECOND-PAPER-PLAN.md. Do not
create three placeholder modules or begin proof work. First freeze contracts,
then natural/Hilbert adequacy, normal-first feasibility, bounded hierarchy,
Church/internal soundness, interpretation/CPS and finally uniform consistency.
Closed definitional agreement is stronger than a propositional normalization
law or equality of code projections. Church realization of quotient equations
and dependent elimination is not automatic. Whole-input rank/label/annotation
bounds and grade-raising application are explicit. Fixed-grade programs do
not constitute a uniform evaluator; TOWER hardness alone does not establish
its representation-independent impossibility. Source folds must retain
intensional codes or respect quotient equations. Preserve the exact internal
proof predicate/domain and audit uniformity/incompleteness obligations.

## 2026-10-24 — dependent normal algebra and original raw typing decision

Extend normal substitutions to typed-normal families over ORIGINAL contexts.
Keep normal syntax explicit and truncate only typing witnesses; use original
normalization uniqueness for actual substitution/coherence paths. A smart
cast transports typing evidence without changing the subject and is proved
equal to ordinary record transport. This avoids making Cubical proof transport
part of the normalizer's input. Pi/lambda are structural normal operations;
application normalizes both the dependent result type and its inhabitant.
Universe decoding is the identity on the appropriate normal family.

Prove comprehension, normalized lifting, beta and product/lambda/application
naturality before claiming a model of the QIIRT signature. Its Sub direction
is opposite to native SubNF. The analogous laws do not yet constitute an
eliminator respecting every path, S/K/P template and computed-type guard.
Context eta is structural, never function eta. Retain the existing QIIRT.

Separate three interfaces: typed normal fibres; normal subjects with mere
typability and a computed unique type; and structural raw inference/checking.
The last must accept/refute ORIGINAL Typ and recursively check annotations,
normalizing inferred types only after constructing original typing evidence.
Its raw-context entry decides well-formedness AND typing, not bare Typ in an
arbitrary malformed context. The original native rules are unchanged.

The normal-context experiment is genuine induction--recursion: Con extends
by a normal declaration over its recursively decoded native context. Derive
mere well-formedness internally and eliminate it via witness independence,
not choice. Explicit normalization source/type parameters prevent expensive
metavariable reconstruction; this repairs elaboration without changing the
mathematics. Dependent refl examples test actual computation, including type
changes under substitution and polymorphic identity application.

This is not a simultaneous IIRT of all dependent normal syntax and hereditary
evaluation. Existing native binders/metatheory still implement normalization.
IR context sethood/adequacy, literal QIIRT interpretation and dependent source
completeness remain open. Quotient elimination disappears from the normal
carriers; coherence remains as proved operation laws. Do not claim a smaller
full presentation by comparing this implementation with a bare signature.

## 2026-10-24 — normal-first operations without assumed coherence

Integrate a syntax-only sufficient redex budget into the existing source
normalizer instead of maintaining parallel fast/canonical adapters. Prove
agreement with independently sufficient native budgets. Computation should
not inspect normalization typing witnesses; public refl regressions now test
the integrated canonicalizer. Compiler output size requires its own theorem:
count open variables as atoms, use the computed budget, and exclude indexed
payloads and working memory from the resulting atom-count bound.

Use direct weak SK evaluation as native-beta canonicalization only where
proved: ground output. A checked function-output counterexample shows the
chosen canonical compiler image is not closed under weak application, even
on canonical inputs. Seek an abstraction-sensitive closure/spine evaluator
for arbitrary output; do not add eta or declare weak conversion complete.

A normal-form-first presentation should make application/substitution smart
operations returning normal forms, not unrestricted normal constructors.
Use ordinary Sigma when simple types do not depend on terms. For original
dependent substitution, store normal images and truncate only typing proofs;
prove composition independent of those witnesses, then identity and
associativity as actual paths. A point-computing nested truncation recursor
avoids the library product-equivalence expansion's memory blow-up without
changing logical statements or assuming proof irrelevance of native Typ.

Mutual IIRT syntax and hereditary operations can eliminate conversion-quotient
path elimination and repeated guard handling, not the need for termination,
positivity, naturality or source adequacy. Normalized dependent type action,
comprehension and products remain unconstructed. The CPP QIIRT example's
substitution-calculus normalization and strictification of a given model
are not initial full-PTS normalization. Retain the original QIIRT as the
reference until the beta-only dependent equivalence is proved. No full-system
code saving or completed mutual IIRT is claimed at this checkpoint.

## 2026-10-24 — canonical SK image through intrinsic source provenance

Lift the native greedy passes to intrinsic simply typed lambda source and
prove exact erasure commutation. This preserves compiler-domain membership
constructively; do not parse arbitrary native normal forms or assume that
normalization preserves the surface fragment. Prove source erasure
injective, recovering hidden application domains from annotations and
typing, before invoking native normal-form uniqueness.

Use deterministic beta-only bracket compilation. Its output on closed
native-normal sources is an actual weak SK normal form, but the canonical
image is stricter than the full weak-normal family. Define Canonical A as
the fixed points of compile-after-source-normalization. The native-beta
set quotient is isomorphic to this family, and canonical application agrees
with quotient application. Independent bidirectional checking may return
these outputs; it does not establish full original PTS completeness.

Retain the distinction between binder-free OUTPUTS and a binder-free
ALGORITHM. This reference still uses lambda source and native-derived
rank computation. Optional large definitional evaluation tests consumed
excessive memory and were stopped; this is not an efficient runtime claim.
Keep general proofs and small regressions, with failed checks preserved.
Do not transfer native size bounds through bracket compilation without a
new output-size theorem. Direct canonical evaluation and dependent QIIRT
compatibility remain substantive proof obligations, not consequences of
switching bases or strengthening the normal-form definition alone.

## 2026-10-24 — SK surface with two explicitly different equalities

Use S/K only for the surface; identity is the deterministic derived SKK.
Remove redundant basis-specific implementations rather than retaining
parallel active calculi. Preserve historical evidence and the independently
complete native Hilbert catalogue: its identity-shaped logical axiom is
not a primitive of the SK surface, and eliminating all such catalogue
leaves requires a separately proved dependent compiler.

Keep weak SK conversion distinct from original beta of annotated expansions.
The direct weak normalizer/quotient shares its computation with independent
bidirectional checking. A second, beta-faithful reference uses the proved
native expansion typing bridge and existing rank-computing native normalizer.
Its actual quotient embeds injectively into native normal syntax, with
decidable equality and application, but has no claimed SK reification.

Bracket abstraction uses no eta optimization; compiled expansions reduce
forward to the literal annotated simply typed source. On normal source
expansions, native beta equality is literal equality. This does not prove
equality of arbitrarily chosen hidden-indexed SK trees. Canonical code
construction still needs domain-preserving reification and deterministic
hidden indices. C(NF(E(c))) is a reference specification until that bridge
is constructed; direct canonical application and full dependent adequacy
must be proved afterward, not assumed in a new checker relation.

## 2026-10-24 — binder-free normalization without changing native conversion

Separate an independent simply typed BCKWI experiment from original PTS-rk.
Unsaturated combinator spines form ordinary indexed inductive normal syntax;
type-recursive computability supplies total normalizing application and
structural induction supplies the computability of every normal form.
Do not call an input reducibility hypothesis a termination proof: here the
hypothesis is actually constructed. The algorithm never expands to lambdas.
Intrinsic indices preserve types along the literal combinator trace.

Bidirectional checking decides a separately declared raw typing judgment.
Use inductive identity witnesses for positive computational casts; Cubical
path transport on indexed derivations can block concrete evaluation.
Generic source-recursive inversion families remove UnsupportedIndexedMatch
warnings without suppressing them or disabling checks. Typing proof
irrelevance and annotated-code retractions give discrete normal forms.
Proved rule/context coherence then gives the actual weak-conversion quotient
isomorphism; its operation shares the same normalizing application.

Weak normal forms are not canonical for original annotated beta conversion:
BII and I are a checked counterexample. An extensional completion is not an
acceptable shortcut either: BI and I at arrow type are beta-distinct.
The extensional simply typed/untyped algebraic-equivalence literature does
not supply the missing dependent beta-only theorem. Preserve original
QIIRT/native IIR and normalization until native adequacy, dependent coverage
and path compatibility are proved. No inference to PTS Void canonicity,
fixed-rank/length finiteness, quantitative bounds or strong normalization of
all strategies. The prototype's arbitrary natural labels already defeat
fixed-length finiteness. Compare code size only after matching theorem scope.

## 2026-10-24 — uniform clause algebras and raw-table re-abstraction

Separate an internally parameterized generic proof algebra from its concrete
source/model instance. UniformHorn binds fragment/clause/position carriers
and projections in original PTS. Its positive proof family contains no model
or native typing premise. The consumer receives its interpretation handler
explicitly; constructing that handler is a remaining theorem, not admission.
Clause restriction pulls back positions and endpoints literally; proof
transport and composition then use beta only, without selector bijectivity
or an equality assumption. Exact atom ranks1/2 are certified separately.

A rank-one selector cannot directly take the rank-two raw carrier as its
rank-zero answer argument. This does NOT rule out a bare raw-field table:
re-abstract the raw carrier's algebra, dispatch at its final X:U0, and recover
an actual table of full-type rank2. Canonical forward output is the explicit
algebra-expanded quotation. Its identification with constructor quotations
is proved by beta, never eta for arbitrary raw inhabitants. Preserve syntax
injection independently of arbitrary-input semantic coherence. The Enum_2
decoder remains useful for dependent elimination and literal forward output;
it is not necessary merely to type this nondependent table.

Dependent clause soundness remains separate: Prem_V(c)->V(head(c)) has rank3.
Finite elimination at that motive can use independent Enum_3(c), whose exact
rank is4 for nonempty supports and3 for empty supports. UniformGuardedHorn
therefore checks guard ranks3/4 separately; proof fibers have rank g+2 and
node/consumer types g+3. Do not pad the empty case by cumulativity or silently
pack a high-rank guard into a rank-one clause carrier. Concrete guard families,
dependent premise projections, source coverage and model handlers remain open.

## 2026-10-24 — proof-preserving decoding and explicit finite generation

Translate independent indexed Horn PROOFS across literal finite atom maps,
not just into a truth family. Pull back the target rank-one predicate along
the actual Church map and select mapped clause handlers. This keeps the
translator type at rank4 and accepts arbitrary open queries/proofs, without
canonicity or a source-generation premise. Semantic/raw supports must both
be fixed before the query. Reserve lists enlarge indexing only; they are
neither denial constraints nor extra inference constructors.

Separate bare finite Church codes from independent generation evidence.
Enum_r(q) quantifies P:Code->U_r and has only the canonical selector cases;
it contains no target guard property or model. Its rank is at most max(3,r+1),
with dependent-consumer type rank at most max(4,r+2). Empty alphabets keep
their exact ranks: no cumulativity may pad them. Enum_1 and Enum_3 are
different required evidence types; neither is inferred from the other or
from arbitrary bare codes. Every canonical selector has constructors at
every motive rank, using the original annotated lambda syntax.

Ordinary rank-one Leibniz equality over codes has rank3. Finite composition,
identity and retraction admit INTERNAL equality consumers at type rank<=5,
using Enum_3 and canonical beta/reflexivity branches. Do not infer native
conversion or unrestricted universe-polymorphic equality from these terms.

The raw guard graph is independently specified by facts (i,raw_guard(entry_i)),
with a rejected sentinel and both Boolean alternatives retained in support.
Its compiler consumes Enum_1 to produce an independent graph proof. Separate
Enum_3 inputs prove both input-projection identity and Boolean-projection
agreement with the direct guard table. A graph proof alone would not prove
these arbitrary-input coherence properties; keep the equality terms explicit.
Canonical accepted-source reconstruction and wrong-answer exclusion remain
external closed-inhabitant theorems using prior canonicity. Fixed table
realization does not yet internally return raw Expr/substitution records or
uniformly interpret fragment budgets. No new independent consistency or
generated-size/runtime claim follows from the constant type ranks.

## 2026-10-23 — internally quantified finite queries and raw provenance

Index independent proofs by an arbitrary ORIGINAL PTS Church atom code q.
Quantify one predicate P:Code->U1, then all actual positive clause handlers,
returning P q. Code has rank1, the predicate type rank2, and Proof(q) rank3.
Finite type dispatch uses answer rank zero: U1:U0 permits q U1 T0 ... Tm.
No dependent selector eliminator, cumulativity or parametricity is assumed.
The actual uniform consumer has TYPE rank4 and accepts arbitrary open typed
queries and proofs. Its result is the syntactic family T(q); reduction to a
specific truth proposition is asserted at canonical selectors only.

Keep a fixed anchor when generating support, so varying the internal query
does not regenerate the domain, clauses or truth table. Duplicate positions
need not receive proofs of all aliases: exact source correspondence uses
the canonical index of a supported atom. Reified semantic truth is not the
least indexed closure at every alias. Typed bridges between encodings at
canonical queries are not claimed to be mutually inverse proof bijections.

Raw observations distinguish None overflow from Some EZ and every other
closed constructor tree. Independently compute structural guard acceptance;
no native typing, source derivation, model or agreement is an admission test.
Active entries reconstruct the selected literal rule, sorted substitution
and exact argument observations. Inactive entries are tautologies. Prove
source reflection by induction on arbitrary raw derivations, rather than
inferring it from surjective clause images (which could merge proof aliases).
Retain executable semantic-to-raw proof translation and exact finite-union
source coverage. Do not claim fixed-budget raw/semantic derivability iff.

Raw provenance remains an external verified computation; compiling its
invariants and the fragment/budget parameters into one internal PTS program
is still open. Generic consumer typing is canonicity-free. The source/closed
inhabitation converse and Void specialization retain external canonicity;
they are not an independent consistency proof or a normalization-cost bound.

## 2026-10-23 — arbitrary represented proofs of a fixed finite fragment

Use a model-independent Church encoding of finite positive Horn deduction:
quantify a rank-one proposition for each finite atom, then all actual selected
clause handlers, then return the query proposition. Do not specialize its
domain to a truth table, assume a desired soundness predicate, or restrict
the input to externally generated proof codes. Original product ranks give
proof-type rank <=3 and soundness-function type rank <=4 without cumulativity.

Finite positional support contains the query, all positive clause atoms and
all denial atoms. Duplicated positions are harmless aliases; supported atoms
have exact encoding/decoding and injective encoding. Derivability and Boolean
checks are preserved exactly, with all guarded valuation instances included.
The Church type contains only positive inference constructors. Model denials
are enforced by separately typed internal refuters, not used as source rules.

The soundness term instantiates arbitrary encoded proofs at the independent
rank-one truth propositions and supplies valid clause witnesses. Its typing
does not use canonicity. Source compilation and introduction from arbitrary
encoded premises validate the intended proof reading. External exactness and
the guarded-MM0 Void specialization explicitly retain native canonicity.
Fragment/query/budget/model remain metalevel parameters of the generator;
uniform internal raw-source decoder/guard provenance is not claimed.
Do not confuse these type ranks with global normalization redex-rank bounds
or bounds on generated syntax/runtime allocations. Freeze all five sources
before a fresh 63-module build and complete recursive inventory comparison.

## 2026-10-23 — literal MM0 adequacy and consistent guarded models

Interpret the existing sorted, independent MM0 source derivation datatype;
do not replace it with a bespoke native calculus. Injective quotation and an
exact scoped decoder connect raw constructor trees to original annotated
terms. Prove all nine computational graphs in both directions, reconstruct
native reduction endpoints from native starts, and identify all17 numerical
axiom-row families with the65 catalogue schemes in both source directions.
Literal PH derivability then equals independent catalogue derivability.
This does not prove original-PTS-to-catalogue completeness or verify a parser
for external MM0 text; the unchanged transcription is separately crosschecked.

Use a concrete finite overflow algebra of closed first-order-sorted Expr
trees. All nine constructors are total on three copies of the fixed carrier.
Guards check declared variable sorts, size/depth of every value and every
premise/head argument, never typing, consistency or desired agreement.
Inactive positive instances are tautologies; universal Void denial is never
guarded away. At N>=5,D>=3 Void is genuinely represented. Every accepted
query reflects to an independent source derivation; actual source derivations
compute sufficient guards and exact decoding. Raising bounds to the Void
threshold yields exact coverage by accepted consistent finite models.

Full55 GUARDED model existence is now unconditional apart from these numeric
bounds. Nonempty universe typing is proved separately. Source Void exclusion
is derived through native catalogue typing and external canonicity; this is
not a new internal or independent consistency proof. Generated satisfaction
certificate TYPES have rank<=4. Do not confuse expression depth D, certificate
type rank, and the normalization development's global redex-rank bounds.
Uniform internal source/reflection invariants remain open.

Freeze final proof sources before fresh verification. A late21st Hilbert
endpoint raced the first audit snapshot; preserve its failed source-stability
gate and rerun from a fresh absolute build. The first wrapper also let bare
assertions fall through inside set+e. Explicit failure propagation and
negative count/whitespace regression tests repair that audit mechanism;
the first count-stage0 is not valid final-count evidence. No proof-hash change
may be normalized away. Raw failed outputs and script snapshots are retained.
The second audit's fresh compilation/kernel/inventory/source checks pass,
then its textual safety scan flags a pure structural predicate named Admitted.
Rename that predicate FitsSyntax, preserving every statement/proof otherwise,
and run a third fresh audit. Keep the simple safety scan unchanged; this was
an identifier collision, not a proof admitted to the kernel.

## 2026-10-23 — local operation provenance and its exact boundary

Keep literal original contexts distinct from certificate-context serialization.
The former stores each declaration term; the latter stores a declaration
certificate and rank. Native erasure is not an internal extraction theorem.
Original Context.index weakens the selected declaration at zero and once for
each further crossed extension. Its local zero graph need not inspect the
prefix; a separate ContextGuard certifies whole-context scoping, not typing.
An arbitrary-output scope fold is weaker than endpoint coherence and must
not be described as internal lookup functionality.

Index a comparison Trace by the actual Zip witness executed by the comparator,
as well as both endpoints and the symbolic Boolean output. Local clauses
record constructor operations, not an evaluator equation or desired answer.
Keep atom tests and conjunctions symbolic when constructing standard traces;
external canonical computation is a subsequent bridge. The intended agreement
consumer uses the already defined Same at exact predicate rank one. Such
transport can support Holds and conditional rejection, but is neither beta
equality nor arbitrary endpoint coherence; an atom-left clause on arbitrary
right input does not provide root-generation or inversion evidence.

NamedBeta factors structural beta and dependent application-spine lemmas over
the ORIGINAL annotated Syntax/Typing/DefEq judgments. Named environments are
native assembler data; they add no object-language primitives or axioms.
Avoid expanding closed payload annotations merely to prove fixed head steps.
The complete context constructors, arbitrary-output scope consumer and
executable standard realization compile. BooleanAgreement supplies reusable
scoped uses of existing Same/refl/congruence, not a new equality principle.
Comparison formation and all three arbitrary-open-input local agreement
cases compile; full Trace constructors and the arbitrary-Trace fold do not.
Preserve failed large-annotation attempts as evidence, never as library proofs.
A symbolic named-context lookup lemma can improve the current constructor
implementation. The agreement fold can independently abstract the checked
local cases and assemble them with NamedSpine; do not elevate constructor
lookup into a mathematically necessary soundness premise. Internal
finite-fragment soundness remains open; live verification status belongs in
STATE.md and BUILD.md.

The concurrent Horn development changes the preferred soundness backend:
its actual original-PTS consumer handles arbitrary inhabitants of an
independent finite Horn proof type, not only externally quoted proofs.
Reuse that consumer instead of rebuilding dependent preservation when an
internal source-to-Horn bridge suffices. The present comparison/lookup route
is one way to supply provenance, not an unconditional prerequisite. Fixed
proof/consumer rank bounds (3/4) do not internalize fragment parameters;
original-PTS catalogue coverage and the raw-source bridge remain obligations.
The Void specialization's native-canonicity dependency remains explicit.

## 2026-10-23 — explicit guarded quantified Hilbert fragments

Use original annotated syntax on finite positional carriers with one overflow
value. Admission bounds node count, tree depth and universe labels, including
constructor/substitution outputs. Never use Typ, desired semantic agreement,
normalization or consistency as an admission test. Scope-changing binder
operations are total between the appropriate fixed finite carriers.

Separate two constructions. The qualitative model has predicates P_0..P_H
and increments proof height on each rule; original beta/conversion side
conditions retain their native meaning. Its displayed-judgment bounds do not
bound those witnesses. Same-height closure is explicitly refuted. The
executable model instead bounds every beta-path state and path length, selects
finitely many numerical catalogue labels, and enumerates every bounded
parameter tuple of ALL six rules. Finite Horn saturation has no proof-height
cutoff. Its rule graph is Boolean, all semantic valuations are covered, and
Void is represented nontrivially for node bound>=3 and depth bound>=2.

Increasing syntax/path bounds and catalogue lists preserves the executable
model's positive queries. Every finite native catalogue-rule support fits
one budget, including intermediate reduction witnesses; union coverage is
exact for independent catalogue derivability and true finite-carrier queries.
This is not the still-open original-PTS-to-catalogue completeness theorem.

Finite satisfaction certificates and recursive deduction translations are
actual original PTS terms; certificate rank is at most four. Their native
Void exclusion uses external canonicity. Do not describe this externally
indexed family as a uniform internal reflection/consistency proof. The
separate literal-MM0 guarded compiler proves conditional schema/grounding
and certificate correspondence; it does not silently identify its full55
graph theory with the native six-rule fragment or assume the adequacy bridge.
Path/state bounds do not bound all host allocations or generated program size.

## 2026-10-23 — independent source graphs and internal residual agreement

Repair the resource-only contract with independent source-to-operation
clauses, never an assumed checker/evaluator equation. CheckerSourceGraph
covers all six rules, step/equality endpoints, original context lookup,
context checks and raw decoding failures. Native induction derives compiler
agreement, uniqueness, complete raw coverage and both outputs. Lookup,
substitution, encoding and decoding remain native here; do not call this an
internal raw-source relation.

Separate that native boundary from internal execution. InternalExecutionGraph
represents Run by leaf and conjunction clauses, with no evaluator equation
in its constructors. One original-PTS term of full-type rank six transports
rank-one Boolean predicates from evaluation to the reported output for
arbitrary represented Run witnesses. Same is exact-rank predicate transport,
not beta equality, symmetry or unrestricted Church parametricity. Conditional
rejection consumes a false Run proof; such a proof is never a resource field.

Generate standard execution witnesses with symbolic comparator applications
and conjunctions. CheckerGraphRealization converts them to canonical answers
only by proved computation. It realizes ordinary acceptance, including an
accepted sort example, without external Bottom emptiness. SourcedResources
combines old independent storage witnesses with the native source graph and
excludes the prior counterexample; this repair is native, not the final
internal consistency contract. No source injectivity is claimed for residual
programs or execution witnesses.

Next represent context/certificate/subject/type/expression provenance and
share chosen endpoints across consumers. Original context lookup needs all
enclosing shifts, not just substitution-environment lookup. Existing generic
replacement environments can be multivalued: prove the coherence needed by
the actual single-substitution consumer, not unconditional functionality.
Product-rank maximum and complete certificate/context parser traces also
remain to represent. A total compiler and the proposed joint Zip builder
are optional routes; internal local agreement and standard coverage are not.
Milestone 4 remains open after this continuation.

Fresh verification pins all 506 prior source paths plus the four new proof
files. Preserve 503 old bodies byte-for-byte and normalize only the three
additive registration files to their prior hashes. The third is a concurrent
combinatory Dune edit registering exactly seven new guarded-model modules;
those new independent files are outside this continuation's closure. Archive
full-tree snapshots informationally, but compare the scoped 510 hashes exactly.
Do not skip any actual kernel dependency. The first strict-gate failure is
retained; this scope adjustment does not exempt any prior proof body. Four
registrations were present before the fresh build; two more appeared during
the successful kernel check. Preserve the resulting raw post-gate failure,
verify all other 509 hashes exactly and the additive normalization separately.
A seventh entry appeared during archival; review and normalize it exactly too.
Do not call that driver run all-pass or claim to audit the concurrent modules.

Keep the roadmap concise and number the README's six remaining gates
identically. Historical finite-schema completion must not be confused with
the still-open internal finite-fragment soundness milestone.

## 2026-10-23 — separate storage, source provenance and internal soundness

Keep the complete operands and recursive payloads in residual resource data.
CheckerResourceBounds proves injectivity, size accounting and actual original
capacity witnesses for every raw source in a size-bounded fragment. These
are storage theorems only: do not infer compiler/runtime bounds or internal
agreement between an arbitrary source and a stored program.

ComputationBoundary refutes exactly that inference. A fully decoded scoped
bad_application source is rejected, while Compare(q,q) returns true with
actual generation, capacity and correct traversal evidence. The native Rocq
counterexample concerns a contract collecting actual PTS witnesses; it is
not an internal PTS negation or an impossibility theorem for the programme.
Require independent local source-indexed compilation/checking clauses and
internal correctness for both outputs, then prove standard coverage. An
admission field asserting evaluator/native-checker agreement is not a repair.

Retain the checked joint carrier J:U4, its constructors/projections and the
independent GoodJ: J->U6 interface. The proposed generation constructors,
buildZip fold and standard realization are unverified; archive their drafts
outside theories. Large repeated conversion expansion was interrupted or
killed (one probe reached about31.6GB RSS); this is an engineering limitation,
not a rank contradiction. Reuse the checked telescope abstraction/head-step
lemmas for structural conversion proofs, not further whole-term expansion.

Stop the current continuation at the proved resource-only contract failure,
before milestone4. The further soundness obligation remains independent:
derive a sufficient dependent invariant, bounded normalization/negative
continuation and terminal exclusion INSIDE PTS. Native scope/substitution
agreement and external canonicity do not supply these laws. A source-indexed
relational trace is still a viable alternative to a total internal compiler.

Streamline DIRECT_ROADMAP around target, completed foundations, this precise
boundary and six acceptance gates; keep experimental history in handoff and
verification records. Preserve the Pakhomov/Willard logical-scope audit and
the distinction between the finite internal schema and all-budget soundness.

## 2026-10-23 — execute residual comparisons before proving rejection

Keep computation correctness independent of consistency. Compile the literal
unchanged checker to Truth/Compare/Both expressions, retaining complete raw
operands in Compare. Cover all six rules, equality/context certificates,
malformed inputs and BOTH Boolean outcomes. Parsing, context lookup and
endpoint computation (including original substitution) remain external.
Do not describe that compiler as an internal raw-code checker.

Use independent synchronized traversal Zip(x,y), not a field giving equality
or its Boolean result. Its constructor cases are atom/arbitrary, pair/atom
and pair/pair with corresponding child witnesses. One fixed original-PTS
comparator consumes it and computes actual tag tests/conjunction. C:U2,
Zip(x,y):U4, full comparator type:U5. A root test opens the Boolean's X:U0
before folding raw C; Bool:U1 cannot simply be used as its U0 fold argument.
The generated traversal covers all raw pairs, regardless of parsing/checking.
Correctness is proved for canonical quotations plus these generated witnesses,
not arbitrary inhabitants of Zip. Prove any stronger admission contract
separately; do not invoke unproved Church parametricity.

Use one rank3 Church conjunction-expression carrier and one evaluator whose
type has rank4. Leaves retain actual comparator applications. Their exact
native output correspondence strengthens to forward beta reduction using
common reducts and normal, distinct Boolean points, not global normalization
or Bottom emptiness. Raw source serialization/quotation remains injective.
Residual checking programs deliberately need not be: distinct sort certificates
give the same program (checked counterexample). Never transfer source
faithfulness to this lossy residual program.

Next internalize independently certified compilation/traversal evidence and
prove resource sufficiency for the actual operations. A total internal compiler
is optional for a relational formulation: independently defined resource
witnesses could replace it, provided standard coverage and internal checker
agreement are proved, not assumed as admission fields. Rejecting all Bottom
inputs still requires internal terminal separation/preservation or another
independent soundness argument; output correctness alone cannot manufacture
All branch evidence. Traversal node count is not emitted syntax or runtime.
Freeze all earlier proof sources except additive audit/module registration;
fresh-audit every new public Lemma/Theorem/Example (92) and the full dependency
closure against fresh pristine. Preserve setup/proof failures and do not
rerun the unrelated complete older audit merely to check this extension.

Design follow-up, not formalized: do not implement a naive double fold over
Good_r and silently assume its child guards. Good_r has calculated rank
max(4,r+2); forall y:C, Good_r y -> Zip x y has rank max(5,r+3), above r.
An asymmetric higher outer guard fixes only this first mismatch; the inner
fold still supplies Zip conclusions instead of the Good_r child witnesses
required by the outer induction hypothesis. Retaining that same guard inside
the inner motive repeats the rank mismatch. This does not rule out other
representations or resource-relative constructions.

A narrow candidate is a Church joint-traversal carrier J, folding at X:U2,
with 29 C->X cases, 29 C->C->X cases and one X->X->X case. Calculated J:U4.
Project L,R:J->C by folding at C; define independent generation GoodJ_4:J->U6.
One fold at motive j -> Zip(Lj)(Rj):U4 should produce a rank7-type buildZip
term from GoodJ_4. Existing Zip constructors match its recursive evidence.
These are unverified design calculations: next construct the literal terms
and original typing derivations, then exact standard coverage. They replace
external generation from a represented joint resource, not the alignment
of two independent arbitrary C inhabitants or internal checker soundness.

## 2026-10-23 — represented dictionaries separate elimination from generation

Use a Church list of E:U1 elements, with X:U0 iteration. Because U3:U0,
it can fold into a homogeneous rank3 type telescope P(e1)->...->P(ek)->R
for P:E->U2 and R:U3. Pad ONLY the final result with an inhabited D:U2
when selecting a member. Padding the telescope accumulator differently or
silently lifting exact ranks breaks this construction; no cumulativity is used.
All is the separate branch-proof package; Fill ignores branch arguments;
Guard quantifies over arbitrary motives and is independent of checking.
Standard admission uses list membership plus Fill, never All or rejection.
Nil/cons/append operate internally, and one rank5 eliminator handles arbitrary
represented lists and guards. Reordering its arguments supplies a fixed
consumer whose dictionary and branch package are ordinary arguments.

Retain the exact original checker tables and all malformed/rejected raw-code
coverage when connecting existing finite fragments. This removes the varying
case telescope from the interface, not the remaining internal generator.
The external native-normalization proof still certifies each branch identity;
no conversion law exists for a symbolic arbitrary checker application.
An internal branch generator must consume independently justified computation/
normalization evidence and derive All, not require All as resource admission.
Independent budget/dictionary generation, faithful checker correspondence
and sufficient resources/costs remain explicit tasks. The implemented E:U1
specialization does not instantiate the existing C:U2 raw-code carrier; a
separate rank adaptation is possible work, not an established obstruction.
Output-neutral checker-trace reflection is a suitable next subgoal: retain
arbitrary Boolean outputs and certify actual local transitions. It establishes
computation correctness, not absence of accepting runs. Derive the latter
from independent finite local preservation/terminal exclusion, rather than
assuming every trace returns false. A genuinely fragment-relative finite
model or normalization history may avoid full dependent reconstruction.

Fresh audit the 56 new endpoints and their complete dependency closure; freeze
every previous proof source except additive Dune/Audit registration. Do not
repeat the expensive unrelated old audit or change it to make this target green.
Preserve failed incremental attempts and compare the complete kernel inventory
against a fresh pristine build. No Git index change is authorized this turn.

## 2026-10-23 — finite-fragment normalization bypasses dependent reconstruction

Follow the user's selected finite-fragment route and the improved combinatory
interfaces. Bound COMPLETE serialized raw certificates by tree size, including
binary labels, annotations and raw conversion instructions. Enumerate every
raw tree; do not filter admission by parsing, acceptance or rejection. The
common normalization envelope decodes scoped certificates but does not filter
by acceptance. It computes maximum conservative rank, maximum subject size
and concatenated label alphabet before checking; accepted subjects then
normalize in one finite carrier with exact original typing and every state
covered. Do not normalize arbitrary supplied conversion intermediates.

Compile the ACTUAL checker entries into finite Church tables. Generic table
correspondence and the general-judgment checker remain independent of Bottom
emptiness. Use normalization plus canonical-form exclusion externally to
certify the rejection branches. The internal proof is finite elimination
with an independent guard over ALL rank-two motives, not an assumed soundness
predicate: each branch is the literal identity on Bottom after conversion.
Every external bound gives an originally typed rank-four rejection term;
its arbitrary guarded inputs are not restricted to canonical quotations.
Source quotation remains beta-injective at each fixed bound.

This is a substantive bounded-consistency schema, but fixed rank does not
mean fixed type: arity, carrier, case telescope, table and proof vary externally.
No single represented-budget theorem or enumeration/generator cost bound is
claimed. Next internalize finite dictionaries and case evidence at one fixed
resource-relative interface. Do not assume full dependent typing reconstruction
is necessary, nor insert rejection/model validity into resource admission.
The full-ungraded native finite-model target is already refuted by the new
combinatory boundary theorem; it is not this guarded/growing fragment route.

Keep all prior proof sources unchanged. The focused audit checks every new
endpoint and its complete transitive closure; older unrelated branches retain
their prior full audits. The first integrated run's broad whitespace check
reported a pre-existing NamedTemplates EOF blank line; preserve that file and
record the failure. The final audit scopes whitespace to actual changed files,
while hash-checking all previous proofs unchanged. No existing CI stage changes.

## 2026-10-23 — quantified constructor search, internal proofs and native no-go

Replace the candidate-only interface by complete enumeration of every total
operation table at fixed finite cardinalities. Keys are operation symbols
paired with semantic argument vectors; completeness is pointwise, avoiding
functional extensionality. Every row is present, so total lookup never falls
back on an absent semantic tuple. Use separate copies of the same D for the
three MM0 sorts; do not silently claim completeness for unequal cardinalities.

Represent all nine constructors, eleven predicates and 55 literal universal
axioms as sorted expression trees. Selection retains entire named axioms.
Sorting is proved equivalent to an independent inductive judgment;
substitution preserves it and commutes with evaluation. Independent Type-valued
source proof trees compile to finite semantic Horn proofs, then original PTS
terms; no source tree contains a native typing or desired soundness premise.
Textually comparing both expanded source presentations is useful independent
test evidence, not a kernel-verified MM0 parser/native adequacy bridge.

The explicit projection model is intentionally a weaker test, not a nearly
complete PTS model. Removing sveq permits identity substitution; removing f0
permits empty form/ax, so every catalogue-introduction antecedent is false.
Both omitted axioms fail explicitly. Nonempty typing, enabled application and
universal Void exclusion are still real, all-valuations properties. Existence
implies successful two-element search analytically; do not execute or claim
execution of 2^28 constructor candidates. Full55 unit rejection is computed.

Internal semantic proof production uses independent Top/Void interpretations
of truth-table entries. Implication-chain proofs are composed structurally
with compiled subproofs. The finite universal-axiom package is the continuation
conjunction (C1 -> ... -> Cq -> Void) -> Void, with rank at most four. Its
inhabitability iff is externally exact; reverse exclusion explicitly uses
native canonicity. The forward proof generator does not. The actual projection
model discharges acceptance, yielding a closed native certificate. This is
not an unguarded Church-domain induction principle or one internal uniform
reflection theorem over represented fragments/proof codes.

Do not keep calling the full ungraded finite native-model interface open:
FiniteNativeModelBoundary disproves it, even for directed reduction. Apply
two collided Church selectors to a vector of same-sort U1 types containing
Void and inhabited E^0_1; conversion followed by type reduction sends an
inhabitant to Void. Therefore every Fin k selector family is injective.
The finite-test version needs only finitely many test facts and forces k
distinct values; it does not say each fixed guarded fragment is infinite.
Literal MM0 impossibility still needs a native/catalogue adequacy bridge.

A further constructive continuation must choose explicit size/proof-depth
guards or a graded interface and prove bounded original-source coverage.
Adding those guards changes universal axioms; neither that weakening nor the
two missing base axioms may be presented as unchanged full PTS-rk. No such
target switch was made in this checkpoint.

## 2026-10-23 — Void-denying Horn targets and exact finite candidate checking

Positive Horn satisfiability is insufficient: its all-true model populates
every alleged Void judgment. Retain GroundHorn as the positive kernel, but
use actual negative constraints (finite premises imply False) in the target.
Prove model existence iff no denied conjunction is derivable, least-model
reflection and constructive finite derivation support. Do not use an extra
positive 'false' atom, which arbitrary models could again declare true.

Discharge consistency for the explicit 65-shape Hilbert catalogue, rather
than taking it as an assumption. NativeCanonicity.v uses the ORIGINAL
normalizer and canonical-form inversion to exclude closed Void inhabitants;
HilbertGrounding independently reproduces the six rules and proves exact
grounding and soundness. Native substitution/conversion side conditions are
not the MM0 graph encoding, so MM0 adequacy and original-PTS-to-catalogue
completeness remain separate. No PTS typing rule or set-model premise changes.

FiniteHorn saturates a finite ground clause list in at most its clause count.
HilbertFiniteModels reuses shared DirectREval structural equality and proves
native typing and exclusion of ALL closed Void subjects, not merely selected
tests. The singleton first-order domain has distinct nullary predicates;
it is neither an all-true model nor a finite quotient of the syntax algebra.
Add a signed least-model diagram only for explicitly chosen observations.
This completion reflects every supported propositional formula but strengthens
the theory: its negative facts can disappear when more rules are admitted.
Do not treat nonderivability as negation in the uncompleted Horn theory.

FiniteHornChurch generates literal original-PTS truth-table terms, with exact
external true/false beta correspondence and nonempty-input map rank r+2.
Saturation and table generation occur externally. Canonical-query correctness
is not internal uniform reflection or a theorem about every Church inhabitant.

FiniteUniversalHorn enumerates all semantic vectors over a supplied complete
finite domain, including values not represented by chosen native terms.
Positive/negative schema satisfaction equals compiled-ground satisfaction;
the executable denial check decides whether predicate interpretations exist
for that candidate's already interpreted constructor functions. This is a
complete candidate-schema checker, not a proved MM0 compiler, constructor
algebra search completeness, or existence theorem for all PTS fragments.
If equality is encoded as a predicate, its actual finite diagram must be fixed.

FiniteModelBoundary proves the narrow obstruction: a finite total UNTYPED
applicative algebra satisfying (K x) y=x is singleton (K embeds the carrier
into itself; finite injectivity gives surjectivity and collapse). Thus such
equational models cannot also have a positive typing fact and empty Void.
Typed/rank-indexed, partial/guarded and directed-reduction semantics are NOT
covered by the hypothesis. Selinger's finite reduction models motivate a
remaining route, not an already proved PTS model. Next construct a successful
finite candidate for a precisely specified quantified typed/resource fragment,
prove template agreement and standard coverage, and then internalize soundness.

## 2026-10-23 — finite-fragment sufficiency versus uniform reflection

Analysis requested by the user; no target/checker switch or implementation
is authorized by this entry. The prior dependent-coherence gate was specific
to our selected direct invariant and must not be reported as a general
obstacle to bounded consistency.

Actual combinatory results: fixed_rank_peak_normalization retains original
typing and bounds every state; normalizer_in_finite_carrier supplies finite
coverage; ChurchFinite.map_typed/map_selector_beta and
repeat_map_typed/repeat_map_beta compile finite tables and iterations into
original PTS terms. FragmentModelSoundness.model-soundness is an external
Agda theorem on independently accepted complete contextual inputs. The note's
sec-internal-consistency explicitly distinguishes these from fixed finite
first-order models and internal reflection. A finite run envelope is not
closure under all operations/valuations: graded application enlarges the
carrier, and overflow fallbacks are justified only on bounded intended runs.

For each externally fixed finite domain of complete proof codes, finite
checker tabulation plus a genuinely independent finite-case guard provides
a different route: construct every rejection branch and combine them.
FiniteRejection.rejection_typed is an existing complete two-code pilot.
Its generalization would give an external family of internal proofs, not
one internal proof with a represented budget argument. General guards,
all-case rejection generation and exact acceptance correspondence remain
to be built. Bounding only the subject term does not bound its types,
conversion witnesses or proof tree. Neither a fixed rank for E_K/maps nor
canonical-input beta equations supply this uniform logical step; K, the
interface and emitted program size still depend on external budgets.

Re-read the original Downloads Zermelo revision, sec:internal-consistency
(lines 1068–2668), rather than assuming it merely asserts preservation.
Its relevant construction is genuinely weaker than full dependent semantic
preservation in original PTS:

- lem:ea-constant-separation transports non-idempotent resource typings along
  supplied untyped equations and separates inert constants, without normalizing
  arbitrary intermediates or constructing Church–Rosser joins.
- lem:tagged-projection uses auxiliary tagged Church tuples to recover product
  ranks and domain/codomain equations with polynomial overhead.
- sec:graded-calculus retains scope and declared grades, but not type-formation
  or context-validity proof requirements. Conversion has no target-formation
  premise. These are analysis rules, never changes to original PTS.
- lem:source-tag-coherence and lem:source-elaboration provide the one-way source
  lift via finite packets. Generated regularity witnesses are not recursively
  elaborated again. This is a substantial unformalized construction, not an
  evident assumption of the bounded-soundness conclusion.
- lem:aux-one-step preserves the weaker G certificate polynomially. Product
  projections supply the precise beta domain/codomain alignment that our
  current native-typing route still lacks. Active evaluation ignores annotation
  and product fields; substitution still updates/counts them.
- lem:aux-terminal only excludes a weak-head-normal grade-zero inhabitant of
  a fresh type. Full normal forms, canonical target certificates and a total
  internal normalizer are unnecessary.

For supplied tower B, thm:bs-proved uses K<=B and
s_(i+1)<=(s_i+B+2)^d to bound the whole proof history by a fixed elementary
function of B, then uses EA bounded induction. We found no concrete flaw in
the packet/transport construction in this review; this is not kernel or
independent peer verification of the paper. These lemmas remain proof tasks.

The final step is not computational representability: EA proves a uniformly
resource-relativized negative sentence; thm:conditional-self-consistency uses
Pakhomov Corollary 5.3 and J to obtain the specified translated PTS sentence.
The published Corollary was checked directly in arXiv:1907.00877v2, page22.
Histories may lie outside the interpreted cut; only source proof/checker
witnesses are relativized. Compiling a finite normalizer does not replace
that bounded-induction/transfer proof. An EA/H-free route still needs an
internal counterpart, but can use the weaker G invariant or proof-carrying
finite-table rejection instead of preserving full original derivations.

Also keep the predicates distinct: the draft fixes explicit typed-equality
T^e, whereas NativeProofCodes accepts raw conversion trees. The source lift
in the draft needs only T^e-to-analysis, not an internal converse. Our checked
non-normalizing conversion detour is not a T^e certificate. Retaining the
current exact consistency predicate adds a transfer/lift obligation; selecting
the draft's predicate is a different legitimate target only after that choice
is explicit. External equivalence of full PTS presentations does not identify
their internal arithmetic formulas. No switch was made in this analysis.

## 2026-10-23 — closed-template specialization without payload expansion

The new replacement graph and literal public constructor types stay unchanged.
Check binder/application templates with a PTS parameter for term_at, then
discharge it by original tApp and term_at_sorted. Public constructor TERMS
gain that outer application; no consumer inspects their old bodies. Native
NamedTemplates proves exact assembler/substitution and closed-fragment
congruence, so specialization has the literal original type without expanding
large closed payloads. Its native lemmas add no PTS primitive or typing rule.
All internal helper proofs remain checked; no target hypothesis survives.

This replaces an inlined check that timed out after2400s while checking
application. Its binder checking/Qed had already taken807/836s. Generic
binder/app checking takes about175/77s including Qed, with exact type
specialization under a second. Preserve the failed naive concrete-body
specialization attempts (cancelled143 due memory growth), isolated timeout124,
and deliberately superseded fresh audit130. Snapshot2 reuses the same fresh
Dune directory's unchanged dependencies; Audit.vo was absent, so all495reports
will genuinely rerun. Status/evidence, not the optimization alone, determines
whether the integrated development is verified.

## 2026-10-23 — exact invariant-rank and conversion restrictions

Refinement after challenging the stopping gate: a single WHOLE-HISTORY fold
can avoid the bare high-source/low-target iteration gap. With independent
H_b(t,history,u):U_j and low observation L(G,u,A):U_l, set
M_b(G,t,A)=forall history,u:C.H_b(t,history,u)->L(G,u,A), rankR=max(3,j+1,l).
The independently defined source acceptance can fold once at motiveU_R;
its own rank and the history length do not occur in M. This is a rank-feasible
candidate, not an available soundness theorem or a same-index no-go target.
The genuine next gate is hereditary/dependent application beta-splicing:
combine function/argument invariants, lambda exposure and a continuation
through annotated substitution, also respecting arbitrary supplied conversion.
LookupHistory is only structural lookup iteration; InternalReplacement proves
Scope, not this closure. Construct L and the independent actual reduction graph
and prove all six laws; do not postulate the beta law as a new target premise.

Choosing L=low typing does not give this beta law: the function IH returns
only low typing of the exposed lambda. Its high original derivation is gone;
recovering body typing and substituting the argument require low-graph
inversion/substitution with their local motive-rank problem. LookupInversion
offers high-source to low-child extraction, not low-to-high promotion.
A possible hereditary alternative quantifies first-order codes for environment,
elimination stack and whole execution, returns low head separation, and uses
independent fixed-rank query guards. The concrete open obligation is validating
images/frames plus beta-splicing/query composition and standard coverage.
Scope alone is insufficient; low typing returns the inversion issue; a guard
containing the hereditary predicate itself can reintroduce the rank cycle.
OccurrenceSafety only transports structural Ext-absence, not typed-head
incompatibility under beta replacement. None of these observations is a
no-go theorem against all hereditary interpretations.

A further candidate avoids reconstructing target typing proofs: a
derivation-directed closure/stack machine whose closures pair original
source-proof nodes with raw environments. A fixed finite source-node table
checks local syntactic rule equations and acyclic premise links; it does not
assume hereditary validity. Beta extends the environment and follows the
lambda-body node. The first concrete proof is the environment-extension/type-
closure square: the body context/type interpreted in the extended environment
must agree with the application codomain after annotated substitution, while
retaining arbitrary supplied conversion certificates. Then establish machine
closure/resource laws and terminal head separation. Scope-only replacement
and structural lookup histories do not supply this coherence. This is an
unimplemented alternative that may weaken the required invariant, not a
proved impossibility or an available theorem being withheld.

First constructor target for that alternative: a function certificate can end
in ConversionRule, expect Pi A.B, and expose a lambda whose body node carries
Pi a.B'. Beta must transport the argument from A to a and align B[u] with
B'[u]. Thus realize product-conversion injectivity and conversion preservation
under represented environments, without normalizing arbitrary zigzag nodes.
Native DefEq.equiv_Π_inversion and replace_equiv specify these laws but are
not internal PTS inhabitants. This gives a concrete independent syntactic
coherence target before selecting a hereditary semantics; it does not assume
bounded soundness as a premise.

InvariantObstructions proves in original typing that implication from rank r
to rank s has the UNIQUE rank max(r+1,s). In particular a homogeneous P->P
clause cannot inhabit P's own rank. An opened-algebra callback E->P fits the
rank-r motive iff rank(E)<r. The numerical graph-premise cycle is separate
from these typing theorems and is NOT an impossibility result for every
encoding. A same-index typing-preservation induction mentioning its own
Church judgment or an operation graph that must eliminate into that judgment
cannot be repaired by increasing the common index. Generalizing over a
same-rank environment contract has the same problem even after opening the
target algebra.

One-step finite stratification remains viable: low target judgment of rank l,
independent operation graph of rank o able to eliminate at l, source acceptance
with motive o+1. Its low result does not automatically feed the next high
source. The still-missing history-stable invariant/synchronized transformer
must be constructed before asserting repeated dependent soundness. Current
TermAt/Replace exact motive12 scope folds intentionally do not claim this.
Do not add arbitrary rank lifting, successful normalization, or model validity
as a hidden resource premise. An actual fixed transformation with pointwise
algebra homomorphism could avoid the all-output operation premise, but it
must be constructed and proved sufficient, not postulated.

Checked the fuelled-machine escape against actual APIs. For a fixed state
type S:U_s, the monomorphic iterator (S->S)->S->S has rank s+2, so internal
fuel itself is not the obstacle. We still need an actual step:S->S, guarded
raw initialization and every-state transition/closure laws. NormalizationComplexity
supplies native Rocq algorithms/bounds; the self-interpreter README explicitly
marks the general elementary-function compiler as unformalized. ChurchFinite
uses externally selected tables/dimensions/iteration counts. None is the
missing homogeneous raw-code machine. Current C:U2 folds only into X:U0,
so using X=C for a direct destructor is ill-typed; fused maps do not supply
that destructor. Higher generation guards or a different state encoding
remain possible new constructions, not a proved impossibility. Resource-
certified finite semantic tables are another option, but their validity
must be constructed, not assumed by the envelope.

The same module gives an accepted ConversionRule proving U1:U0 with equality
U0 <- (lambda z:U0.U0) Omega -> U0, Omega=(lambda x:U0.x x)^2. It proves the
middle term has an original beta self-loop, is not sn, and is untypable in
the empty context. Hence normalizing/typing ALL raw equality intermediates
is a false bridge, not just an unfinished lemma. Preserve the independent
checker and use arbitrary-term conversion transport. These results constrain
milestones 2–4 but do not refute the direct relational consistency programme.

## 2026-10-23 — weak finite satisfiability and Willard: goal 5 preparation

Working hypothesis requested by the user: the weak local finite satisfiability
in CombinatoryPTS-rk.tex, sec-ground-horn, is probably highly relevant to a
non-Gödelian consistency interpretation. Preserve it as a research direction,
not a theorem about PTS-rk. GroundHorn.singleton_model is generic for ANY
rule relation, including one with an axiom deriving the contradiction atom.
Its all-true valuation therefore gives no negative-query separation. Positive
ground-consequence equivalence is not preservation of falsity or of arbitrary
quantified formulas. The vocabulary is recursive, infinite and nullary.

Primary reference: Dan E. Willard, https://arxiv.org/pdf/1108.6330v8,
Definitions 3.4, 4.2–4.4, 5.10 and Theorem 5.11. A configuration fixes language,
bounded formulas, standard-true Sigma1-complete base, deduction and proof coding.
0-stability requires every bounded consequence of B union theta with proof
length Log(p) <= #theta+1 to be standard-true, for every r.e. Pi1 theta,
including false theta. Here #theta measures truth under quantifier bounds
2^N. The conclusion concerns B + SelfCons^0(B,d), not unchanged B.
Definitions 5.1/5.3 and Theorem 5.9 give stronger stability variants.

Second primary reference: https://arxiv.org/pdf/1307.0150v2, Definition 3.2,
Theorem 4.1 and following discussion. Its consistency-preserving construction
requires standard-true source axioms and the specified tableaux/Tab-1 deduction;
the analogous construction fails for Hilbert/Tab-2. This is not a prohibition
on every Hilbert-based self-justifying theory, nor a classification of our PTS.

Concrete next checks (our proposed application, not claims from those papers):

- Specify the exact represented deduction/acceptance predicate and quantify
  over its actual proof resources. A finite catalogue named Hilbert does not
  identify Willard's deduction system or coding.
- Refine the local models to make the translated contradiction false while
  validating used rules. Do not insert that separation as an unexplained
  hypothesis: for a whole system it is the consistency problem itself.
- Define independent bounded truth and prove resource-sensitive preservation.
  Rank compression/finite packing may control the construction; neither
  implies the stability law or internal all-budget soundness.
- Realize the preservation argument internally and connect its domain and
  proof predicate to Cons_dir. Standard-code coverage is not this transfer.
- No new axiom is authorized: prove an original PTS inhabitant, or prove an
  interpretation transferring an applicable result to the exact target.
- Identify the actual diagonalization/derivability/domain-closure boundary.
  Do not infer its failure merely from a relational presentation, pointwise
  admission, or the existence of finite models.

The roadmap now records this preparation. It is independent of progress on
milestones 1–4 and does not discharge their normalization/soundness gates.

## 2026-10-23 — standard realization before term-valued binder lifting

RenamingLookupRealization constructs the pointwise fixed-environment lookup
family under weak rho. RenamingRealization reuses original tApp/substitution
proofs to apply each already typed constructor, then recursively generates
the graph witness for every original annotated term. Its standard shift
specialization supplies the entire family itself. Exact raw/decoded endpoints
come from existing codec/operation equations; the output-scope witness actually
applies renaming_scope, not a native scope theorem. These are executable
external witness generators, not an internal uniform renamer or arbitrary-
inhabitant reflection. Interface ranks do not grow with binder nesting.

Use the minimal nonrecursive single-substitution environment first: zero maps
to the supplied image, successors to old variables from independent Index/Succ
evidence. The graph has exact motive12 and rank13; no rank14 padding or general
finite-environment decoder is needed. Its rank14 TermFBound theorem assumes
only scope of the supplied image, independently constructed for every original
term. Neither environment clause assumes its output-scope conclusion.

Next keep this term-valued environment fixed under binders. A successor lookup
clause may carry the existing Rename(ShiftEnv n,n',n,n',0,u,v) graph directly;
avoid another Church wrapper. Derive its scope using bounded_shift_bound and
renaming_scope with the SAME successor edge. This suggests exact motive12 and
lookup rank18 (Rename has rank16), but this lifted graph is not yet implemented.
Preserve its recursive lookup premise for standard operational coverage even
if the scope fold does not need that induction hypothesis. Dependent typing
requires its own stronger invariant; scope preservation alone is insufficient.

Independent recursive verification may use supported -bytecode-compiler yes.
Pinned checker sources confirm that it still traverses and checks all proof
bodies; it changes VM conversion, not admission of modules. It uses serialized
VM bytecode and is therefore distinct from the VM-disabled reduction path.
Record the flag, source manifest, complete inventory and actual exit status;
never hide the earlier timeout or use -admit/-norec. This does not alter project
proofs, kernel rules, checker definitions or repository CI settings.

## 2026-10-23 — source-directed scope and one environment across binders

Keep native correctness distinct from internal realization. CodeSubstitution
implements raw annotated renaming/replacement/substitution and proves exact
Syntax agreement, independent Replaced/computation agreement, scope preservation
and scoped totality. InternalBinary and InternalScope instead construct actual
PTS relations/terms. Their independent binary successor/index/scope rules do
not mention typing, normalization or the preservation target. Standard witnesses
cover every bounded index and original annotated term, including untyped terms.

Avoid repeated Church re-encoding of a lifted environment: this naive design
raises the environment rank with binder depth. Keep a fixed F:C²->U12 and
represent depth/current bound explicitly in RenAt:U14. Its exact motive10
fold proves Index(currentTarget,output) under FBound(base,F). The source-bounded
successor graph independently supplies this premise; do not assert it of an
unrestricted successor graph. RenAt does not assert currentTarget=base+depth.
Its all-output bound is proved, not an exact arbitrary-inhabitant decoder.
Restoring that global equation is not a prerequisite: standard witness
generation can thread the coherent canonical states needed by weakening.
No impossibility claim is made about other fixed-rank encodings.

Source-directed Rename carries local source Num/Index guards, independent
RenAt evidence and successor edges, with recursive annotation/body operations.
The annotation stays at the current depth; only the body uses successor depths.
The environment/base never change. No graph clause contains output Scope or
FBound. Fold with exact Scope motive12, obtaining relation rank16 and preservation
type rank17. This avoids inversion of a separate scope proof and needs neither
environment functionality nor global lookup inversion. Compilation status is in
STATE/BUILD, not inferred from this design record.

Next prove exact forward standard realization of the existing bounded-shift
graph on every original t -> shift t. Then term-valued lookup can lift images
using that witnessed weakening. Begin with the single-substitution environment
(zero maps to the supplied term, successors to old variables), deriving its
local scope contract independently. General environment reflection, global
functionality and complete certificate reconstruction are not prerequisites.
Native substitution correctness plus internal scope coverage does NOT itself
realize internal renaming/replacement. Dependent typing/conversion preservation,
operation sufficiency, resource admission and consistency remain separate.

A concrete realization plan avoids arithmetic casts for n+depth: parameterize
the native term induction by rho:Fin m->Fin n and a supplied family of actual
RenAt witnesses for its points, keeping F/base fixed. Under a binder, build
the lifted family with ren_at_zero/ren_at_step and standard successor witnesses.
Instantiate the family at depth zero with bounded_shift_intro, index_witness
and natural_successor_witness to cover original shift. The final shift theorem
must CONSTRUCT this family, not retain it as an assumption. This is a plan,
not an already checked bridge or a requirement of global state coherence.

Verification is a documented delta audit: all public endpoints are rebuilt in
a fresh absolute Dune directory; recursive kernel checking covers every new
module and its complete dependency closure, compared with fresh pristine
upstream. Old optional modules outside that closure retain their preceding
full recursive audit and must match its source hashes. No CI checks/settings
are removed or weakened; neither this nor earlier focused runs is full CI.

The 811-second isolated renaming compilation exposes a proof-engineering cost:
recertifying expanded closed graph terms repeatedly normalizes nested dependent
types. Higher layers should prefer compositional original-typing/application
proofs that reuse established lower-layer typings, or a genuinely proved open
algebra interface followed by original substitution. Do not hide a typing
assumption in an interface, disable conversion checks, or alter the shared
checker to obtain a faster green result. This is an optimization opportunity,
not an additional mathematical prerequisite or a weaker verification contract.

## 2026-10-23 — consumer-directed preservation instead of global decoding laws

Dependency review finds no implemented consumer of arbitrary-path Eq_0
functionality or matching-constructor inversion. Keep their statements and
partial infrastructure, but remove them as mandatory prerequisites. Use
independent constructor-indexed operation/checker relations and preserve an
explicit consumer invariant for EVERY related output. Thread the same output
through dependent uses; do not identify independently obtained outputs
without the coherence theorem actually needed. Actual forward realization
of general accepted standard judgments and all six original rule clauses
remain obligatory. Reverse canonical agreement identifies the EXACT checker,
but is stronger than the negative implication needs: an independently defined
overapproximation is safe only if soundness handles EVERY acceptance proof.
Keep exactness as the stronger specification, not a logical prerequisite.
Pointwise realization is not an internal consistency-sentence implication;
that additionally requires uniform internal acceptance/domain translation.

RelationalTransport proves positive descent for exact rank-4 predicates and
dual negative safety for upward-closed predicates, with explicit local laws.
OccurrenceSafety supplies a nontrivial negative example, Absent(seed,a) =
Ext(seed,a) -> Bottom. Its rank-7 family propagates through Look_5 by factoring
through lookup-to-extension and transitivity, not by illegal rank-7 elimination.
The Stop observation and positive rank-3 padding construct absence of every
nonzero leaf and every pair from stop. This is represented Ext-absence, not
a complete native absence characterization or the target consistency claim.
Tag-erasing Cap cannot substitute for label-sensitive Ext here.

LookupHomomorphisms opens target lookup/history before folding the source.
Actual shape and generated filling preserve Look_5, Look_6 and Hist at the
unchanged motive ranks, preserving the path and mapping root/value. Native
specifications are separate from original PTS application/realization in
SimulationRealization: apply the literal internal maps to prior witnesses,
then convert endpoints by proved beta equations. Filling may introduce new
successful paths; only forward preservation is claimed. These operations
are not dependent source substitution. All previous proof modules unchanged.

Fixed-rank histories already bypass same-rank composition. Structural
operation closure and independently constructed standard resources may
replace internal numerical capacity comparison; this is a prospective
soundness design, not a proved sufficiency result. The final resource CPS
package needs no internal selector. Preserve a sufficient independently
defined invariant rather than reifying complete transported derivations if
possible, but charge all represented data and derive normalization/history
existence or its negative continuation internally. Actual binder/substitution/
conversion laws, terminal source separation, full resource sufficiency and
standard raw-input admission remain mandatory. No impossibility claim.

## 2026-10-23 — fixed-rank histories, stratified cases and structural capacity

Preserve C, Good_1, Look_5, Look_6 and every earlier proof module. A history
has independent root and segment rules: each segment supplies Look_6 and
the recursive history, never the final Look_5 conclusion. Folding its exact
rank-7 invariant with the existing root/composition terms proves Hist ->
Look_5 at rank 11; Hist itself has rank 10. This supports arbitrary finite
length at one interface, not same-rank Look_6 closure or an arbitrary lift.
An executable history generator has exact sequential-lookup erasure and
original typing; the integrated theorem applies internal soundness.

One-step case elimination separately uses Look_9, defined by the same local
rules. A rank-9 continuation pair retains a low lookup and a rank-5 motive
result; projecting gives case handlers with ACTUAL Look_5 child witnesses.
The relation, view and inversion theorem have ranks 11, 9 and 12. Standard
Look_9 coverage is independently computed, not assumed from Look_5.
This is stratified case elimination, NOT matching-pair injectivity/inversion.
The exact full functionality target is only formed at U8, with no inhabitant
or hypothesis. Its direct induction motive exceeds Look_5's motive rank;
Eq_0 does not automatically transport higher-rank predicates. Do not confuse
native syntax injection with internal pair/path injection. No impossibility
theorem is claimed; alternatives using weaker sufficient invariants remain.

Capacity is Ext(shape a, shape b), where the literal Church fold erases leaf
tags and preserves pairs. Its rank is 6. Internal laws include generation,
reflexivity/transitivity, extension/join and lookup/history capacity. This
has native subtree-capacity semantics, stronger than numerical size order, not a resource
sufficiency oracle. Prove exact beta correspondence on ALL raw trees and
realize every native shape-subtree inclusion in original PTS. Finite-family
packing supplies one explicit common budget; it does not supply missing
normalizer/checker intermediate data. Packing/fill and flattened-path/result
size estimates remain external arithmetic, not bounds on complete written proof
histories. No source acceptance, normalization,
consistency, axiom or stronger carrier guard enters these definitions.
The size implication concerns native shape-subtree inclusion; do not infer
native size bounds from arbitrary Cap inhabitants without a converse theorem.

## 2026-10-22 — structural substitution and stratified lookup composition

Retain the original C : U2, Good_1 guard and Look_5 relation unchanged.
Define plug by replacing NZero leaves via the existing Church fold. It is
total structural substitution, not a partial path parser; on standard paths
it is beta-exact concatenation. Prove generation, associativity and guarded
units internally. Preserve quotation's syntax injection; never equate beta
correspondence with literal syntax equality or add eta conversion.

Define Look_6 independently with the SAME root/left/right rules and motive
rank 6. The new relation has rank 8. Opening the target Look_5 first exposes
a rank-6 continuation motive; this yields an actual rank-9 composition term
Look_6(a,p,b) -> Look_5(b,q,c) -> Look_5(a,plug(p,q),c). No composition clause
or soundness assumption is added to the relation. An executable external
generator proves all standard successful lookups have Look_6 witnesses.
The composed standard theorem applies the actual internal term, then uses
the independently proved beta equation for concatenated paths.

Do not call this same-rank composition or infer a lift of arbitrary Look_5
proofs. This technique consumes a higher motive level; it does not prove
that all alternative fixed-rank approaches are impossible. Uniform iteration
at one interface still needs its own argument.

For the first inversion/functionality laws, fold the carrier into U1:U0 to
define independent Atom and Stop observations. Their literal leaf/pair cases
are Top or Bottom. Internal laws yield Atom(root) -> Stop(path) and, under
Stop(path), both directions of rank-0 Leibniz equality of root/value. Derive
root functionality and step rejection from leaf-like resources, for arbitrary
represented arguments. Eq_0 has rank 4 and is NOT native syntax equality.
Positive rank-4 padding gives exact rank-5 lookup motives. No normalization,
parametricity, resource sufficiency or target consistency hypothesis is used.
Full arbitrary-path inversion/functionality and size/capacity remain open.

## 2026-10-22 — fixed-rank structural resource graphs

Keep the ORIGINAL carrier C : U2 and Good_1 guard unchanged. Resources
are binary trees; structural paths use an empty tag and left/right tagged
pairs, without Church numeral conversion. Distinguish append-only left-spine
prefix from two-sided subresource extension. Pairing joins resources; it
does not pretend to be flat-list concatenation.

Define prefix/extension by transport of rank-4 predicates closed under local
pair growth with independently generated siblings. Both relations have
rank 6. Reflexivity and transitivity follow by identity/composition at the
same predicate; transitivity is not an added rule or hypothesis. Generation
preservation instantiates the predicate with the ORIGINAL Good_1 family.
The join inclusions require generation of the respective other sibling.

Define lookup independently by root/left/right rules at exact motive rank 5.
The root rule requires a generated value; steps require a generated sibling.
Lookup has rank 7. Original PTS terms prove step laws, root/path/value
generation and lookup-to-extension, with fully quantified types of rank 8.
The transport motive P(value) -> P(root) has exactly rank 5. Guard extraction
uses the inhabited rank-4 type I = Good_1(atom NZero): I -> Good_1(x) has
rank 5 and applies back to the existing inhabitant of I. This is explicit
positive rank padding, not cumulativity or a new premise.

An independent external algorithm finds the selected subtree. Executable
witness generation erases exactly to that algorithm and returns literal
original-PTS proof terms for every successful standard lookup. All standard
prefixes/extensions also have realizations. External size bounds count the
entire structural path and selected value; they are not internal arithmetic
or operation-cost results.

Do NOT infer a converse/parametricity theorem for arbitrary Church-relation
inhabitants. No internal total decoder, arbitrary-input lookup functionality,
path-composition graph or size/capacity comparison is yet established. Ext
transports rank-4 constructor-closed predicates only; it does not automatically
transport rank-7 lookup claims. Concrete join steps have explicit path/witness
updates. Audit any further higher-rank interface rather than silently raising
the existing guard. None of these definitions includes source acceptance,
normalization, budget sufficiency or the target consistency theorem.

## 2026-10-22 — literal PTS carrier and guarded finite-table witnesses

Realize the homogeneous serialized alphabet directly as 29 Church leaf
arguments plus binary pairing at one original PTS type C : U2. Keep
certificates structural; this adds no raw HOAS envelope to the interpreter.
The meta-level tag positions are a fixed finite telescope, not runtime
Church numerals. Executable quotation and generation cover every raw tree,
and quotation remains syntactically injective.

Use an independently specified constructor guard Good_1(x) : U4, with
exact rank-1 motives. Pair generation has type rank 5. Do not identify
generation with parsing, acceptance or resource admission, or assert that
all Church inhabitants satisfy it. Future graph/induction motives still
require their own exact-rank guard design; no cumulativity is available.

Reuse the unchanged shared annotated assembler and sound native successful-
run checker, rather than duplicate them. Original PTS typing is every witness
endpoint. Neither arithmetic interpretation, a set model nor an EA/H transfer
is imported. Retain the seven prior certificate/serialization files unchanged.

For the internal finite pilot use Boolean selectors E : U1. Can_1 and Can_2
both have rank 3 but eliminate at DIFFERENT exact motive ranks. Open output
guards/equality predicates before input elimination. The binary laws then
use rank-1 motives and have fully quantified type rank 4. Tables and four
entries are ordinary fixed-type arguments. Selector dispatch yields explicit
expansion, not beta equality to an arbitrary entry: prove guarded expansion
closure/equality and never invoke eta conversion.

Close a small complete rejection gate: all closed height-zero certificates
with recorded labels <= 1, independently classified as the two sort rules.
Generate the finite PTS table from the native raw checker and prove its
computation/coverage. Refute its acceptance on ALL Can_2 inputs using a
rank-2 implication motive; the two branches are identity on Bottom after
local syntax checking. This is not global normalization or external
Bottom emptiness, and the bound is not silently generalized. Next construct
variable-size resource graphs and guarded closure/joining at a fixed carrier.

## 2026-10-22 — homogeneous binary certificates with exact decoding

Use one external code tree, Atom over a fixed finite tag type plus binary
Pair. Encode every natural label/index by canonical positive bits with a
separate zero. No unbounded natural occurs as an Atom payload. Complete inputs
carry the scope index and both context and typing certificates, including all
annotations and equality instructions. The decoder reconstructs ORIGINAL
scoped syntax; acceptance is the existing independent native Boolean checker.

Require both inverse laws. Re-encoding every successful decode gives the
literal input tree, so missing/extra fields, wrong tags and noncanonical bits
are rejected instead of repaired. Encoding is injective, including complete
inputs across scope indices. Use shared proof tactics for the repeated parser
fields while retaining each explicit grammar clause.

Raw compression is partial only at the structural decoding boundary and
preserves acceptance. A well-scoped rejected input can still be compressed;
the domain theorem contains no acceptance/soundness condition. Malformed trees
remain raw carrier values, rejected by the checker; eventual resource admission
must include them too. Successful parsing is not the final admitted-domain guard.

Charge all nodes in the serialized tree, including binary labels and repeated
fields. Prove the whole-input support bound and every compressed label bounded
by that node count, plus the exact positive-bit encoding size. This settles a
representation-size obligation, not a binary machine cost or proof-transport
bound. The new fixed homogeneous carrier is still Rocq data; its PTS realization
and guarded internal finite elimination are the next construction.

## 2026-10-22 — native certificate adequacy and complete-input compression

Start the direct consistency library with the explicit-location Agda certificate
format, using ORIGINAL scoped Term nat, Ctx, Typing.typ and RankSorts. Keep the
six-rule grammar and executable Boolean acceptance free of native typing and
normalization premises. Context declaration proofs are separate checked inputs;
original sort/variable typing alone does not certify context well-formedness.
Completeness from Prop-valued typing is an existential Rocq theorem, not an
extracted derivation-directed program or an original PTS inhabitant.

Count distinct support labels below each source label. Preserve successor at
supported predecessors, monotonicity everywhere, and hence each used max(S a,b)
product equation. Include context PROOFS, annotations, conversion instructions,
explicit rule ranks and computed product ranks. Compression preserves checking,
original typing, term node counts and Bottom; support labels remain distinct.
Charge repeated data on expansion. The proved bound is on label occurrences;
binary serialization cost, checker/substitution output size and transported
proof/history size are separate obligations. Raw beta intermediates are never
required to be typed or normalizing.

Use only PTSrk/Stdlib/Equations dependencies. Neither arithmetic interpretation,
the set model nor an Agda axiom is imported. Intrinsic scoping simplifies this
first external interface, but does not replace the next homogeneous structural
serialization/decoder and fixed-carrier guarded finite-elimination construction.
Do not present this external milestone as the roadmap's internal compression
gate, all-budget soundness or consistency proof.

## 2026-10-22 — direct resource-relativized internal consistency

Prefer proof-local syntactic soundness and normal-Bottom separation to full
fixed finite logical models. Existing Agda contextual soundness and finite
packages are external specifications; they are not internal PTS proofs.
Use the complete native certificate grammar, including annotated raw beta
witnesses, rather than silently identify it with the draft's typed-equality
T^e. Put all checker traces into the chosen quantified package or prove
resource joining explicitly for separate variables.

Fix homogeneous code/resource carriers and independently specified guards.
Resource validity must not contain acceptance, successful normalization or
semantic soundness; every standard raw input, including rejected inputs,
must have admission evidence at the SAME fixed type. Good/finite-case
guards supply exactly the induction ranks used, not all-code parametricity.
Distinguish compression of source labels from fixed-rank target uniformity.

Aim for one original PTS term BS(q,b): Res(q,b) -> AccBottom(q) -> Bottom.
Adm(q) := Pi Z:U1. (Pi b:B. Res(q,b) -> Z) -> Z then allows direct negative
assembly without choosing budgets or returning normalized outputs inside
Adm. This is the new relational consistency interpretation, not an
unproved identification with the old finite-ordinal sentence. No H/EA
derivation or unverified Pakhomov transfer enters its proposed dependency
graph. Replay the needed proof-local/relational devices directly instead.

Keep internal history existence, arbitrary conversion witnesses, full proof
transport costs, normal-head separation and the Gödel-condition audit as
explicit gates. Do not require full dependent CPS, intrinsic tag-free
fidelity, rank-only full-PHOAS signature or native combinatory completeness
unless a chosen alternative actually uses them. The present change is a
reviewed roadmap only; do not manufacture proof modules or axioms for its
unproved obligations.

## 2026-10-22 — shared algebra folds without mandatory syntax tags

Use one `Algebra` interface: an ORIGINAL typed finite-telescope filling,
with one actual object-language application-spine fold for both type and
term programs. Exact adapters share it with existing STLC PHOAS and new
finite-dictionary combinatory codes; do not recode their payloads or add
numeral conversion. `UnifiedAlgebra` exposes all-source dependent programs
and identity unquotation without the raw envelope. This unifies the API,
not the varying plan-indexed signatures or their law realizations.

`GenericFold` supplies an actual normal head per signature,
`lambda P. lambda Q. lambda Sig. Q Sig`. No selected filling occurs in
the head: fields are ordinary remaining arguments. Explicit expansion
is not eta conversion. Its composition law is syntactic beta computation,
not semantic fusion or typing compatibility of unrelated interfaces.

Preserve the old faithful API: generic recovery gives conversion reflection
through a common algebra and literal injection for normal sources, not
all unreduced syntax or cross-plan fidelity. A structural parser invariant
through constructors, casts and signature growth is the next intrinsic
proof; external QuotationTree metadata is not that parser. Keep the proved
obstruction to conflating faithful code with a conversion-preserving index.

Require concrete nonidentity fillings, not just a generic fold theorem.
The STLC observer runs unchanged intrinsically faithful codes; its distinct
normal sort tokens are not eliminable Booleans. Its typed beta example
proves non-invariance under source conversion. Local CBN handlers and
literal CPS-type rank proofs are separate from complete dependent CPS.
Their rank-one-source/unbounded-target counterexample limits that specific
translation, not all continuation encodings.

Combinatory codes use a finite external atom dictionary and no binders in
their represented tree. Their Church implementation has actual PTS binders,
normal intrinsic tree fidelity and type rank r+2. Same-code CBV continuation
and finite-selector observation use exact compatible ranks, never cumulativity.
The concrete 65-shape Hilbert bridge is extraction/coding, not native source
completeness or internal dependent evaluation of heterogeneous expansions.
Keep dictionaries fixed when stating fidelity; finitise may vary them.

Numeral adapters are optional interface layers. Removing serialization does
not remove external resource indices, the literal-alphabet obstruction or
universal accepted-certificate soundness. Keep the self_consistency target
and its required arithmetic/structural-code bridge independent of soundness.
Keep compatibility proofs, streamline the public README/exposition, and
audit the new surface separately while retaining the full audit alias.

## 2026-10-22 — independent contextual certificates and joint finite carriers

Use an independent raw proof-tree grammar for all six original rules and
explicit beta steps. Acceptance checks recursive subtrees and syntax equations;
native Typ, WellFormed and TypedSub are conclusions, not input fields or
acceptance premises. Prove both soundness and certificate completeness.
Compute a sufficient semantic redex-rank bound from original typing by
structural inversion; never equate that bound with the subject's outer rank.

ModelInput contains independent source/target context, environment and
derivation certificates. Normalize instantiated subject and type together,
retaining exact substituted source typing by preservation. Output grades
and finite prefix alphabets are computed; prefix size may exceed nodes and
must enter the seed. Proof/budget independence concerns decoded normal forms,
not equality of the entire grade-dependent record.

Count contexts/types/values and both-context substitution packages jointly,
with propositional semantic fibres and actual finite injections. Cover raw
valuation images without assuming independent normalization of dependent
tuple components preserves their exact typing. Prove alphabet and valuation
composition coherence separately. External Void exclusion follows by normal
form inversion and computed-bound normalization, not a new axiom.

These results give all-six-rule contextual graded syntactic soundness, NOT
fixed finite first-order models. Rank-one normal products already have
unbounded lengths at a single label. A faithful size-bounded type carrier
cannot be closed under all such constructors; this does not prohibit
nonfaithful finite models. Next construct total finite semantics for an
explicitly specified logical fragment, with coherent dependent fibres and
all axioms under every semantic valuation. Do not confuse this with syntactic
typed substitutions, internal reflection, or an internal consistency proof.

## 2026-10-22 — total Agda normalization and graded soundness

Prove the original six-rule annotated metatheory rather than adding
normalization/output typing as API premises. Computed inversion families
and generic Fin elimination avoid unsupported Cubical indexed matches.
Parallel reduction gives confluence/product injectivity; typed substitution
and context conversion then give preservation, enabling semantic rank
safety and strict greedy descent. The dependency chain is noncircular.

Keep normal input syntax intrinsic and typing certificates propositionally
truncated. applyTypedWithin returns the exact Y[y] fibre and bounded trace;
the raw untyped bounded attempt remains separate. Generic normalize takes
the semantic redex-rank bound, not an insufficient outer-type-rank bound.
Prove native equality/normalization adequacy and budget coherence explicitly.

Model ingredients are finite fibres per fixed type and fixed alphabet,
coherent size embeddings, graded application and finite-state typed
execution. Duplicate labels mean native equality need not imply raw code
equality. The current application alphabet premise is a≤1+|f|+|y|; extending
alphabets and bounding type/universe carriers are genuine next obligations.
No fixed carrier closure, arbitrary-valuation model, accepted-certificate
soundness or internal consistency follows just from this milestone.

Keep source-derived highlighted excerpts and proof links in the note;
replace obsolete totality gaps with exact remaining model/compiler gaps.

## 2026-10-22 — future objective type theory and partial-function arithmetic

Record the user's three linked research directions before the references:
an objective PTS-rk variant with quadratic checking (van den Berg/den Besten,
arXiv:2102.00905, Theorem 7); a finite-basis logic-free partial-function
arithmetic using graph-extension judgments, finite core axioms plus exists_n,
partiality-compatible induction, finite models for every schema truncation,
and quadratic derivation checking; and an effective interpretation of the
variant into that arithmetic. These are goals, not established theorems or
changes to the original kernel. Count all encoded annotations/certificates.
Preserve the collapse disjunct; distinguish the requested finite satisfiability
from the stronger noncollapsed-model goal. The schema's intended disjunction
is to be encoded in the extension calculus, not added as full first-order logic.

## 2026-10-22 — explicit finite Church compilation and consistency boundary

Use nonempty polymorphic finite choice E_m^r = Pi X:U_r. X^m -> X.
It has original formation rank r+1, and its canonical selectors/types have
exactly 2m+3 annotated nodes. A map Fin m -> Fin n reindexes continuations
at the SAME X, so its type has rank r+2 rather than requiring elimination
at the whole output selector type. The r=0 encodings already suffice for
all fixed finite carriers; syntax/type size, not these ranks, grows with m.

Compile the single greedy-pass and application-constructor finite tables,
not precomputed final answers. Clip out-of-budget transitions to the input
state, proving clipping cannot occur on legitimate tower-bounded runs.
Emit exactly d nested PTS applications; add no object-language recursion
primitive. The generated values are literal original annotated Term syntax.
FiniteMachine proves raw decoded execution; ChurchFinite.v proves original
typing/beta for arbitrary unary maps/iterations. Keep binary all-index
correctness and the cross-language Agda/Rocq correspondence explicit gaps.
Agda's selector typing/normality/size are independent checked proofs.

Do not identify canonical code subsets with all inhabitants, finite execution
with semantic models, or source node bounds with generated PTS program bounds.
Keep the fixed alphabet restriction and distinguish source redex rank d from
the encoding's chosen answer rank r. The prior total typed Agda output remains
open; code-to-code computation is not a semantic Y[y] inhabitant.

Relate the proposed internal consistency endpoint to the existing predicate-
only self_consistency plan and Pakhomov's resource-cut transfer, not a blanket
Goedel objection or an unsupported self-consistency claim. Graded model
closure/embeddings, independent certificate soundness, internal finite-case
principles and the exact interpretation J must still be constructed. The
all-true grounded-Horn models do not exclude Void.

## 2026-10-22 — finite normal representatives and exact Agda proof boundary

Length is not invariant under the QIIRT beta quotient, so measure length on
explicit annotated normal representatives. Define Nf, NonLamNf and erase
inductive-inductive-recursively: the head guard uses computed erase.
Prove erasure injective and complete for normal raw syntax. Exact/bounded
length fibres use genuine normal representatives, not an opaque raw tag.

Use the original six PTS rules and annotated beta closure, not a checker.
Count syntax through proposition-valued/truncated typing, rank and reduction
certificates. Prove AtMost by actual injection into Fin, not only a recurrence
estimate. Fix a finite label dictionary with a≤N; rank/length alone cannot be
finite because every U_i:U_0 is a one-node normal term. Count annotations in N.
A normal family's d bounds its type rank; the typed application API supplies
the function product's exact sort rank. Its N is 1+|f|+|y|.

Separate unconditional raw size/peak theorems from typed normalization.
FiniteTrace represents the actual deterministic beta path with Fin states,
not arbitrary uninterpreted edges; edge evidence is truncated. Whole walks,
proof objects and host allocations have no claimed cardinal bound.
applyTypedWithin returns Maybe(Result), while TypedResult names the exact
Y[y] goal separately. Do not hide missing subject reduction/rank descent in
inputs, axioms, pragmas, target-shaped certificates, or a replacement typing
relation. The total typed Agda interface remains open.

Place the finite-normalization section immediately after QIIRT. Extract all
Agda snippets literally from checked modules with exact marker matching.
Use a local math-font fallback for the truncation delimiter; keep glyph and
layout validation enabled. Proof badges distinguish Agda from Rocq.

## 2026-10-22 — conventional BCKW arithmetic and honest basis separation

Use W for contraction and B for composition. Treat I as a counted atom.
For the fixed carrier U_i use H=C(BB(CB))B, numeral0=KI and
numeral(n+1)=W(H numeral(n)); this gives exactly n W and 7n+2 atoms.
Successor=BWH, addition=B(B(BW)(BBC))(BB), multiplication=B.
Prove arithmetic over original annotated expansions, with fixed simple-type
index shapes independent of n; do not hide arbitrary type payload in atom size.

Use a separate independent BCKW(I)+P QIIRT, not an alias for dependent S.
Its structural diagonal is derived from comprehension. Shared-context
application and type-level substitution are not a binder-elimination theorem.
Keep the full dependent Hilbert/MM0 catalogue until an annotation-preserving
BCKW completeness translation is supplied. Positive simple-type macro tests
and negative dependent scope tests justify this boundary, not impossibility.
The user made wholesale basis removal conditional on the replacement working.

Use standard Knuth tetration as a convenient upper bound, not as an incorrect
identity with a seeded binary tower. Add tower_le_knuth; keep the tighter
executable normalizer bounds unchanged. State closedness in the finite-carrier
cardinality theorem and keep the input-label restriction.

Put concise BCKW exposition in section 2; remove the affine-generator section,
redundant independent-core exposition and development-history phrasing.
Read highlighted QIIRT excerpts from BCKW.agda. Preserve the exact quotient,
full MM0 source appendix and proof badges, distinguishing verified fragments
from external completeness and still-open native adequacy.

## 2026-10-22 — contraction/affine numerals and finite computation carriers

Use B for the user's duplication combinator (usual W), distinguishing it
from composition. Preserve the original annotated calculus. A fixed carrier
U_i permits checked B/J0/J1 numeral codes with n duplications and 2n+1 atoms.
Give the universal untyped affine packaging J=lambda z.z C0 C1 K explicitly;
its J-only trees yield n B and 49n+7 atoms, but do not claim this is an original-
typed dependent compiler. Retain the established Hilbert basis under the
user's complexity proviso: splitting S's argument changes dependent fibres,
and even polymorphic zero duplicates its type variable in annotations.

Reuse original normalization/rank/cost proofs, adding single-beta peak bounds
and rank preservation. State the parameter as the global redex-head bound,
not outer type rank; include a checked separation example. Apply this directly
to normal dependent application, whose only possible redex is at the root.
Count annotations in size. Distinguish normal original expansions from normal
binder-free output codes, and operation-cost accounting from bit complexity.

Replace the false rank/length-only finiteness claim by a finite input-label
alphabet. Prove beta never introduces labels, enumerate bounded raw/normal
syntax, and bound its capacity by a linear-height tower. Typed normal families
are predicate fibres, not collections of arbitrary proof witnesses. Do not
count arbitrary supplied convertible types in a subject-only size theorem.

State local finite satisfiability as an effective GROUND-QUERY Horn reduction
using countably many nullary predicates. Least-model reflection and all-true
singleton satisfiability are checked generically; the Hilbert instantiation
is a mathematical argument with finite conversion certificates. It does not
use the quantitative bounds and is not a finite-signature interpretation or
finite faithful syntax semantics. Preserve the separate MM0/native boundary.
Remove only the requested substitution-index prose, not its checked API/view.

## 2026-10-22 — linear exposition and executable safe Cubical syntax

Order the note as calculus/logical reading, finite-basis obstruction, four
core schemes, complete Hilbert presentation (literal catalogue followed by
MM0), independent core, QIIRT and exact relative quotient. Preserve the
external completeness argument and proof boundary, but remove progress
history from the exposition. Read highlighted Agda excerpts directly from
source; use a Unicode-capable local minted font. Keep the full MM0 appendix.

Declare Con/Sub before Ty/Tm, rename AnyTy to RankedTy, and document the
direction of substitution. Retain Sub Gamma Delta after checking a source-only
Sigma view with computed ctxOf and both round trips: argument reordering
makes composition/reindexing guard-free, but fixed extended-target projections
require equality and transport. A new recursive-target QIIRT would also add
target-path clauses. The view is a comparison, not a second QIIRT definition.

Use original Agda 2.8.0 and pinned Cubical v0.9 with --safe throughout the
import closure. Source pragmas select Cubical mode; a global --cubical option
caused incompatible primitive-module modes. Keep compiler data/configuration
isolated and recheck copied sources with --ignore-interfaces. Do not import
the paper artifact's unchecked eliminators or postulated model principles.
Ford guards and explicit type-path clauses preserve intrinsic typing;
successful syntax checking is not an interpretation, equality reflection or
source-completeness theorem. Keep the exact native-data-relative quotient
separate from the independently presented algebraic syntax.

Construct S's literal six-binder type with a finite bundle of seven annotation
equalities, not an arbitrary type/body parameter. Store the proofs as nested
built-in Sigma pairs; fresh dependent record/data bundles caused pathological
elaboration. Prove their canonical inhabitants and proof irrelevance outside
the mutual definition, yielding only the three numeric public S indices.
Keep the fixed-head I/K/S contractions, P decoding law and application
naturality guarded by their actual type equalities. Uniform annotation-guard
construction does not prove general logical-coherence guard admissibility.
No opaque or optimization-flag workaround is retained.

## 2026-10-22 — an explicit first-order MM0 Hilbert theory

Use MM0's own many-sorted Horn declarations, with raw de Bruijn syntax and
explicit numerical, shift, substitution and annotated-beta graph rules.
Read these by syntactic derivability, not a first-order categoricity claim.
Encode the 65-shape catalogue by fixed ranked telescopes and a syntax fold
with bounded prefix/exposure counts. Its body/type pair is fixed in every
catalogue row; there is no general fold-to-Hilbert typing axiom. Preserve
the native rank max(a+1,b), conversion's sorted target, annotations and no eta.
Distinguish MM0 rule axioms from new assumptions in the Rocq development.

Keep the complete theory in one 156-line .mm0 file. Include it directly as
a three-page appendix and extract the six Hilbert rules into Section 4.
Use a local listings language for MM0, whose lexer is absent from installed
Pygments; preserve minted Agda and restricted shell escape. Do not install
a custom-lexer security allowlist or duplicate code inside the note.

Compile the theory AND ten actual local .mm1 proofs, checking both against
the same public .mm0 specification with the independent reference verifier.
Pin tool provenance, retain a rejected capture bug, and state that examples
and declaration checks are not adequacy/consistency/completeness proofs.
No Rocq sources or CI rules change; retain previous fresh assumption evidence
with byte-identical source checks rather than calling cached builds fresh.

## 2026-10-22 — independent contextual Hilbert proofs and natural-model QIIRT

Keep contextual H+ independent: empty-context axioms, sorted start/weakening,
application, conversion and reductions; no lambda/product constructor and no
native typing premise. Derivation data live in Type, with inhabited data as
the Prop interface. This permits real proof measures without eliminating
original Prop typing into computational data. Prove internal context/start,
simultaneous substitution and empty-context 65/66 equivalence first.

Separate syntactic exposure simulation, its exact schema-type prefix, and
typed arbitrary-derivation exposure. Only the first two are now proved. Exact
I/K/S/P assembly retains its needed family derivations as honest local inputs,
not a theorem that assumes general deduction. Classify the seven long-head
cases, then model shared applications as finite acyclic reference programs.
The checked S six-to-three step is local. Neither ordinary tree size nor
maximum proof height supplies the general shared-measure invariant; do not
relabel it completeness. The note's explicit symbolic-template inclusion plus
Bunder–Dekkers 9.4 gives an EXTERNAL mathematical corollary for the literal
catalogue, distinct from an unproved Rocq original-PTS-to-Hilbert theorem.

Recast the intrinsic algebraic signature using unindexed-in-type Tm and a
recursive tyOf into Sigma Nat (Ty Gamma), retaining rank bookkeeping. Follow
the CPP 2026 natural-model/Ford pattern: explicit equality guards, interleaved
recursive clauses for term paths, and set-truncation coherence. Ordinary Agda
needs explicit typed setoids, not deletion of the quotient. Keep the weak GAT
and exact native-expansion quotient separate; no lambda, eta, quotation or
unchecked artifact eliminators. Available Agda 2.6.0.1 cannot validate the
unchanged 2.8.0 artifact, so label all snippets specifications. Enable actual
minted/Pygments Agda highlighting only in this note's local preamble/build.

## 2026-10-22 — typed algebraic quotients and an explicit 65-shape economy

Specify a genuinely first-order GAT using contextual families, not meta-level
functions Tm A -> Ty. Separate the independently specified weak I/K/S/P
equations from the exact typed-image quotient by original beta equality.
The relative quotient uses original typing at BOTH endpoints and transports
over type equality. Untyped quotienting can mix typable/untypable raw terms;
substituting current HasType for original typing also needs a conversion-
closure proof. Add neither arbitrary Ty-to-Tm quotation nor function eta.
QIIT pseudocode is a mathematical specification, not new Rocq axioms or a
claim of executable Agda. Keep the exact signature together in the PDF.

Check numerical I7/K18/S30 shape catalogues explicitly. Do not omit a closure
case merely to match Bunder–Dekkers' unlisted K17 count. Instead retain the
conservative 66-shape catalogue and PROVE an economical 65-shape calculus:
local K13 is derived by K00 U1 Ua P5(b,c). Substitute its independent Hilbert
derivation for source leaves to obtain exact judgment equivalence. Use a
17-constructor constant datatype, not a proof-bearing exclusion filter.
This reduction does not assert paper numbering or preserve shortness measures.

Catalogue-atom type/exposure closure is now internal and verified. Full
completeness next needs contextual derivations and length-controlled exposure
of arbitrary derived products; do not mistake the atom closure result or
native type correctness for that missing proof. Keep old audits unchanged
and extend the existing CI alias, with fresh assumption output separately.

## 2026-10-22 — concrete Hilbert inference before full completeness

Rename the physical development to CombinatoryLogic-rk as requested, preserving
the stable PTSrk.Combinatory library name. Put the concise LaTeX–Markdown note
and PDF alongside its proofs. Formalization badges use local source links
while the files are unpublished; external Bunder–Dekkers completeness has no
badge and is not made a Rocq axiom. Keep the detailed telescope proposal as
historical research, with a pointer to current status.

Define Hilbert derivations independently of original target typing. Catalogue
soundness is an explicit metatheorem premise, discharged in the concrete
numerical I/K/S plus eleven-product instance. Extract only universe/scheme/
application codes; prove their original typings and forward beta recovery,
including the dependent application type-conversion step. Do not present this
as a new independent typing calculus for the whole extracted-code language.

Represent the product catalogue by eleven fixed shapes with numerical
parameters, not source-term or typing-derivation indices. Verify declared-type
and product-exposure maps literally. Exposure is not eta conversion; general
symbolic fresh-sort replacement is not claimed formalized. P4/P5 also compile
into the existing four-family HasType calculus. Keep complete catalogue
formalization, completeness and further economy as separate obligations.

Add the renamed audit to staged CI without removing stages. Keep fresh
assumption/kernel evidence distinct from cached full-driver coverage, and
preserve historical paths in earlier logs rather than rewriting provenance.

## 2026-10-22 — distinguish an indexed combinatory core from completeness

Use original annotated macro expansions and beta equality. Fixed closed typed
atoms plus application have a uniform type-rank bound, even with all U_i;
FiniteBasis now proves the finite-basis obstruction. Index combinator families
by numbers, with actual type/family syntax passed as ordinary arguments.

The first positive library checks I/K/S/P, a separate optional dependent K,
and an independent mixed typing relation for binder-free subjects. Keep the
type-language and expansion-defined equality boundary explicit. Weak saturated
I/K/S rewriting is only proved sound, not complete or internally type preserving.
No eta, annotation erasure, new source constants or checker replacement.

Separate the external complete supersorted Hilbert catalogue from the proposed
smaller telescope basis. A naive application compiler needs representations of
inferred domain/codomain families that are not guaranteed smaller inputs; do
not conceal this recursion gap in indices or premises. The next constructive
route is explicit uniform compilation of the finite auxiliary catalogue.
The independent library depends on the kernel and normalization rank theory,
not on arithmetic, self-interpretation or set semantics. Preserve those ongoing
developments and their CI work; keep focused audit evidence distinct from full CI.

## 2026-10-22 — move varying runners into a fixed closure interface

Distinguish a common execution head from a common PHOAS constructor algebra.
Package the actual normal faithful program together with its normal executor,
using an existential-style Church closure. Exact-rank function padding bridges
the non-cumulative sort bounds. For fragment k the common head has type-sort
k+10 and takes a padded normal result type, closure code and fixed forcing
argument. The full spine is originally typed after type instantiation; do not
claim a forcing eliminator for arbitrary R:U_(k+1). Normalize only source type
annotations needed by this wrapper, never source t or its execution. Retain
the underlying capped theorem's separate literal type-program recovery.

Internal certificate reification is not obtained by wrapping the external
quoter. The closure code type is inhabited iff its result type, by explicit
original terms with a beta roundtrip. Hence accepted-code reification into
Code(Bottom) contains soundness, and cannot be taken as its own premise.
Keep independent code/domain/trace predicates and all admitted witnesses.
Prove the exact impossibility for unbounded literal recovery from fixed
bounded-literal numeric data; do not conflate it with Bottom-only internal
consistency. Use a finite bank of actual sort literals for bounded reification
leaves. External bank selection and internal numeric selection are distinct.

## 2026-10-22 — specify internal consistency before formalizing it

Keep the self_consistency directory documentation-only until independent
source calculi and actual proof modules exist. Its target includes the exact
certificate checker, trace predicate, arithmetic domain and interpretation;
external PTS normalization is not itself a derivation of that sentence.
Retain the draft's resource-separation/tagged-active-evaluation route to EA
bounded soundness, with explicit certificate-size and proof-history bounds.

Distinguish higher-order H^omega interpretation plus external Lemma 3.11
from the draft's first-order H plus Corollary 5.3. Do not infer a direct
higher-order interpretation from the existing R interpretation. Keep the
external transfer boundary visible without new axioms; a concrete transferred
source proof could instead be checked independently.

For the direct route, admission of codes must be defined independently of
checker rejection or the desired theorem. Internal reification must connect
the actual trace predicate to codes decoded at Bottom. A common numerical
rank bound, one head per fragment, and internal quantification over budgets
are separate obligations. Consistency needs no raw fidelity tag or whole-source
literal recovery. Test comprehension and internal reification early, alongside
the shared certificate/arithmetic work; no CPS formalization is required.

## 2026-10-21 — port full quotation at a caller-fixed budget

Keep the verified uncapped quoter/cost and extraction endpoints unchanged.
The capped port reuses the original local state, independent derivation data,
typed views/substitution and package theorems; separate plan/alignment/recursion
modules instantiate actual capped allocation. The bound on local binder ranks
is an execution invariant discharged by initial state, renaming and bounded
source-domain pushes, never a target-quotation premise.

State fragment coverage with k fixed before choosing the source. Membership
requires independent original derivation data whose pruned formation/literal
quotation budget is <=k; it does not mention target programs. quote_at runs
at that supplied k, and every_bounded_original combines full recovery/fidelity
with the common rank bound. Do not substitute each term's computed budget for
the fragment parameter in a purported uniformity theorem. Open coverage uses
annotated closure and its budget. Do not identify this budget with a semantic
redex bound, or bounded actual sort indices with cumulativity or one fixed head.

Large exported Rocq module aliases duplicate compiled environments. Expand
aliases into qualified references in the new fragment/capped modules; retain
the mathematical definitions and proof contracts. No CPS work in this port.

## 2026-10-21 — distinguish bounded interpreter ranks from one fixed head

Investigate genuine bounded-rank fragments with unbounded syntax size. A bound
on conservativeRank includes node count and therefore reduces to finite syntax;
that observation does not solve the intended problem. Nor does encoding a plan
as one natural-number index supply uniformity.

Keep the published full-source quoter unchanged while developing the capped
allocator independently. Its exact acceptance predicate adds a formation-rank
guard; it preserves original realized equalities within that cap. Local alignment
carriers have rank zero, so actual requests under bounded source-directed
telescopes have a size-independent field-rank bound. Prove the actual base bound,
arbitrary capped-layer preservation, typed normal interpreters and a common
type-sort bound. Do not claim source coverage before porting recursive quotation,
or use cumulativity to equate distinct actual sort indices.

Scope the negative result to finite LITERAL catalogues of fields. Arbitrarily
long rank-zero telescopes already produce infinitely many accepted normal
rank-two fields. Finite polymorphic coherence schemes, ordinary represented
environments and other rank-uniform interpretations remain possible routes.
The next mathematical interface must address varying signatures, not only rank
arithmetic. No CPS translation is part of this work.

## 2026-10-21 — optimize enumeration and distinguish plan bounds from uniformity

Preserve the full original-source theorem while improving its executable inputs
and allocation. Replace depth-sized syntax followed by node filtering with
direct exact-node generation; prove complete membership agreement. Reject
ill-typed carrier/operand/telescope candidates before expanding their Cartesian
products, while retaining original typing and actual filled-endpoint conversion
as acceptance criteria. Changed enumeration order may change slot numbers;
old byte-identical quotes are not a compatibility contract.

Prune conversions only when endpoint types are literally equal. Preserve the
annotated source judgment and prove idempotence and final quotation invariance
under arbitrary redundant wrappers. Do not describe this partial normalization
as full derivation-independent quotation. Prove costs of the ACTUAL output plan,
not just a free-standing numerical recurrence. Infinite identity-application and
conversion-detour families show unbounded current plan lengths at fixed ranks
and even fixed final judgment. Scope those negative results to this algorithm;
they do not prove impossibility for alternative rank-only interpreters.

Maintain a separate obligation ledger instead of reintroducing the historical
development narrative into the concise paper. The elementary compiler/numeric
reifier is an independent route, not an unfinished premise of the completed
PHOAS theorem. Runtime timeouts are evidence of the implementation's current
limits, not failures of the kernel-checked existence/recovery theorem. CPS
formalization is explicitly excluded from this continuation.

## 2026-10-21 — present the final interpreter without development history

The research note is an exposition of the completed numerical-plan family,
not a chronological proof log. State the full theorem early and explain only
the code interface, equality repairs, syntax tag, evaluator and six-rule
quotation argument needed for it. Retain the complexity motivation briefly,
the fixed-head obstruction with its exact scope, and the substantive
Brown--Palsberg/CPS comparison. Intermediate encodings, canonicalization and
auxiliary-law investigations remain available in source/history and the
development README; they need not be reproduced in the paper. Preserve
annotation normality, independent source data, original typing, numerical-plan
non-uniformity and the boundary between proved interpretation and open CPS.
No formalization change accompanies the editorial reorganization.

## 2026-10-21 — distinguish indexed unquotation from the deep CPS benchmark

Call the completed result a Brown--Palsberg-style numerical-plan-indexed
strong unquoter. Do not identify the varying family head with the paper's
fixed polymorphic unquote, or cross-index self-interpretation with same-index
self-application. Raw annotated fidelity is not canonical derivation-independent
quotation. The full-dependent identity interpretation does not already supply
the paper's alternative algebras. Its CPS operation returns a CPS program,
not necessarily a new syntax code, and its semantic correctness is explicitly
left unproved in the paper despite implementation/type-checking/tests.

CPS feasibility needs original rank calculations AND dependent algebra laws.
Continuation types inhabit computably higher ranks, and simple-type CBN clauses
are available on paper; their ranks can grow with arity at fixed source type
rank. A direct substitution fails the present decoder sorts and product laws.
Checked equality layers are realized at identity, not universally valid under
arbitrary interpretations. Non-convertible endpoints alone do not prove their
internal equality type uninhabited. The displayed CBV example rejects a naive
beta-conversion-preserving recipe only. Do not turn any of these observations
into a universal no-CPS theorem. Keep external derivation-directed translation
plus re-quotation separate from an actual internal PHOAS fold. No proof code or
PTS rule changes are made for this discussion; new calculations are paper-level.

## 2026-10-21 — full-source numerical-plan interpretation constructed

The completed structural source quoter, not a general no-go, is the positive
outcome. RecursiveQuotation handles every original rule without a target
quotation/coherence hypothesis. Its decisive separation is the literal typed
constructor view from a possibly coerced root cache. Actual application repairs
both independently recovered roots with exactly two complete checked numeric
layers, then structurally substitutes the codomain view. Conversion quotes its
already supplied formation child, not arbitrary untyped zigzag intermediates.
Terminal sort-to-code repair is nonrecursive, avoiding the U0:U0 cycle.

FullDependentInterpreter computes the initial budget and state from independent
Type-valued derivation data. Original Prop typing is used only to prove inhabited
data/coverage in Prop, never as a computational source. All-source theorem
contracts include original typing, full normality (annotations included),
literal source/type recovery and faithful program injection across derivation
choices/signatures. SourceClosure covers open inputs by original annotated
closure and ordinary variable application; open fidelity has a common source
scope. Arbitrary originally typed contexts require original wf, as before.

The external family indices are tag rank, source-interface budget, finite
numeric plan and result rank. The represented type is ordinary P; the term
program is ordinary Q. No source type, syntax or typing derivation is an
interpreter-family parameter. Numeric plans contain only length/node/literal
budgets, and their actual signatures enumerate all independently accepted
equality fields at those budgets. Nevertheless the plan may grow with source
syntax: do NOT call this rank-only fragment uniformity or assert efficient
enumeration. Each typed family member is itself within closed source coverage
at some possibly different numerical index, not necessarily its own index.

Proof-erased OCaml execution of the ACTUAL closed U0 path succeeded, including
the plan and normal raw/closed type/faithful programs. It is one leaf regression,
not all-source experimental evidence or a direct Rocq vm_compute guarantee.
Standard extraction's opaque-body warnings and dependent erasure are retained
in evidence; no new Rocq source axiom/unsafe cast was introduced. Final fresh
audit and full CI now pass:2229closed self-interpreter reports plus unchanged
upstream normalization, recursive kernel/pristine/frozen-source checks,
110stable manifest entries and226/226CI stages. The completed positive result
does not settle rank-only uniformity. The user subsequently authorized commit
and push; the newest STATE entry records the selected publication scope.

## 2026-10-21 — faithful actual programs and literal local scopes

FaithfulProgramDecoder packages the actual dependent PHOAS program together
with a normal raw HOAS annotation tag. The interpreter selects the PHOAS
program and then executes it using the original dependent decoder; it never
selects a precomputed semantic source value. This differs materially from
the earlier weak full interpretation. Generic selector/package lemmas are
reused, not its normalization-based payload construction. The tag proves
literal annotated syntax injectivity even across different signatures;
normality gives conversion injectivity. It does not supply source coverage.

LocalQuotationSpine uses snoc scopes n+base, so a local binder has literally
the original source scope S n. Growing the global signature preserves the
same literal source context, not its normalized or filled approximation.
The existing cons telescope is an allocation adapter only. LocalSpineNaturality
compares closed Pi syntax to prove its renaming agreement; proof-only scope
casts never become object-language primitives.

SourceQuotationBudget traverses the supplied Type-valued original derivation
and context data, bounding every recursive child and explicit/literal rank.
Original Prop typing has coverage, not forbidden elimination to executable
data. FullQuotation's numeric plan is idle/request/compose, evaluated with
literal intermediate realized signatures. Flattening recovers a vector of
numeric budgets. This avoids equality casts between dependent list-fold
states. No rank-only quotation-family or elementary cost bound is claimed.

Practical proof engineering: exported module aliases duplicate large Rocq
environments. Mechanical expansion of qualified names is permitted after
checking no consumers use the nested alias API; refresh hashes and checks.
This changes no original theorem or proof obligation. FullQuotation's first
successful alias-free artifact is21KiB, versus184MiB for the earlier aliased
QuotationJudgment environment. Local Module is rejected by Rocq9.2, so is not
a supported alternative. Completed caches may be cleaned only with exact
validated paths and separately retained verification logs.

## 2026-10-21 — executable quotation views and equality-only realized layers

The active user request is to reach a full dependent PHOAS interpreter or a
genuine impossibility result. Neither is proved. Existing uniform-head,
literal-ceiling and homomorphic-conversion obstructions remain restricted.

Arbitrary open-body recovery and concrete uniform-field application now use
literal source annotations and independent original typing. Their forward
recovery and guarded normality are separate. SourceValidity computes actual
result-type formation from supplied original derivation/context data, but a
quoter must NOT recurse naively on its generated result-type derivation:
application substitution can enlarge it, and U0:U0 gives a terminal-sort
cycle unless sorts are handled directly.

Retain literal source constructor views separately from target caches.
QuotationTree performs actual dual-scope substitution: a variable hit takes
the replacement tree's source shape but preserves the literal substitution
of the old target cache. Its Pi view gives children, NOT an equation between
the cache and their product code. NormalNeutralSubstitution proves exact
full-normality preservation by normal non-lambda replacements, annotations
included. Typed child/view compatibility is now constructed by QuotationCache,
QuotationViewRenaming and QuotationViewSubstitution. A term shape retains
Pi children independently of whether the root is used as a type. Variable
substitution may expose a Pi; original sort uniqueness aligns its rank with
the independently substituted cache. Direct codomain instantiation returns
literal B[u] and literal cache Bc[q], without quotation re-entry.

Investigate an acyclic equality-only signature extension as an alternative
to generating all coherence from a small fixed vocabulary. An equality may
be allocated only AFTER both endpoints have independently proved original
typing and their actual identity fillings are already convertible. Never
allocate an arbitrary semantic-value field. RealizedEquality constructs a
normal reflexivity realizer; ContextualEqualityRealizer closes it over a
dependent telescope and normalizes only this eraser program. A proved
lambda-spine invariant shows that full application returns the literal
payload unchanged, even with nonnormal domain annotations. This is not
external normalization of the quoted semantic payload. The global allocator
abstracts local dependencies back to the preceding closed signature.

Uniformization must enumerate independently checkable bounded syntax, not
"fields which make the desired quotation succeed." OriginalTypecheck is a
total metalevel computation with soundness AND completeness for unchanged
Typing.typ in original well-formed contexts; it does not replace that
judgment. BoundedSyntaxEnumeration enumerates original annotated terms with
explicit node/literal bounds. A layer may refer only to its preceding base
context, enabling an acyclic finite-DAG embedding. Thread a single realized
signature sequentially through source recursion: each repair appends the
WHOLE checked layer at computed numeric length/node/literal budgets. An
external finite vector of those numeric triples determines the signature;
no source syntax or derivation occurs in that index. This avoids merging
separately constructed signatures. The effective recursive coverage theorem
remains to prove. This candidate introduces
syntax/layer bounds; it is NOT yet a decoder uniform on a rank-only fragment.

The ordinary dependent P/Q decoder is now implemented in
DependentProgramDecoder, using TelescopeInstantiation to retain ambient
P/Q variables beneath the filled signature. It is originally typed at
Pi P:TyProg. TmProg(P)->Result(P), with a computed exact formation rank,
normality from normal signature/fill guards and literal closure recovery.
Its represented type is an ordinary argument; the external signature's C/E
must still be selected uniformly by the numerical family. This generic
packaging theorem is not an all-source quoter and does not hide one in its
premises. Fixed-signature closure injectivity does not prove full quotation
injectivity; that must track the finite source-constructor tree separately.

For the eventual closed interface, prefer an ordinary represented-type
program parameter P : Pi Sig.C_s and term program Q : Pi Sig.El_s(P Sig).
The fixed indexed decoder applies the actual identity fill to Q; its result
type El_id(P id) recovers the original source type. This avoids silently
indexing the decoder by a full source derivation or assuming that all
derivation-specific type caches coincide. P must itself be constructed as
a normal code program, not supplied as an unquoted semantic type/value.

These decisions do not assert global quotation, injectivity or full original
coverage. Original calculus, frozen libraries and prior results are unchanged.

## 2026-10-21 — contextual beta families with syntax-free finite indices

Realize the SPECIFIC cast-beta equation over an entire dependent telescope,
not a rule lifting arbitrary pointwise equality. ContextualTelescope retains
literal annotated lambdas/products and independent original formation.
ContextualBeta forms equality of the complete lambda closures. Its identity
witness is independently typed reflexivity; only its TYPE is converted using
proved endpoint reductions. No subject expansion, eta, cumulativity or
function-extensionality assumption is introduced.

TelescopeBetaFamily quantifies A, B, f and u over any supplied telescope.
Its identity program uses plain reduced annotations, with direct typing and
full normality proved separately. An extra abstraction over actual normal
domain-family parameters makes UniformContextualBeta depend externally only
on the rank vector and a,b,d. Do not index the finite field list by concrete
domain syntax. UniformTelescope generates neutral domains Xi applied to the
previous variables, with actual original formation, normality and exact
substitution naturality. UniformTelescopeRecovery computes lambda-closed
parameter values from every independently formed concrete telescope and
proves their TypedSub plus annotation-wise recovery. The exact exported
closure corollary ends in U_s; arbitrary open-body/lambda transport through
the accumulated scope remains a separate integration task.

Keep LENGTH and RANK bounds distinct. ContextualBudgets proves that closure
rank1 permits arbitrarily long zero-rank vectors. Enumerate all vectors of
length <=L and entries <=k, then triples a,b,d<=k. TelescopeBetaSignature adds
exactly (sum j=0..L (k+1)^j)*(k+1)^3 genuinely polymorphic fields over the
unchanged finite local-beta signature. Original wf/normality, exact lookup,
actual closed normal identity values, TypedSub and closed package/run are
proved, with declaration formation rank <=k+3. This numerical upper bound
does not assert a cumulative typing rule or a sufficient translated-source
budget. Descriptor coverage is not full source quotation coverage.

Retain the explicit one-binder ContextualBetaFamily/Signature specialization
and its local input-syntax/conversion injectivity. RealizedSignature separately
packages independently supplied closed typed implementations, without
assuming the desired source quoter. The global context/type/term translation,
source-substitution/conversion coherence and strong full-PTS quotation remain
open; existing raw-HOAS/STLC fidelity is unchanged.

## 2026-10-21 — predicative graph evidence and restricted binder congruence

Keep equality predicate levels explicit. IndexedEqualityLevels lowers/reverses
Eq_(max(a+2,d+1)) on A:U_a to Eq_d using originally typed equality motives;
join lowers one forward witness and reverses the other. For type equality
on U_c, the carrier sort is ZERO, giving input c+2 and output c+1. These
constructions are not cumulativity, arbitrary-level lowering or same-level
symmetry. Guarded normality must retain non-lambda evidence hypotheses.

Use synchronized graph equality for dependent application: quantify over
P : Pi x:A. B x -> U_d and relate P u y to P v z. Its original sort is
max(a+2,b+2,d+1), and dependent congruence needs input equality at the SAME
predicate level d. This does not establish equality with an independently
chosen transport. TarskiGraphBeta uses the actual finite beta field through
fixed-fiber congruence. The decoded-family beta reduction converts the
predicate application's type; no endpoint typing is extracted from Eq.
Actual identity filling recovers literal graph reflexivity, retaining the
substituted domain and lambda-valued fiber. Do not eta-contract that fiber
or assert normality of its graph certificate.

BinderCongruence deliberately uses a single common map and an equality
outside the binder. The map body may depend on both parameters, but its
binder domain/codomain are fixed with respect to the outer parameter.
Product-code congruence uses the actual constructor and keeps annotations.
This supplies a useful restricted case, not arbitrary lifting of pointwise
evidence to function equality; its administrative beta redexes are not hidden.

SourceSubstitution transforms supplied Type-valued derivations by structural
replacement and renaming, including annotations and exact result types.
Variable evidence is independently supplied derivation data. Its equivalence
with original TypedSub is propositional inhabitation, not Prop-to-Type
extraction. It constructs literal beta-contractum derivations without a new
wf restriction; arbitrary-step computational inversion/preservation and
target quotation-substitution coherence remain separate obligations.

For the next binder step, investigate the SPECIFIC cast-beta equation under
a full dependent telescope, rather than assuming arbitrary function
extensionality. Literal identity endpoints suggest reflexivity as a candidate
implementation. This is a proposal only: prove original formation, annotation
normality, contextual closure and sufficient telescope-length/rank-vector
budgets before advertising a finite interface. Rank alone has not been shown
to suffice. Full dependent quotation/recovery/fidelity remain open. No original
kernel, NormalizationComplexity or frozen ZFC source was changed; this
continuation performs no commit/push/index mutation.

## 2026-10-21 — executable source joins and finite internal beta fields

Keep source evidence separate from target quotation. FullSource gives
Type-valued data for EXACT original steps, forward reductions, unrestricted
conversion zigzags and all six typing rules. Its inhabitation iff original
relations is propositional, including typing in arbitrary original contexts;
do not extract data from opaque Prop proofs. Literal/rule ceilings are
computable but do not yet bound every inferred semantic rank or establish
an adequate target palette.

Do not attempt to translate arbitrary untyped zigzag intermediates.
FullConversion computes structural forward traces for the existing greedy
normalizer and compares annotated endpoints. Success is always sound;
normality/completeness and every-stage original typing use original wf and
typed endpoints. CanonicalSource traverses SUPPLIED derivation data, replacing
conversion fields by computed forward joins without changing literal source
indices or annotations. Its failure branch uses original validity only to
derive False, never to select computational ranks from Prop. Certification
is an output theorem, not a strengthened source-domain premise. Every original
typing in a well-formed context has certified canonical data. This still does
not generate internal equality evidence or a target quotation.

ScopedTarski lifts smart Abs/App, dependent binders, sort quotation and
code/term views to arbitrary independently typed signature embeddings. For
concrete spines, extend_code constructs the child context/environment and
lifted identity fill; nested_binder_typed uses precisely this child. Original
typing, normality, exact renaming/weakening and local fidelity are retained.
Literal substituted-annotation recovery and a separate decoder-contraction
corollary remain distinct. These interfaces now compose at arbitrary depth,
but represented domain/family/body inputs are still independently supplied.

Add finite beta-law ARGUMENTS, not a new conversion rule. TarskiBeta's
four-argument field states Eq_d(El_b(Bu),App_e(Abs_e f,u),fu) with the actual
old casts. Its formation rank is max(c+1,max(b+2,d+1)), c=max(a+1,b).
Construct the closed normal identity witness independently and prove typing
at the literal specialized field type and four-application reflexivity
recovery. The old product law alone is not claimed to produce this evidence.
TarskiBetaSignature adds (k+1)^3 declarations to the unchanged TS signature;
wf/normal context, bounded lookups and actual TypedSub are constructed.
Its inherited environment admits scoped smart typing/normality. Its own
fill equations do not automatically instantiate concrete-spine recovery.

Next prove INTERNAL reduction/substitution coherence under dependent binders,
not merely local beta at applications. Pointwise family evidence is not
function equality; neutral casts still do not beta-cancel, and there is no
eta or cumulativity. Preserve existing raw-HOAS/STLC syntax injectivity and
prove a separate full translated-source fidelity theorem when the translation
exists. No original kernel, normalization or frozen ZFC source was changed.
No commit/push/index mutation is part of this continuation.

## 2026-10-20 — smart dependent binders and an explicit cast boundary

Keep universe codes and represented terms distinct. The finite universe law
points from El0(u_r) to C_r; code-to-term uses its backward cast and term-to-code
its forward cast. In particular, representing the original U_r:U0 uses law ZERO
on u_r:C0. TarskiSorts proves actual normal closed sort quotations, direct
identity-application typing and literal recovery, uniformly over bounded labels.

Carry the finite signature through independent original dependent extensions
using a typed variable renaming. TarskiContext's concrete spine computes both
the instantiated context and the actual identity substitution, lifted at every
binder to retain fresh variables. It derives wf and TypedSub; neither is a
target premise. Generic operations accept arbitrary terms in the new scope,
not just renamed signature-scope inputs. Abstract declaration normality is
separate, and identity specialization need not preserve context normality.

Repair the local annotation problem by smart application to the fresh variable:
bound_apply(lambda D.b)=b, otherwise bound_apply(B)=(shift B) var0. This is
actual beta contraction, not eta or annotation erasure. TarskiBinders proves
normality, exact renaming and ONE-WAY substitution reduction. Do not assert
literal substitution naturality: replacement may turn a variable into a lambda.
The smart decoded product reuses the same actual finite law field by original
conversion. Abs/App typing and normality no longer require a separately normal
decoded annotation. Identity recovery eliminates the whole cast, so it does
not depend on the false literal smart-substitution law.

The concrete lambda-family binder takes independently typed family/body inputs
in the original extended context. Its local typing, full normality and recovery
are checked. The recovery endpoint retains the literal substituted decoded
domain annotation. Fixed-index local input/conversion injectivity follows
because the full family remains in the neutral law application. Do not extend
this to an unconstructed full source-derivation quoter.

TarskiRoundtrip proves a precise boundary for every external c: in an actual
wf context S,T:Uc,e:Eq_(c+1)(Uc,S,T),x:S, the neutral cast roundtrip and x
are typed, normal, distinct and nonconvertible. Adding K:S->U0 gives the same
failure at actual dependent type indices. Reflexivity-specialized roundtrips
still recover x. This refutes silent beta-cancellation of these casts, NOT
all object equality witnesses or full dependent PHOAS. A future finite beta-law
extension must independently construct its identity witnesses and still solve
binder/family congruence; merely raising predicate ranks does not add cumulativity.

The four modules pass the fresh 646-report aggregate, recursive kernel/pristine
checks and all 226 full local CI stages. Continue with generated source conversion
and substitution coherence; the smart local binder resolves one normality gap,
not the full derivation-directed translation. Preserve existing raw-HOAS and
STLC source-syntax injectivity. Keep this continuation uncommitted absent a new
publication request; no index, commit, remote or unrelated development was changed.

## 2026-10-20 — finite dependent signature with actual typed identity fill

Assemble six finite original context layers: carriers, decoders, universe
codes, universe laws, product constructors, product-law families. Each
layer's signatures live at a fixed EARLIER base scope; generic block/fill
helpers perform explicit weakening and typed instantiation. This avoids
postulating an algebra record or infinitely many fields. Use r<=k+1 for
carriers and a,b<=k for product pairs; c=max(a+1,b)<=k+1 then suffices.
Do not require closure under products for every available carrier rank.
Row-major pair enumeration gives exact width 4(k+2)+2(k+1)^2. Keep an
independent sufficient literal ceiling for intended source universes.

One law family Pi A:Ca.Pi B:(El_a A->Cb).product_law A B covers all
represented families for that rank pair. Its sort is c+2, absorbed after
the two binders. Construct its actual closed normal identity inhabitant
as lambda A:Ua.lambda B:A->Ub.reflexivity at Pi x:A.Bx, using proved
original conversion to the abstract-signature instance. Prove fill_typed
by actual field inhabitants, not a premise that the desired substitution
exists. This is now checked, including all inherited universe fields.

Applied operations obtain evidence from their finite law field rather than
a new law premise at each use. Actual identity substitution beta-recovers
literal replaced inputs and preserves existing redexes. For normality,
retain the NORMAL DECODED ANNOTATION premise: normal B alone need not make
B x normal. Generic telescope close/run preserves typing/normality/syntax
and provides administrative computation, not a quotation for every source.

IndexedCoherence supplies homogeneous composition and ordinary NONDEPENDENT
map congruence without raising predicate rank. Reflexivity equations are
literal beta reductions; arbitrary-evidence identities hold after motive
and argument application, not eta contraction. Do not mistake these laws
for dependent function extensionality or generated source-conversion
coherence. The latter, particularly under binders, is the next construction.

The five new modules pass a fresh 527-report aggregate and full 226-stage
CI, with unchanged upstream inventory/core/ZFC and no unsafe checks. Keep
this continuation and the preceding local Tarski milestone uncommitted
unless publication is requested; no new Git mutation is authorized here.

## 2026-10-20 — actual Tarski identity laws and closed transport programs

The proposed local route is now implemented, not assumed. Keep semantic code
carriers C_a:U0 and El_a:C_a->U_a separate from faithful homogeneous HOAS
syntax. The product interface Pi A:C_a.(El_a A->C_b)->C_c has rank a+2;
the decoded dependent product has rank c=max(a+1,b). Use an actual Leibniz
law Eq_(c+1)(U_c,X,Y):U_(c+2). Both arrow motives X->T and T->X have the
required rank, and id_X constructs forward/backward casts directly. Close
these into normal original PTS programs with type sort c+3. Never infer
application typing by subject expansion.

Construct the identity law itself as reflexivity at the common product
reduct, using proved original beta conversion. The identity constructor and
universe witnesses are originally typed normal terms at every external rank.
Specialized Abs/App return the LITERAL f/f u; this avoids an eta-expanded
result without introducing eta conversion. Generic laws remain explicitly
typed inputs; their independent identity realization is not a global
quotation-coherence assumption. No semantic payload or assumed normalizer
is smuggled into these operations.

Retain the precise limitation: local normality of neutral casts assumes
normal annotations and does not normalize every represented dependent
family. Arbitrary proof-headed casts do not definitionally cancel. The
checked EtaBoundary shows pointwise beta agreement need not give beta
conversion even at dependent indices in a valid context; it is not a
general nonexistence result for internal equality witnesses or PHOAS.
Next assemble a finite palette and derive actual coherence from source
derivations, preserving separate raw syntax injectivity. The local milestone
is verified with 418 closed reports and full 226-stage CI, not a completed
full-dependent evaluator. Its seven sources are frozen during the audit.

The pending ordinary publication completed at e822cd6 before proof edits
resumed; local and origin/main agree. Keep this subsequent continuation
uncommitted unless publication is separately requested. Preserve all
unrelated existing changes and historical evidence.

## 2026-10-20 — next PHOAS direction: Tarski codes and explicit transport

Following canonical publication, investigate finite rank-indexed code carriers
C_a:U0, El_a:C_a->U_a, universe codes and dependent product codes. Supply
actual object-language Leibniz transport laws, with closed identity-specialized
inhabitants, rather than assuming definitional equations for arbitrary abstract
families. Product constructor type has rank a+2; its decoded product rank is
c=max(a+1,b). A product equality at predicate level c+1 supports both cast
directions using arrow motives and id, with law-type rank c+2.

Predicative same-level Leibniz symmetry is not silently available. Likewise,
pointwise propositional equality of family outputs is not host-function
equality, and generic casts do not definitionally cancel. These are remaining
global coherence questions, not local operation impossibility. No eta,
extensionality axiom, semantic-payload projection or assumed quotation theorem
may be introduced to solve them. Implement the actual local terms and identity
beta laws first. Source implementation waits for the user's requested push;
at this checkpoint it is blocked in macOS Keychain, with no new proof edits.

## 2026-10-20 — full-PTS canonical contexts and hereditary type indices

Use full-PTS normalization constructively to separate faithful syntax from
conversion-canonical type codes. Extend the automatic bound to open contexts
by scanning maximum declaration literal labels and node counts. The resulting
normalizer consumes syntax only; original wf/typing prove correctness rather
than being strengthened with a promised normalization result. Instantiate the
existing normalization-stage cost account without inventing scan/code costs.

Use HEREDITARY substitution: normalize after replacing variables. Ordinary
substitution of normal entries into a normal source type can create a redex;
the concrete f U0 / f:=lambda X:U0.X regression is checked. Prove normalized
entries remain actual original TypedSub, converting their dependent lookup
types as well. Derive identity/composition and normalized term/result-type
typing using original validity's exact sort, never cumulativity.

Normalize original context declarations while retaining literal term/type
syntax in the typing-transport theorem. Construct original wf and identity
TypedSub in both directions from the Type-valued original wf witness, rather
than extracting computational ranks from Prop. Prove normal declarations,
idempotence and actual original context/index reductions.

CanonicalTypeIndex produces closed homogeneous HOAS C(nf A), not a source type
or an internal El operation. Its equality is scoped-syntax beta conversion,
not denotational equality across arbitrary environments. Keep faithful C(t)
separate: concrete convertible types have distinct C and identical J, and C
need not be convertible to J. This evades the limited shared-map obstruction
but does not provide an object dependent interpreter by itself. The remaining
step is actual typed reification and represented-family construction/coherence
inside PTS. Do not claim full strong PHOAS from metalevel canonicalization.

Publish the prior snapshot and requested finished-doc merge in an isolated
checkout, excluding unrelated BZC sources/logs. Real merge 64864e3 and verified
publication b6c81d1 are pushed to main. Preserve the dirty original worktree
byte-for-byte when synchronizing branch/index; do not stash/reset its files.
Keep the new canonical continuation uncommitted unless separately requested.

## 2026-10-20 — finite indexed PHOAS and explicit dependent coherence boundary

Close the independent STLC prequotation over a finite actual original PTS
telescope. Use one ground variable, families F_0 through F_(k+1), and Abs/App
handlers for all a,b <= k. The extra family is needed for the unused boundary
pairs whose arrow rank is k+1. Polymorphic handlers cover infinitely many
source type shapes without an infinite context. Define an executable quote
from independent Type-valued derivations and prove coverage from the separate
source relation. Do not replace original typing by that relation.

Realize the finite identity substitution by an actual closed PTS decoder,
with its ground-type abstraction inside its body. Prove direct typing of
all sequential applications from original typed substitutions, not by subject
expansion. Strong recovery returns the unreduced source, including annotations;
no normalized semantic payload is attached. Retain normality and syntax-level
injectivity of the code separately, including comparison by beta conversion.
The decoder indices are k AND the full external simple type A. State this
explicitly rather than calling it rank-only. Code/decoder sort existence is
checked, but do not advertise an unproved exact numeric sort formula.

Construct genuinely dependent local handlers independently. Their codomain
family is B:F_a(A)->U_b, not an untranslated B_0:A->U_b. Original typing and
identity recovery of these operations do not solve recursive translation of
that family. Under the candidate literal-sort convention, bind a separate
El_b:F_0(U_b)->U_b; prove its formation and identity instance, but never assume
the abstract operation has the definitional conversion laws a quoter needs.

Record a precise, limited no-go theorem: a normal syntax-injective map cannot
also preserve source beta conversion on a domain containing the two explicit
small convertible types. A second conversion-preserving index map does not
help if it is required to agree pointwise up to beta with the syntax code.
This is NOT an impossibility theorem for arbitrary dependent indexed PHOAS.
Distinct semantic indices and faithful syntax codes remain a live direction.
Do not conflate Church-style algebra-parametric object syntax with a native
Rocq PHOAS datatype or assume parametricity/no-junk for arbitrary inhabitants.

Keep all changes in the separate SelfInterpreter library and exposition.
Original PTS rules, normalization infrastructure, arithmetic/set models and
CI stages need no change. Complete the finite STLC result and report the
remaining full-dependent obligation honestly; preserve the separate full-PTS
weak semantic-payload construction without presenting it as pure evaluation.

## 2026-10-20 — complexity route and full-PTS weak interpretation

Make the user's positive complexity argument the introduction of the
self-interpreter note. The checked fixed-redex-bound normalizer is elementary
for each external budget and covers all original typed syntax; the automatic
closed bound includes literal labels and node count. The manuscript's
non-uniform elementary representability theorem is not yet a checked Rocq
compiler. State numeric self-reduction conditionally on that theorem and
elementary serialization, without adding an axiom. Its rank cost comes from
an explicit elementary program, not merely extensional classification. Record
the manuscript modulus callback correction r f x (not r X f x); do not
silently certify the rest of the displayed informal construction.

Implement full-PTS normalization-to-HOAS externally first. Canonical codes
identify beta conversion, not literal source syntax; preserve the raw-HOAS
quoter and its exact fidelity independently. Normalization-stage cost and
HOAS output-size bounds are different measures, not a complete serialization
runtime. A native syntax transformation is not an object-language program.

Prove the independent literal-generation obstruction: raw quote r t has
maximum literal r, beta cannot manufacture larger sort labels, and all U_k
are normal of redex bound/type rank zero. Thus those two indices alone
cannot support unquotation of current raw codes. A source literal ceiling,
the conservative bound containing it, or literal-bearing semantic arguments
are outside the obstruction; their sufficiency is not thereby proved.

Construct a full closed WEAK interpretation by pairing nf(t) with the
faithful raw HOAS tag in a normal Church-style packet, at normalized type
nf(A). The actual indexed closed decoder projects the payload in five beta
steps. Original validity supplies the exact A:U_s; no cumulativity or
elimination of an erased Prop witness into a computable rank is asserted.
Normalizing the type is essential to full annotation normality. Retain
syntax-level injectivity by the original tag, even across differing supplied
source types; do not claim fidelity of those supplied types/derivations.

This endpoint covers every closed original dependent typing derivation but
does NOT evaluate the HOAS tag and recovers only nf(t), convertible to t.
Describe it as normalization-assisted weak semantic-payload interpretation,
not Brown--Palsberg strong unquotation or pure HOAS evaluation. Internal
elementary compilation, typed adapters and dependent reification remain
open, as does the separate finite closed source-indexed PHOAS package.
No core PTS rule, arithmetic/set development or CI stage changes are needed.

## 2026-10-20 — expositions for completed development groups

Provide one native LaTeX–Markdown exposition per finished AI-assisted
development group, including shared arithmetic infrastructure. Retain useful
Markdown navigation READMEs and link source/PDF. The handwritten kernel and
ongoing BZC/self-interpreter research are not newly finished work. Preserve
the entire frozen PR #1 ZFC_model directory: its new exposition lives at
docs/developments/ZFC_model. No Rocq proof sources or rules are changed.

Use a shared minimal development preamble and the existing Markdown runtime.
Build all five documents in fresh temporary directories, validate every log,
and publish PDFs only after all pass. Compilation cannot detect every
malformed math fence: inspect PDF text and representative pages too.
Describe actual public statements and explicit premise boundaries, especially
effective witness search, supplied-model soundness and external STLC hardness.

Cleanup removes only disposable bytecode, solver cache and parser sidecars,
with an ignored local recovery copy and ignore rules for regeneration.
Preserve tests, historical proof evidence, provenance archives and unrelated
user work. New bulky raw logs stay under _build; a concise tracked command
report and hashes provide continuity. Record the concurrent excluded
self-interpreter CI failure separately from successful finished-library audits.

## 2026-10-20 — replace raw AST binders by HOAS; separate indexed PHOAS

The user requests replacing the earlier Church AST with typed HOAS and an
independent Brown--Palsberg-style PHOAS investigation. Preserve the old
uncommitted first-order sources as an evidence patch, then replace the
three existing ChurchSyntax modules in place. All raw source constructors
remain covered, including annotation syntax. Variables use an environment,
and product/lambda body fields use actual original PTS lambdas. Close an
arbitrary source scope by extra carrier binders. The code type now has rank
r+3, not r+2. Retain exact syntax injectivity modulo original conversion;
prove direct typing of the applied fold, not subject expansion.

Do not equate target-typed raw syntax with source-type-indexed HOAS: the
paper calls the former an untyped source representation. Develop the latter
separately for independently specified STLC using indexed type families and
typed Abs/App operations. The precise single-family obstruction uses actual
original application inversion and type uniqueness: nested-arrow formation
forces a=S b, identity specialization a=b. This excludes the literal
common-family interface only; it is not a blanket PHOAS impossibility.

An indexed family F_r:U_r->U_r repairs local type formation. Prove its
executable pretype translation, finite type-index dependence and strong
identity recovery, plus actual original indexed handler inhabitants. Keep
parameterized term prequotation distinct from a finite closed package:
separate typed variables for every rank cannot be placed in one finite
context. This is not a prohibition on all neutral term families: a single
h:Id_0 gives the neutral family F_r=h U_r, since every U_r:U_0. The
finite handler telescope is still a separate construction obligation.
No new internal rank quantifier, cumulativity, eta or PTS rule is permitted.

Implemented the independent TypedHOAS prequoter with bounded original
typing and actual simultaneous-substitution naturality/recovery. Keep
TypedHOASFaithful's variable-palette normality and exact erasure separate
from TypedHOASAlgebra's concrete originally typed identity interpretation:
the latter is intentionally reducible, not a closed normal code. Bounded
rank is not a finite number of type shapes; the finite polymorphic handler
package and its specialized eraser remain the first obligation. All checked
components are in Audit. Fresh kernel/pristine checks and all 226 local CI
stages pass; the note/PDF and live STATE record this precise boundary.

## 2026-10-20 — separate full raw Church syntax from executable STLC quotation

The user explicitly requests Church encodings for PTS terms/types plus an
executable derivation-directed quoter. The existing shallow blocker package
was not a full Church AST encoding. Add a first-order constructor algebra
over one carrier X:U_r, with numeral zero/successor and five original syntax
constructor handlers. Encode sort labels and de Bruijn indices numerically;
retain both binder children and every annotation. This gives code_type r at
rank r+2 and covers all original raw trees at any fixed external r, without
needing a source-rank bound. It does not give a dependent source evaluator.

Keep fidelity exact, at fixed ambient source scope, including type syntax.
Use normality plus original confluence to prove conversion of codes iff
equal external indices and equal original annotated syntax. Do not claim
that unused ambient scope is encoded, that every inhabitant is a canonical
source code, or that exact raw type coding is the paper's conversion-
preserving type interpretation. Prove actual algebra-application typing
directly through the original rules, independently of fold reduction.

For executable STLC quotation use independent source derivations in Type,
indexed by original terms and simple types. Compute quotation and application
budget structurally; prove an exact existential iff with the old quotation
relation and propositional coverage of ChurchSTLC.has_type. Do not pretend
that erased Prop proofs can be inspected to compute syntax. The final
correctness theorem must mention the actual computed code and actual closed
decoder, not an existential substitute. Retain fixed-budget syntactic
injectivity independently of beta recovery. Add computation tests with a
reducible source, distinguishing recovery from subsequent normalization.

All four modules join the existing library and audit, with no new dependency
on arithmetic or set models. Fresh combined assumptions/kernel checks and
all 226 complete local CI stages pass. Update and compile the existing note;
leave this continuation uncommitted (the original note commit already
exists), preserving all unrelated/concurrent changes. Exact evidence and
the still-open dependent conversion obligation are in the newest STATE entry.

## 2026-10-20 — internal numeral domain and recursive totality

Derive bounded induction from an actual positive least singleton closure
inside H, using bounded Separation for the tested property subset. Its
base and successor-closure obligations must be proved; do not substitute
native nat induction or a general unbounded-induction schema.

Instantiate this rule with bounded existence of an iteration value for
the ORIGINAL carrier_iteration_certificate. Recursive totality follows
from one-step totality. The totality theorem itself does not need Q to be
the powerset of O x V, but the actual recursion-graph construction does
construct precisely that Cartesian set and powerset. Uniqueness will need
those bounds and an internal separating-relation argument; do not infer it
from totality or native agreement.

Use the original triple_successor_certificate, proving its totality and
uniqueness internally. Construct its function graph and then its bounded
recursion graph. Finally construct the domain and its powerset as well,
retaining only seed-in-H and singleton-closure-of-H premises. The intended
seed is empty; the generic material construction is valid for other seeds.
The existence of a suitable H/empty seed still needs the hierarchy bridge.

Keep NumeralDomainAgreement separate: it verifies exact agreement with the
original singleton omega_codes, but no material module imports it. Native
agreement is a check on the definitions, not a proof of internal totality.
No Choice is invoked by these new material paths; this does not eliminate
Choice from the overall model. Frozen ZFC_model remains unchanged.

All four new modules are in PTSrkBZCModel, its audit and the staged CI.
Fresh combined-model compilation, the twelve-type public assumption audit
and recursive kernel checking pass; the core inventory is unchanged.
Exact attempts, final commands and evidence are recorded under
verification/bzc-numeral-domain-2026-10-20; full material soundness remains
open. No commit or push is requested/performed by this BZC task.

## 2026-10-20 — self-interpreter obstruction and external rank families

Read the user's supplied Brown--Palsberg paper and compare its actual
fixed-unquote programs with the unchanged original RankSorts rules. Prove
the fixed-head application-spine impossibility using existing type-rank
invariants rather than invoking strong normalization or a numerical
diagonalization argument. Permit arbitrary quotation and argument counts
in the negative specification. Do not claim to exclude arbitrary
quotation-dependent outer abstractions, observational equivalence, or
externally generated program families.

The user selected the indexed-family research direction after being told
the obstruction. Keep all new Rocq work under theories/self_interpreter,
library PTSrk.SelfInterpreter, depending only on the original kernel and
existing normalization infrastructure. Preserve both arithmetic libraries
and the frozen PR #1 ZFC model. The note uses the repository's native
Markdown-TeX class through a separate minimal preamble and isolated build.

Distinguish three claims: raw typed retraction for arbitrary original
terms; real beta-normal structural quotation for the independent ChurchSTLC
fragment; and the still-open full dependent construction. The positive
fragment bounds every application function's type order, not just the
final output rank. Prove existence of a budget from independent source
typing. Construct actual finite neutral-blocker telescopes and actual PTS
decoder terms; external Rocq computations are not object-language programs.
Prove fixed-budget injectivity by structural erasure independently of beta
recovery. Include full annotation reduction in quotation normality.

Ranks are external parameters generating original syntax. No cumulativity,
new primitive, modified rule, erased annotation, eta conversion or axiom is
introduced. Dependent conversion is a separate obligation: blocking an
argument redex changes its occurrence in a dependent result type. No native
checker result or assumed quotation property supplies that proof.

Commit only the requested note/PDF and their new build dependencies, leaving
unrelated user changes and later formalization work outside that paper commit.
Record final exact public declarations, fresh audits, intermediate failures,
full CI status and the remaining dependent goal in STATE.md and new logs.

## 2026-10-20 — derive sort totality before collecting its value graph

Use the original DR.sortF certificate, not a replacement interpretation.
Derive its bounded value from numeral-tripling totality and two singleton
closures; derive uniqueness from numeral-graph uniqueness, original pair
injectivity and Extensionality. Compose existence with the original typed
leaf constructor. Keep the numeral graph and hierarchy laws explicit until
their own bounded-iteration/global-data construction is internally proved.

For a concrete Choice audit, separate the exact domain of sort codes in H
and collect the literal certificate as a bounded functional graph. Prove
its totality/uniqueness before invoking MaterialGraphs, and construct the
domain too. No generic selector or native soundness/coherence is used.
This is one local unique-graph construction, not Choice elimination from
the whole model, nor uniqueness of arbitrary denotation. Totality of the
sort certificate itself is proved in the empty set-axiom theory under its
stated global-data premises; other endpoints retain derives BZC signatures.

Both modules join PTSrkBZCModel, its audit, and the normal CI stages. The
reference ZFC_model remains frozen. Proof engineering fixes only sequencing,
parentheses and explicit finite-parameter inference, not logical statements.
Fresh verification is recorded in verification/bzc-sort-totality-2026-10-20.

All recorded verification stages exit 0: fresh combined-model compilation
(890 closed reports), public types (ten closed reports), recursive kernel
check, unchanged core inventory, frozen ZFC comparison, CI shell syntax and
source hashes. All 50 BZC modules have staged targets; scoped whitespace
and new-source safety scans pass. No complete staged CI/remote CI or
whole-model material soundness is claimed by this checkpoint.

## 2026-10-20 — internal leaf constructors and an explicit Choice audit

Continue the literal bounded-denotation proof, not the native Ens agreement
wrapper. Construct its least relation and original tuple-coded nodes; obtain
scope/input guards from original typing and semantic-validity certificates.
Keep the actual hierarchy closure and semantic leaf/value premises explicit.
The tuple-construction lemma is parametric in the theory and is instantiated
with the empty set-axiom theory, making its lack of Choice use explicit.

Audit proof calls, not just imported modules or Print Assumptions. The
material selector invokes bzc_choice; native cardinal classification,
uniform coding bijections, and semantic witness families use family_choice.
Prove the unrestricted subset-selector helper equivalent to family_choice
in Ens, distinguishing it from the weaker model-specific restricted selector.
Do not assert that the fixed PTS model implies full Choice. Replacing
denotation selection by unique bounded graphs requires internal totality and
uniqueness first; using native coherence would be circular for this reduction.
No weakening/strengthening of the GCH convention or supplied-hierarchy target.

Frozen ZFC_model remains untouched. All three new modules join PTSrkBZCModel
and the normal CI stages. Exact commands, failures, final audit logs and
remaining obligations live in verification/bzc-denotation-leaves-choice-2026-10-20.

Verification completed: fresh combined model compilation exits 0 with 880
closed reports; public-type audit exits 0 with eight closed reports; recursive
kernel checking, unchanged core-inventory comparison, CI shell syntax and
frozen ZFC diff all exit 0. Kernel context has only the existing upstream
functional_extensionality_dep, no unsafe checks. No complete staged/remote
CI, commit or push is claimed.

## 2026-10-20 — preserve PR #1 and separate the BZC proof

The user explicitly requests a sibling theories/BZC_model development.
Preserve theories/ZFC_model exactly at PR #1's current committed head
ffa7131, with its PTSrkModel namespace. Move all 44 later bounded-definition
and material-deduction modules into PTSrkBZCModel, importing the original
material calculus and semantic reference definitions from PTSrkModel.
This adds no duplicate base calculus and no dependency back from ZFC_model.
Preserve historical verification paths and all existing user work.

Continue at the recorded typing-bound obligation. Derive the actual rule's
scope/context/term/type input bounds through its literal final least
certificate and internally proved node injectivity. Derive the declaration's
H-bound for validity extension rather than assuming it. Keep denotation,
decoded membership and hierarchy/child/code bounds explicit until actually
proved. Do not use native agreement or ModelSoundness as a material deduction.
The target remains BZC + GCH with a supplied V_(omega+omega) envelope first;
the weaker uniform interpretation and hierarchy/cardinal bridges remain open.

Verification: fresh pre-edit baseline passes with 864 closed reports; fresh
combined ZFC/BZC audits pass with 869. Four new public theorem types and the
unchanged original soundness theorem pass a separate five-report assumption
audit. Recursive checking of the core, original model and new bounds passes;
core assumption inventories compare identically, with only the existing
upstream functional-extensionality axiom and no unsafe checks. Exact commands
and source hashes are in verification/bzc-separation-2026-10-20. No commit or
push; original ZFC_model has an empty diff against ffa7131.

## 2026-10-17 — pin frozen-cache helpers, distinguish optional probes

The server failure demonstrates that pinning minted/latex2pydata alone was
insufficient: bundle their matching fvextra, with its license header, too.
Keep upstream dependency guards intact and verify archive-local FLS loads.
Use an explicit empty arxiv-default.dbx extension in the export to retain
biblatex's standard data model without its optional absent alphabetic.dbx
probe being reported as an error. Do not create a fake upstream style file.
Macro-parameter filename warnings are static-scanner limitations; validate
real expanded badge/cache inputs rather than creating literal #1/#3 files.

## 2026-10-17 — two root sources and job-matched bibliography

Superseding the original-source subfolder layout per user request: retain
editable PTS-rk.tex at root and name XeLaTeX export PTS-rk_precompiled.tex.
Keep original and exported preambles distinct. Rename the generated bbl to
PTS-rk_precompiled.bbl so biblatex loads it without Biber. arXiv documentation
says a manually supplied 00README.json is not necessary or generally
recommended; retain one here for explicit two-entry-point disambiguation.
Equivalent compiler/toplevel/include settings can be chosen in Review Files.

## 2026-10-17 — retain original editable source in arXiv package

Keep the pre-rendered XeLaTeX root for submission, but include the exact
Markdown–TeX manuscript and its unmodified custom dependencies under
original-source/. Use arXiv's 00README.json to select only the root file as
toplevel and explicitly retain original-source files as includes. Do not put
TeX sources under anc/ (arXiv's ancillary-file instructions exclude TeX there).
Validate original manuscript bytes against the live source and retain the
pristine preamble before build-only cache/metadata instrumentation.

## 2026-10-16 — cloud evidence without credential extraction

After user sign-in, use the official Grazie Text Playground UI and observe
only its actual proofreading response bodies/statuses. The observed service
path is evidence, not a supported public API: never replay authenticated
requests or obtain tokens from the browser. Bind each accepted result to the
entire submitted protected input, allowing only observed Markdown marker
removal. Missing/cached/partial results remain unchecked, not issue-free.
Preserve raw responses and source hashes; convert sentence-relative UTF-16
offsets with checked source alignment. Replacement operations spanning a
protected placeholder fail closed even if they preserve that placeholder.

Keep one concise passage for independent disjoint edits with identical source
span and provider attribution, while exact cross-provider duplicates share
attribution and overlapping alternatives remain separate. Record technical
false positives outside the review report. No suggestions are applied to paper.

## 2026-10-16 — concrete session handoff, conservative duplicate collapsing

User wants reusable credentials for automatic Grazie cloud collection. Provide
a dedicated persistent Chrome profile launcher, not password/2FA/token handling
or a guessed API. Profile credentials remain browser-owned outside Git; only
the path/loopback debugger endpoint is handed to the collector. Initialization
must not adopt a personal/unmarked existing profile. Session launcher has offline
guards/tests; it does not itself implement or certify authenticated collection.
Actual cloud adapter work follows the user's one-time extension login.

Merge immutable provider evidence only for the same source hash. Deduplicate
after protected-text restoration/filtering, using exact source span and complete
CriticMarkup, and retain provider attribution. Different rewrites, including
partially shared ones, remain alternatives to avoid inventing hybrid sentences.
One genuine existing DeepL/IDE-local duplicate collapses; cloud status unchanged.
Metadata ordering is title/author/formalization/date, without body changes.

## 2026-10-16 — rename assistant roots and use browser-owned authentication

Per user request, use `rocq-ai` for the AI formalization revision and `rocq`
for handwritten upstream. Rename root declarations and their uses together;
keep expanded URLs, badge artwork and all mathematical/prose content fixed.
Rebase only normalized current review source/mappings/hash, never original
provider submissions. Historical notes retain the names used at that time.

For Grazie cloud, propose the documented browser extension + JetBrains
Account sign-in + Text Playground, not token extraction or assuming a login
turns IDE local checks into cloud checks. Installation/login remains a user
step; test one paragraph and establish actual cloud provenance before batching.

## 2026-10-16 — assistant roots without repinning evidence or breaking proofs

Parse `formalization` as a flat assistant/revision URL-root map during class
preamble processing. Generic `\formalized{key:path}` and `\proof{key:path}`
retain the existing statement/proof artwork distinction; assistants without
artwork have an explicitly labelled text fallback. Preserve both existing
Rocq commits with a `rocq-upstream` alias, not silently newer line targets.
Registered keys may use an absolute HTTP(S) override for repository/PR legend
links. Unknown keys, empty paths, duplicates and malformed roots are errors.
Legacy full-URL commands remain usable by the traditional paper.

Delay proof-command binding until the full preamble has loaded amsthm. Dispatch
badge arguments separately from ordinary/named proof environments using the
environment-begin hook, not grouped-text lookahead. This preserves literal
root-like opening text and makes bad inline proof-badge keys fail too.
Test actual PDF links: TeX log strings alone failed to
catch a colon catcode problem that made an HTTP override a GoToR/file action.
Final fresh PDF has identical page text and all 112 pre-migration URL targets.
Keep reusable class/package in the Markdown checkout's document-class add-on,
without editing the core parser or assuming a new license for template code.

The closed-IDE CLI retry succeeds but is LOCAL: startup lists Grazie Pro
disabled, and bundled Natural Languages uses LanguageTool. Retain useful
local suggestions and raw results, but do not call it authenticated cloud
proofreading or repurpose AI Assistant authentication as proof of that.
Report source spans/macro spellings are rebased after adding three metadata
lines; raw provider inputs and outputs are unchanged. No wording applied.

## 2026-10-16 — filtered CriticMarkup review; authenticated cloud boundary

Keep one source-flow CriticMarkup excerpt per retained prose block, not
duplicated before/after variants. Remove rejected examples and operational
hints from the review itself; retain raw evidence and filter audit separately.
Suppress spelling-variant changes against the SOURCE vocabulary rather than
normalizing provider output blindly (which could invent a correction).
Protect domain terms and placeholder counts; reject the entire connected
paragraph when a technical/macro edit cannot be mapped safely. Preserve
case changes connected to genuine grammar edits (e.g. adding "The" before
"Characterization" requires lowercasing), but omit isolated case-only edits.
CriticMarkup rejection must recover exact source text and original newlines.

Reusable script/skill is an optional add-on in the Markdown package and a
discoverable local skill, not a parser change. Cloud authentication remains
owned by the user's actual service/IDE. An occupied IDEA profile prevents
the supported CLI attempt; ask for closure or export rather than terminating
the IDE, reading credential storage or claiming local Grazie is cloud.

## 2026-10-16 — collect wording alternatives, do not apply them

Keep actual local Grazie flat-tree warnings distinct from DeepL's real web
rewrites, and both distinct from any editorial interpretation. Unwrap prose
paragraphs before DeepL submission; mask only math/reference spans (not
adjacent punctuation or suffixes), retain a reversible map and exact raw
inputs/outputs. Verify asynchronous editor result provenance using current
placeholder IDs; document all-token deletion rather than treating it as a
good rewrite. Retain Oxford spelling even where DeepL British differs.
Place the complete review in a separate Markdown file with source locations,
checkboxes and cautions. No accepted changes or mathematical verification are
implied. Both paper sources/PDFs remain untouched in this collection task.

## 2026-10-16 — long fraction premise wrapping

Wrap fractions longer than 80 inline source characters at numerator quad
separators and move the denominator to a separate aligned line. Preserve
the previously requested attached numerator opening brace and compact short
fractions. This changes source whitespace only; mathematical checks pass.

## 2026-10-16 — compact dfrac command and aligned argument braces

Supersedes the earlier command-on-own-line dfrac layout: keep its numerator
opening brace attached to the command, indent denominator braces by six
columns and numerator continuations by seven. Preserve multiline numerator
content and compact one-line fractions; regression tests cover both cases.
User explicitly authorized amending and pushing the prior paper commit.

## 2026-10-16 — retain readable inference arguments and set nesting

For multiple-premise inferrules, put the command, premise argument and
conclusion argument on separate lines, keeping premise row breaks inline.
Retain allowed compact short rules. Preserve escaped-set indentation inside
arrays rather than flattening every environment-body line; use separate
tikzcd cell lines and a standalone row break. Commit the two source/PDF pairs
and formatter/tests together, excluding unrelated dirty proof and Grazie work.
Traditional and Markdown source bodies/math must agree, while their intended
header/paragraph layouts need not. Both fresh builds and comparisons passed.

## 2026-10-16 — structural math source layout

Maintain environment begin/end alignment, four-space top-level environment
bodies, standalone or trailing row separators, and aligned separate arguments
for multiline dfrac in the existing math formatter. Regression tests and
source/rendered mathematical comparison guard this whitespace-only edit.
Keep earlier prose reflow and deliberate author deletions unchanged.

## 2026-10-16 — separate publication and actual local Grazie Oxford editing

Honor requested sequence: publish current paper/dependencies first, publish
the converter add-on in the separate markdown repository, then edit spelling
and line wrapping. Do not include either checkout's unrelated proof/parser/
build changes or caches. Bundle a conservative reviewed converter with explicit
unsupported-construct warnings; a TeX body bootstrap is not verified equivalence.

Use the actual local Grazie GB-oxendict variant, not an American dictionary
renamed Oxford. Apply reviewed lexical fixes, retain technical terminology,
and mirror prose spellings in traditional TeX so the paired content check is
not weakened. Never respell URLs, identifiers, labels, code or math. Use
Grazie sentence boundaries plus local punctuation/clause-aware wrapping;
protect adjacency ($Pi$-former), inline notes, nested lists, quoted listings
and badges. Keep an idempotence check and resolved dependency hashes. Clearly
distinguish local flat-tree checking/tokenization from cloud semantic parsing.

## 2026-10-16 — use step-before-zero Church evaluation in the paper

Per explicit user direction, keep constructors in the X,f,x convention and
correct the unary-algebra evaluation to d X s z in both paper sources.
The algebra telescope's declaration order is independent of the order of
arguments passed to a numeral and need not change. No Rocq source or restored
reference/editorial choices are changed by this correction.

## 2026-10-16 — honor the second author's deliberate paper deletions

Treat paper (13).pdf, whose corresponding source is exactly 535d9b4, as the
editorial authority per explicit user direction. Restore its body/reference
choices, including short footnotes and deleted caveats; do not interpret Git
ancestry as evidence that later restorations respected editorial intent.
Keep Markdown presentation refinements and source-content verification.
Retain technical coverage/boundary documentation outside the paper, marking
the old reference inventory historical rather than reinserting its badges.
Flag the restored numeral argument-order inconsistency without silently
changing the mathematical text beyond the requested editorial merge.

## 2026-10-16 — bare author flag, redistributed title glue and notation aliases

Recognize authorsonlines in both kvoptions and the legacy bare-preamble parser.
In structured line mode transfer 70% of affilsep to the date prefix, preserving
the total configured title glue; do not alter default/false or scalar layouts.
Render the literal requested month-first YAML date. Use existing rk and new
chNat macros for indexed notation. Normalize binary spacing even inside
parentheses, treating an operator and its scripts as one token and preserving
literal listings/text arguments. Keep a reusable formatter with regression
tests rather than an undocumented one-off replacement. Content comparison
normalizes these notation aliases and distinguishes literal escaped ampersands
from alignment row breaks. This changes presentation only, not mathematics.

## 2026-10-16 — dated title, optional author lines and float-local math layout

Keep authorsonlines opt-in and default false. Apply protected line-break
separators to structured authblk metadata before emitting authors, retaining
email/ORCID/affiliation association. Explicit YAML dates use the existing
metadata mechanism after the entire author block. Test class defaults as
well as true/false, scalar authors and empty dates; restore internal catcodes
after external preambles and protect moving email URLs.

Within figures only, typeset mathpar using its public line-spacing/binding
macros inside a vbox, without the display wrapper. Keep normal external float
and caption skips; do not tighten every display or use arbitrary negative
vspace. The isolated actual-preamble regression measures 21pt less padding.
Expand Unicode source aliases without font/semantic changes; retain all TeX
macros needed for formatting, binding and scalable delimiters. Commit the
pinned runtime with its local changes/provenance, not a dependency on MLTT-S.

## 2026-10-16 — keep display spacing native, adopt parskip paragraphs

Use parskip for unindented, vertically separated paragraphs in the Markdown
paper only. Convert Delta to Unicode with original-font mapping. Remove blank
padding inside fenced environments, allowing raw math to end at a closing :::.
Cancel the parser's paragraph separator before raw math via its existing undosep
pass: TeX's own display glue must not be preceded by an empty paragraph. The
isolated regression measures an 18pt penalty for that paragraph under parskip.
Do not compensate with global negative vspace or reduce all display skips.
Keep prose-macro continuation lines on the preceding prose line so that the
hybrid parser does not split a sentence into paragraphs. Do not join them to
fence-opening lines, where trailing text is interpreted as an environment title.
Source math, rendered separators and final PDF are checked independently.

## 2026-10-15 — Unicode punctuation and indented display conventions

Use Unicode square/equivalence, double quotes and em dashes outside listings;
map to original TeX glyphs. Use %mathpar for ordinary displays, standalone
%tikzcd for diagrams, and %align*/%gather*/%multline* for multiline displays.
Extend only the offside parser's environment-name grammar with an optional
trailing star. Preserve explicit display delimiters for the two list-nested
displays, because the pinned parser consumes all subsequent indented prose.
Keep badge macros on their prose line and attach scripts directly to operators.
Space binary operators/relations/colons and commas consistently, allowing compact
parenthesized/list expressions. Retain source listings literally. Verify ordered
mathematics, rendered syntax, labels, citations, bibliography and missing glyphs
after the fresh build; do not infer PDF equivalence from canonical body text.

## 2026-10-15 — use the native MLTT-S dialect, not raw paper wrappers

Represent citations, lists, figures, labels, references, math and source
listings natively. Use percent-prefixed indented math/grammar environments
where the template uses %mathpar; keep ordinary math delimiters and Unicode
spellings. Map Unicode to the original TeX glyphs instead of importing the
template's different font setup. Introduce a separate robust \PTSrk prose
name macro, preserving the existing mathematical \PTS macro.

The template's theorem optional arguments are literal TeX, so citation/badge
commands there remain TeX; equation-row labels stay inside raw %align bodies.
Disable underscore emphasis (prose uses asterisks) to prevent cross-formula
subscript capture. Preserve quote prefixes on blank lines inside quoted code
fences. Successful latexmk alone is insufficient: check rendered parser output
for escaped math, literal fences and unintended code/listing splits before
replacing the review PDF. Update the content checker only for explicit syntax
equivalences, not altered mathematical assertions. Fresh final build and all
checks pass; see verification/paper-native-markdown-2026-10-15/COMMANDS.md.

## 2026-10-15 — preserve traditional paper alongside Markdown–TeX

Merge the two parent paper updates without stashing/resetting unrelated dirty
proof work. Resolve textual conflicts by retaining the local precise Rocq
coverage boundaries and incorporating upstream mathematical additions; build
the conflicting binary PDF from that resolved source.

Keep paper.tex/pdf as the traditional merged reference and add a separate
paper-markdown.tex/pdf for visual review. Reuse MLTT-S's actual metadata class
and vendored parser, pinned to 5879278756f8b80432467c1bbd23dc01b802d00b,
but not its different geometry/font/math settings. Protect original math and
complex TeX with raw spans/blocks; Markdown indentation and emphasis are not
allowed to reinterpret mathematical source. Preserve theorem numbering and
bibliography output; header layout and pagination may differ. Check ordered
source content and mathematics explicitly rather than treating PDF extraction
as an exact word comparator. Builds take place in fresh temporary directories
to avoid generated Markdown/minted caches in the worktree.

## 2026-10-15 — paper badges distinguish exact and partial formalization

Merge origin/main by fast-forward only after confirming that its paper,
bibliography and badge assets do not overlap dirty proof work. Preserve
existing handwritten rocqproof links; pin new rocqformalised links to the
merged commit, never to unpublished material-BZC files. Check both declarations
and their full types, not theorem numbering or names alone.

Badges certify the adjacent definition/result or explicitly scoped component.
The costed normalization and Church-STLC reduction do not certify a complete
machine-level TOWER theorem; supplied-hierarchy soundness does not derive its
premises in ZF+GCH or BZC. The separate direct functional interpretation is not
the paper's mutual graph interpretation. Keep those boundaries in the paper
and a complete statement-to-declaration inventory. Preserve the estimator
translation but flag its proved rank-bound counterexample and the actual
conservative bound used by the checked normalizer.

Align the relational section's binder convention with its existing d X z s
observation and Unary formalization: D is the argument-permuted N_1 carrier,
with zero, successor and the auxiliary Church operations displayed in X,z,s
order. This avoids presenting badges as proofs of mismatched definitions.
No Rocq source or PTS rule changes accompany the annotations.

Verification: fresh linked-development Dune build exits 0 with 1101 closed
reports; 25 explicit public types/assumption reports pass. All 56 badge
destinations resolve locally to matching pinned sources; fresh latexmk passes.
Retain exact evidence under verification/paper-badges-2026-10-15/.
No commit/push requested; all prior dirty proof work is preserved.

## 2026-10-15 — internal original typing-scope extraction

Extract the existing scope_guard through the ORIGINAL typing_rule and final
typing_formula least certificate. Derive original quad and five-field node
injectivity inside BZC, then use material equality substitution to align the
scope/context/term/type fields. Do not use native reconstruction, native
typing agreement, or replace typing_formula by a guarded checker. This is
the bridge needed to remove the declaration-scope premise of validity extension;
it does not prove semantic family totality or the hierarchy/cardinal bridges.

Implemented injectivity, equality transport, guarded-step extraction, and
extraction from the final original typing_formula via its actual fixed-point
certificate. validity_extension_typed consumes that typing formula and derives
declaration scope and both child scopes; retain the original denotation,
decoded-membership and ambient/code bounds. Dune 06 compiles all seven public
endpoints with closed reports. Explicit formula-constructor congruence avoids
expanding large guard certificates; no functional extensionality is used.

## 2026-10-15 — internal original context-scope extension

Use the original context_rule/context_formula and the parent's actual least
certificate, as for valuation scope. Context extension pairs the parent context
with the declaration (not valuation head with tail); its recursive child and
context_termF must follow that original orientation. Keep the declaration's
term-scope guard explicit until extracted from original typing internally.
Child ambient bounds and pair-code membership remain hierarchy obligations.

The checked constructor now composes with valuation-scope extension and
original validity_extension: neither child context nor valuation scope is
assumed. Parent bounds/scope come from actual validity. Retain original
declaration scoping, denotation, decoded membership and ambient/code bounds.
Do not infer the term-scope guard from native Ens typing agreement. Extract
it next from BoundedTyping's actual scope_guard using the typing certificate.
An explicit pointwise certificate-parameter lemma avoids expensive conversion
of the context rule's nested term formula; no functional extensionality used.

Verification: fresh model build 857 closed reports; exact public-type audit
seven closed reports; recursive kernel checks of the new module, original
model and core pass with unchanged upstream context dependency and no unsafe
checks. Actionlint and all 214 local stages pass. Retained evidence:
verification/bzc-material-context-2026-10-15/. No commit/push requested.

## 2026-10-15 — internal original valuation-scope extension

The next family-totality dependency is the scope certificate for an extended
valuation. Reuse the parent's actual BoundedScoping least-relation witness
and derive the original valuation_rule extension internally. Keep the
original pair encoding and singleton scope successor. Do not replace the
scope predicate with native tuple reconstruction or assume its extension
law. Ambient membership bounds and the new judgment's pair-code bound stay
explicit until the material hierarchy bridge supplies them. This derives
one validity guard, not family totality or the whole-model soundness theorem.

Implemented four internal endpoints, including the literal original scope
formula and extraction of parent bounds/scope from original validity. Normalize
renamed rules by pointwise parameter equality (no functional extensionality),
and give existential rule constructors their explicit original rule syntax.
Incremental attempt 10 compiles all four with closed assumption reports.
Fresh model audit passes (851 closed reports), public-type audit passes
(five closed reports), and recursive kernel checks of the extension, original
model and core pass. Actionlint and all 213 local stages pass. Exact commands,
types, failures and logs are retained in the valuation-scoping checkpoint.

## 2026-10-15 — material denotation-family instantiation

Instantiate bounded_formula_choice with the original family_formula, not a
new abstract denotation table. Prove internally that its existential extended
valuation agrees with any supplied original pair code, using ordered-pair
uniqueness and equality substitution for the literal denotation predicate.
Then extract actual denotation witnesses from selected graph applications.
The formula's totality on typed valid inputs is still to be derived in the
internal soundness induction; the choice instantiation does not assume native
soundness or claim to discharge that obligation. Keep its object-language
totality premise explicit in theorem types and documentation.

Final verification: fresh model build 847 closed reports, public-type audit
eight closed reports, recursive kernel checks and all 212 local CI stages
pass. The original-core assumption inventory is unchanged. No new axiom,
unsafe check or native-soundness bridge. Source hashes, exact commands and
all diagnostic failures/interruptions are retained in the family-instance
checkpoint; no timeout limit was reached. Next discharge the actual typed
totality/extended-validity premises, rather than treating the choice
instantiation as completion of the whole material reduction.

## 2026-10-15 — internal validity rules and existing triple codes

The next concrete material validity step retains BoundedWeakening.nodeF and
BoundedSemanticValidity's exact scope, denotation and decoded-membership
guards. Derive triple equality laws from MaterialPairs, then validity rule
folding/unfolding inside the independent material calculus. Native node
agreement, native validity and ambient soundness cannot discharge these
internal proofs. No replacement pair/triple encoding or operation table.

The scope/input bounds are now derived from the final literal validity
formula, not assumed as an invariant. Empty introduction constructs the
least certificate; extension introduction reuses the parent's certificate.
Its original declaration-denotation/decoded-membership guards and child
scope/node bounds remain explicit. Establishing these premises during the
internal typing induction is not implied by the constructor theorem.
Do not replace that remaining work with native Ens agreement or soundness.
Use small explicit renaming/congruence lemmas: generic rewriting through a
context containing final certificates expands enormous formulas. The
valid_witness helper changes only the conclusion, preserving the context.

## 2026-10-15 — internal positive-closure dependency

Actual family totality/validity transport needs least-closure induction inside
the original material proof system. BoundedClosure's native and arbitrary-
membership semantic theorems do not supply derives BZC. MaterialClosure uses
the EXISTING positive Rule and rule_formula syntax to derive monotonicity,
then least-closure laws from Power Set and bounded Separation. It does not
postulate operator monotonicity, use semantic completeness, or promote native
model soundness to an internal theorem. This dependency precedes completing
the actual denotation-family instantiation; that model reduction stays open.

MaterialClosure attempt 15 compiles: actual least-set minimality, closedness
and exact fixed-point law are derived by constructing the one-step image
with bounded Separation. MaterialClosureInduction attempt 01 compiles:
bounded subset-invariant induction constructs q's exact subset of J and
applies minimality. The premise requires that subset to be operator-closed,
not the desired property on D; concrete invariant proofs are still required.
MaterialModelClosure attempt 06 compiles: INTERNAL equivalence with the
LITERAL original least_setF, its closedness/fixed-point/induction laws, and
actual denotation/validity relation witnesses inside Power H. No closure
tables supplied. These closure deductions need neither Choice nor GCH nor
a hierarchy. Final fresh absolute-directory model audit exits 0 with 827
closed reports; explicit public-type audit exits 0 with 24. Recursive checks
pass with only the unchanged upstream context dependency and no unsafe checks;
independent original-core inventory is unchanged. Actionlint and all 208
local CI stages pass. Exact commands, hashes, types, failures and successes
are retained in the model-closure checkpoint linked from STATE. No timeout,
interruption, staging, commit or push. Concrete validity/transport invariants
and actual denotation-family totality still need INTERNAL proofs; these
generic closure/induction deductions do not complete material soundness.

## 2026-10-15 — actual selector bounds and certificate bridge

MaterialValueBounds expresses three successive original unionF operations,
derives their existence and bounds each actual application value by them.
The proof follows the original pair's y-in-singleton-in-inner-pair-in-edge
chain. It does not replace value_bound c with a convenient codomain bound
or invoke native application correctness as a material deduction. Actual
selection-certificate composition is now implemented in MaterialSelectionValue
and MaterialSelectedGraphs (attempt 15 compiles). Equivalence with actual
application requires an inhabited fiber: union-valued applyValueF returns
empty at an empty fiber and cannot simply be identified with membership.

MaterialSelectedGraphs uses the LITERAL original selection_certificate with
its original parameter slots, deriving bounded renaming identities rather
than using native agreement or function extensionality. It derives source
certificate totality and uniqueness from the subset selector and source
totality, collects the actual selected graph, and proves the existing bounded
function laws plus satisfaction of the source predicate at every lookup.
bounded_formula_choice eliminates the selector and three-union witnesses:
its only object-language premise is totality of an arbitrary syntactically
bounded source relation. Source uniqueness, a graph, a hierarchy, GCH and
native denotation tables are not assumed. Actual denotation-family
instantiation and INTERNAL totality/validity are still next; native ambient
soundness is not an internal deduction. Fresh absolute-directory model audit
passes with 805 closed reports; explicit public-type audit passes with 19.
Recursive checks pass with only the unchanged upstream context dependency
and no unsafe checks. Actionlint and all 205 local CI stages pass. Exact
commands, hashes, compiler failures and successful evidence are retained in
the selected-graphs checkpoint linked from STATE. No timeout, interruption,
staging, commit or push.

## 2026-10-15 — internal bounded relation graphs

MaterialGraphs separates a syntactically bounded relation from the actual
Cartesian product. A parameter-variable map, independent of the output/input
slots, allows the same predicate under material binders. All conclusions
construct original derives BZC proofs; no native Ens graph theorem supplies
the material application law. No hierarchy, GCH or Replacement is introduced.
The function laws use ORIGINAL BoundedBijections.graphF and BoundedProducts
totalF/uniqueF, not a substitute notion of graph. Relation totality and
uniqueness are ordinary generic construction premises, explicitly separate
from the derived graph/application and function laws. Attempt 12 compiles.

MaterialApplication directly reasons about the existing BoundedApplication
applyValueF: cover and containment are obtained from its bounded clauses;
Extensionality identifies their union-valued output with any actual unique
inhabited graph value. Its graph specialization DERIVES the value bound and
lookup uniqueness from MaterialGraphs, rather than assuming an application
correctness theorem. Attempt 03 compiles. Fresh model compilation passes
with 788 closed reports; both explicit type audits print 18 closed reports.
Recursive checks pass with the unchanged upstream context dependency and
no unsafe checks. Actionlint and all 202 local CI stages pass. All commands,
hashes, compiler failures and successful logs are retained in the checkpoint
linked from STATE. No timeout, interruption, staging or push.

These generic results still need instantiation/composition for the selected
denotation-family graph. The original selection_certificate's bound is
value_bound c (three unions of c), not just codomain Y. Internally derive
that actual bound before applying application_value there. No whole-model
reduction is asserted.

## 2026-10-15 — internal original pair and Cartesian constructions

MaterialPairs proves actual material BZC existence, injectivity, uniqueness
and application/membership laws for the original {{x},{empty,{y}}} encoding.
It internally relates bounded pair clauses to exact membership. The inner
{empty,{y}} cannot be a singleton; this distinguishes the outer components
without Foundation or a native Couple_inj theorem. Extensionality gives
uniqueness. All proofs construct unchanged MaterialSetTheory.derives terms.
Fixed witness-position receipts avoid expensive comparison of every shifted
context formula; this is proof-search engineering, not a new deduction rule.

MaterialCartesian bounds pairs of arbitrary base elements. For base A,
form Q=Power A, R=Power Q, U={Q,R}, D=union U, B=Power D. Empty and singleton
components lie in Q, the inner pair in R, and the outer pair in B. Mixing Q
and R inside D is necessary: an arbitrary A is not assumed transitive and
its powersets are not silently treated as cumulative. For two input sets,
first use the union of their unordered pair as the common base. This is a
fixed finite construction, not Replacement or a collected hierarchy. Bounded
Separation then gives the exact Cartesian product, with no junk members.
No Choice, GCH, hierarchy or native semantic theorem is used to obtain it.

These settle internal ordered-pair and Cartesian prerequisites, not the
collected selected-function graph and its applyValueF bridge, internal
denotation-family choice or full model soundness. Fresh model compilation
passes with 772 closed reports; the explicit type audit prints 30 closed
reports. Recursive checking passes with only the unchanged upstream context
dependency and no unsafe checks. Actionlint and all 200 local CI stages pass.
Exact commands, failures (including a diagnostic 60s profile timeout), hashes
and logs are retained in the material-Cartesian checkpoint linked from STATE.
No staging, commit or push; previous dirty work is preserved.

## 2026-10-15 — internal material bounded selection

MaterialLogic derives structural and equality proof rules from the unchanged
MaterialSetTheory.derives constructors. MaterialBoundedSelection inhabits
derives MaterialZermelo.BZC, rather than merely proving Ens truth. Power Set
and bounded Separation collect nonempty subsets of the output bound, and
the existing material Choice axiom supplies their ordinary graph selector.
Each candidate fiber exists by bounded Separation; its defining predicate
does not mention the newly separated set. Extensionality proves uniqueness.

The initially unbounded exact-membership fiber predicate is proved equivalent
INSIDE the material calculus to two bounded containment conditions. Selection
from that bounded fiber predicate is internally total on inhabited fibers,
correct, and unique; bounded_selection_laws universally quantifies outputs.
The selected-output Separation instance uses the actual bounded predicate.
These deductions require no GCH, supplied hierarchy, Ens choice, native
denotation, ambient soundness, logical completeness axiom or additional rule.

The selected-output subset is not a collected function graph. Graph collection,
the original non-Kuratowski pair/application laws, and its bridge to the
existing union-valued applyValueF selection remain to be internally derived.
Do not identify this new application-based relation with the earlier predicate
without that proof. Validity transport, internal soundness/normalization and
cardinal/GCH/hierarchy bridges also remain open. Fresh model compilation
passes with 744 closed reports. The explicit type audit prints 20 closed
reports; recursive checks pass with the unchanged upstream context dependency
and no unsafe checks. Actionlint and all 198 local CI stages pass. All
failures, commands, hashes and logs are retained in the material-selection
checkpoint linked from STATE.md. No timeout, interruption, staging or push.

## 2026-10-15 — bounded validity and formula-defined denotation choice

BoundedDenotationInterface makes the existing denotation certificate
composable over raw judgment fields and gives a bounded decoded-membership
guard. It certifies its denotation relation internally; no semantic table
is supplied as data. BoundedSemanticValidity uses a positive least closure
over scope/context/valuation triples. Extension checks prefix validity,
declaration denotation and decoded membership, matching ORIGINAL
InterpretedContexts.valid_valuation. Scoped context/valuation certificates
reconstruct native witnesses even for arbitrary accepted set codes.

Validity soundness requires no original well-formedness premise. Completeness
on original well-formed contexts uses the established native rank and
denotation-agreement theorems to bound declaration witnesses. The iff does
not change the definition of validity or strengthen it with soundness. The
final formula certifies all auxiliary relations inside Power H. Its own
candidate-existence bounded-Separation instance has a material BZC derivation.

BoundedDenotationChoice instantiates formula-defined selection with actual
denotation under a binder: the extended valuation and judgment code are
constructed inside the bounded formula. Candidate fibers and the selected
graph both use syntactically bounded predicates. The theorem exposes the
actual formula_selection_graph and its ordinary subset selector; it does
not collect a native family by Replacement. Product and lambda realization
use these graphs. For lambda, membership of the selected body in the selected
type follows from already proved native original_membership_sound; it is
not a new axiom or compatibility premise.

These are Ens agreement/integration results. The existing native soundness
proof remains unchanged and is NOT made circular by importing this later
agreement layer. Internal material soundness/normalization, cardinal/GCH
and hierarchy bridges remain open. Native comparison separation, native
induction and ambient soundness have not become internal BZC derivations.
No promotion to bare BZC + GCH is claimed. Initial builds pass (3/8/6 closed
reports). Fresh model compilation passes with 725 closed reports; the explicit
public-type audit prints 18 closed transitive reports. Recursive checks pass
with only the unchanged upstream context dependency and no unsafe checks.
Actionlint and all 196 local stages pass, including pristine upstream.
Exact commands, errors, types, hashes and logs are in the validity/choice
checkpoint linked from STATE.md. No timeout or compiler-process interruption;
the user resumed after the already successful validity build. No commit/push.

## 2026-10-15 — same-value agreement of the bounded denotation least relation

BoundedDenotationSoundness proves soundness of the actual bounded least
relation on original syntax and H-valued valuations, without a typing or
ambient soundness premise. Arbitrary intermediate type codes in lambda and
application branches are reconstructed through the complete original typing
formula. Annotated constructor injectivity identifies their native children;
graph evaluation supplies globally extensional families for the original
denotation constructors. All code/valuation equality transports preserve
the SAME semantic value.

To use leastness, the proof forms a native Ens comparison subset of H whose
members imply original denotation for every matching native judgment with
H-valued valuation. This subset is PROVED closed from the one-step soundness
lemmas. It is only a metatheoretic proof device: its arbitrary-predicate Comp
is NOT a bounded material construction, is NOT the model definition, and is
not supplied as a formula parameter or a hypothesis asserting the desired
agreement. The actual relation remains BoundedDenotationRules.relation,
defined by the previously certified bounded least-closure formula.

BoundedDenotation proves completeness by induction on GraphDenotation, not
by assuming that a set of native derivation trees exists. Original typing
inversions recover domain/family sorts. The already proved ambient original
rank/membership soundness supplies uniform family ranks and H-value bounds.
Each graph constructor then satisfies the actual positive bounded rule.
Equality closure transports the full judgment code. The final theorem
original_denotation_formula_correct is an iff with original Denotation.denotes
for EVERY original typed term under a valid valuation, at the same value.
It does not erase annotations, change typing rules, or replace equality of
values by equality of decoded carriers. bounded_original_typing_sound then
packages the ambient theorem using bounded-formula witnesses for both term
and type; its native valid_valuation and supplied-model premises remain.

The least-closure agreement obligation is now proved in Ens, not in the
material deduction calculus. Native comparison separation, native induction
and imported ambient soundness cannot be reused as unexplained internal BZC
proofs. The next obligations are bounded semantic validity and actual
denotation-family instantiation of formula-defined choice, then internal
soundness/normalization and the material cardinal/GCH/hierarchy bridges.
No claim of a completed BZC reduction or promotion to bare BZC + GCH.

Incremental soundness attempt 03 and agreement attempt 05 pass, with nine
and five closed reports. Earlier missing-scope/import/type-instantiation
errors were fixed without weakening statements. No timeout or interruption.
The fresh audit passes with 708 closed reports; the explicit type audit
prints 15 closed transitive reports, exposing original RankSorts in the main
types. Recursive checks pass with the identical upstream context dependency,
no unsafe checks. Actionlint and all 193 local CI stages pass, including
pristine upstream and both new stages. Exact commands, hashes, types,
compiler errors and all outputs are retained in the agreement checkpoint
linked from STATE.md. No commit/push requested; preceding work is preserved.

## 2026-10-15 — complete positive bounded denotation operator

BoundedDenotationGuards binds fourteen actual finite model-data parameters:
H, omega, their power sets, the empty set and constructor tag, decoder,
universe graph, graph bound, selected-witness graph and its domain bound,
tripling, tuple tails and lookup-relation bound. Uniform numerical ranks and
selected product/bijection witnesses are existentially bounded INSIDE the
formula. No native semantic predicate, denotation table, typing table or
fixed rank is supplied as a formula parameter. Product, annotated lambda
and total application guards agree with the original semantic operations,
under the same explicit hierarchy/classical/cardinal/choice/selection premises.

BoundedDenotationRules composes all five syntax branches into a positive rule
over scope/context/valuation/annotated-term/value tuple codes. Context,
valuation and term scoping use their complete formulas; lambda/app typing
guards embed the full original RankSorts Typing.typ formula. The evolving
relation occurs only positively in individual and universally quantified
family premises. All existential witnesses have explicit fixed set bounds.
Arbitrary-candidate one-step equivalence is proved branch by branch; the
native reference retains actual selected product/lambda/application values.

The denotation relation is the generic positive least closure in H, not a
collection assumed to contain native derivations. Its bounded judgment
formula quantifies over Power H and certifies this least relation internally.
Closure, minimality and final formula agreement with membership in that
relation are unconditional. The candidate bounded-Separation instance is an
actual material BZC deduction. These facts do NOT yet prove that membership
agrees with original Denotation.denotes: reconstruction and completeness on
typed valid inputs remain the next proof. The one-step correctness proofs
are native Ens metatheorems, not internal material soundness derivations.

Guards attempt 04 and rules attempt 14 pass with 15 closed reports. Earlier
finite-environment rewriting, parser and missing-import errors were fixed.
Rules attempt 13 and its profile were explicitly terminated (130/143), not
timed out: generic apply on the least-closure theorem triggered expensive
rule unfolding. Supplying its full arguments fixes the slowdown without
changing a theorem, axiom, PTS rule or checking setting. The fresh model audit
passes with 694 closed reports; the explicit public-type audit prints 16
closed transitive reports. Recursive kernel checks pass with the identical
upstream context dependency and no unsafe checks. Actionlint and all 191
local CI stages pass, including pristine upstream and both new stages.
Commands, hashes, public types, failures/interruption records and successful
outputs are retained in the denotation-rules checkpoint linked from STATE.md.
No commit/push requested; the full material reduction remains open.

## 2026-10-14 — original typing and context well-formedness certificates

BoundedTypingRules encodes all six original Typing.typ rules at RankSorts.
The product-rank guard is a bounded formula for max(S a,b), derived using
finite-carrier membership and singleton numerals. Context lookup, annotated
substitution and beta conversion embed their complete checked formulas.
Every rule, including leaves, has successor height; recursive typing premises
use the predecessor. Thus ordinary height induction reconstructs original
native derivations from arbitrary accepted context/term/type codes. Each
original derivation supplies a finite height and every larger height, allowing
two premises to share a counter without an external normalization bound.
The final bounded typing formula certifies its least relation inside Power H.

BoundedWellFormed embeds that typing formula for context declarations and
uses context length as its recursion measure. The original Preservation.wf
judgment lives in Type, so the bounded proposition characterizes its
inhabitation. Soundness reconstructs a native context and an inhabitant of
wf; completeness covers every original wf witness. No propositional-to-Type
choice, replacement checker or modified calculus is used. Both closure
candidate-existence instances are actual material BZC derivations.

BoundedDenotationRanks additionally supplies the uniform semantic family-rank
guard needed by the actual semantic operations. Rank codes range over omega,
their universes over Power omega, and family values are bounded by the
selected universe. The formula uses the actual bounded universe and decoder
graphs, not a native family predicate or a supplied numerical rank bound.
Attempt 05 passes with three closed reports; earlier finite-environment
simplification errors were fixed without weakening the statement.

The correctness statements retain only supplied hierarchy bounds; native
agreement does not yet internalize these metatheorems in material BZC.
The full denotation rule operator, least-closure agreement and material
soundness/cardinal/hierarchy translation remain the next obligations.
Incremental typing build 10 and well-formed build 01 pass. One duplicated
Print Assumptions line was then removed. Raw compiler/parser errors and the
explicitly interrupted slow rewrite/profile are retained for final evidence.

Final fresh audit passes with 679 closed reports; the explicit public-type
audit prints 31 closed transitive reports (30 new endpoints plus original
model soundness). Recursive kernel checks pass with the identical upstream
context dependency, no unsafe checks. Actionlint and all 189 local CI stages
pass, including pristine upstream and four new stages. Exact commands,
source hashes, compiler errors, explicit interruption records and successful
outputs are retained in the original-typing checkpoint linked from STATE.md.
No commit/push requested; the full material reduction remains open.

## 2026-10-14 — reconstruct scoped syntax from bounded positive closures

Keep the original DenotationCoding encodings. BoundedScoping does not collect
a native syntax table or assume that arbitrary existentially chosen codes are
well-scoped. Term judgments carry a finite depth budget: leaves accept any
budget, and all three binary constructors decrease it. Products and lambdas
check their annotated domain at scope n and body at S n; application keeps
both children at n. The variable guard uses the bounded finite-carrier
certificate. All budgets range over omega_codes, not an externally supplied
normalization/rank bound. Native term_depth is only a reference proving that
each original term supplies a sufficiently large finite budget.

Induction on the budget reconstructs an actual original Term nat n from
EVERY accepted set code. Completeness is proved structurally for all terms,
scopes and sufficient budgets, with the supplied hierarchy used only for
node bounds. The final bounded term_formula certifies its own least relation
inside Power H rather than accepting a syntax-table parameter.

Context and valuation closures use their tuple lengths as induction measures.
Context extension embeds the FULL term_formula for its declaration type,
so context soundness reconstructs Ctx nat n including all annotated types.
The valuation closure reconstructs Fin n -> Ens with each value in H by
finite head/tail construction; it uses no class/function choice. These tuple
formulas also certify their auxiliary least relations internally. Their
soundness directions need no hierarchy premise, Choice, GCH or original
soundness. All three candidate-existence instances are actual material BZC
deductions; the agreement proofs remain native Ens metatheory.

Incremental attempt 06 passes with 22 closed reports. Attempts 01 and 03
record a missing import and a max-bound witness not instantiated by lia;
both were fixed without changing the statements or checking flags. The
next obligation is the bounded original RankSorts Typing.typ/wf derivation
guard, composing these scoped-code certificates with original index,
substitution and conversion. Semantic validity, the complete denotation
operator and its least-closure agreement, and internal material soundness,
cardinal/GCH and hierarchy bridges remain open. This checkpoint does not
establish the whole-model BZC reduction or drop hierarchy existence.

Fresh audit passes with 649 closed source-level reports; the explicit public
audit prints the full types and 23 closed transitive reports (22 new endpoints
plus original model soundness). Recursive checks pass with the identical
upstream context dependency; actionlint and all 185 local CI stages pass,
including pristine upstream and new 06zzbz4-bounded-scoping. No new axiom,
admission, weakened CI stage or disabled check. Commands, source hash,
compiler errors and all verification outputs are retained in the scoped-syntax
checkpoint linked from STATE.md. No commit/push requested in this turn.

## 2026-10-14 — bounded original context operations and beta conversion

Keep the original context and term encodings. BoundedContextLookup uses the
proved weakening closure at every context extension, exactly matching
Context.index. BoundedSubstitution defines positive least closures for original
Syntax.push and annotated subst_at/subst. Products and lambdas lift the
replacement only beneath their binders; annotations are recursively substituted.
All auxiliary relations are quantified in Power H and certified by their own
least-closure formulas. No native reference operation is collected as a supplied
table. Equality transport in the substitution induction changes only a provably
equal natural-number scope; the public original-operation statements have no
transport premise and retain all annotations.

BoundedReduction defines original one-step reduction by its six congruence
rules and root beta. Its beta guard embeds the complete checked substitution
formula, including the four auxiliary least relations, rather than assuming
substitution correctness as a table parameter. Structural induction on the
native SOURCE reconstructs a genuine native successor at the same scope for
every arbitrary accepted output set. This is stronger than just checking the
relation on two already-native term codes.

For conversion, an unguarded symmetric/transitive closure could introduce
malformed intermediate codes. Instead, BoundedConversion constructs a positive
least closure of forward paths with an explicit singleton-numeral LENGTH
counter. Induction on this counter, using the one-step reconstruction theorem,
recovers every native intermediate and the original reflexive-transitive
reduction derivation. Every original forward derivation supplies a finite
counter in omega_codes; no uniform external length/rank bound is assumed.
The conversion formula takes two certified forward paths to a common reduct.
Original DefEq.def_equiv_prop gives exact agreement for every original term
pair. This is not a replacement checker, an annotation-erasing relation, or
a finite test of conversion.

Soundness of these operation closures needs no hierarchy, Choice, GCH or
original typing-soundness premise. Completeness uses the supplied hierarchy
only to bound codes/nodes. Candidate-existence separation instances are actual
material BZC deductions. The agreement proofs themselves are still Ens proofs:
they do not discharge original scoped syntax/context/typing guards, the complete
denotation operator, or the internal material soundness/cardinal/hierarchy
translation. No strengthening of weak GCH or promotion to bare BZC is claimed.

Incremental lookup/substitution/reduction/conversion builds pass with
8/13/8/8 closed reports. Reduction attempts 01--05 record syntax/application
errors, all corrected without changing statements. An expensive setoid search
in conversion_formula_graph was located by a timing profile; that build and
profile were explicitly interrupted (130/143), not successful checks or
compiler counterexamples. Direct applications of the finite-environment
equivalences replace the search. No checking flag or theorem premise changed.
Fresh audit passes with 627 closed reports; the explicit public audit has
38 closed transitive reports. Recursive kernel checks pass with the unchanged
upstream context dependency. Actionlint and all 184 local CI stages pass,
including pristine upstream. Commands, full public types, source hashes and
all diagnostic/verification logs are retained in the original-operations
checkpoint linked from STATE.md. The complete material reduction remains open.

## 2026-10-14 — bounded original weakening by positive least closure

Inspecting original Typing.typ exposes dependencies on Context.index/shift,
Syntax.subst and DefEq.def_equiv. Begin with shift under an arbitrary binder
cutoff rather than assuming a context-lookup or typing table. BoundedWeakening
defines a positive index rule and a positive annotated-term rule using the
existing BoundedClosure compiler. The variable branch uses the independently
defined index least closure; products/lambdas increase the cutoff only for
their bodies. All annotations remain present and are recursively weakened.
Application keeps the cutoff in both children. No calculus rule changes.

Derive exact least-closure agreement for every native original input term
and arbitrary set-valued output, using fixed-point inversion and structural
induction. The native bump function is only a reference in the correctness
theorems, and agrees pointwise with original Context.wr; it is not collected
into a supplied operation graph. The original shift is its cutoff-zero case.

The public weakening_formula quantifies both auxiliary relations in Power H
and certifies their equality with their specified least closures, rather than
receiving an unexplained index relation as a parameter. Its only free set
parameters besides input/output/cutoff are H, omega_codes and Power H. Both
candidate-existence separation instances have actual material BZC derivations.
The correctness statements are Ens agreement theorems with explicit hierarchy
bounds for completeness; they do not derive the entire agreement/soundness
argument internally in BZC. Soundness of the closures needs no hierarchy,
Choice, GCH or original typing-soundness premise.

The node/constructor certificates bound intermediate pair witnesses inside
the encoded node itself. This removes unnecessary hierarchy side conditions
from structural formula correctness. Explicit finite-environment proofs and
direct certificate applications avoid expensive conversion/setoid traversal
through expanded least-closure formulas; no checking flags were weakened.
One diagnostic profile timed out, and a later slow build/profile pair was
explicitly terminated before replacing those expensive proof steps. All
attempts are retained. Final incremental attempt 20 passes with 20 closed
reports. A fresh model audit passes with 590 closed reports; the explicit
public-type audit has 21 closed transitive reports. Recursive kernel checks
pass with the unchanged upstream context dependency, and actionlint plus
all 180 local CI stages pass. No new axiom/admission or disabled check.

Next: bounded original Context.index using the proved shift operation, then
substitution and beta-conversion to encode the original scoped typing guards.
Only then assemble the complete denotation rule operator and prove its
least-closure agreement; material cardinal/GCH/hierarchy bridges and internal
soundness translation remain open. See the weakening checkpoint in STATE.md.

## 2026-10-14 — bounded original syntax, lookup and denotation leaves

Keep the original constructor tags and lambda annotations from
DenotationCoding. BoundedSyntax proves exact shape recognition for all five
constructors, plus context/valuation extension and scope successor. It does
not substitute a bidirectional checker for original typing or claim a full
bounded definition of well-scoped derivations.

Define a tuple-tail graph by bounded formula separation on H x H. Empty
tuples are fixed; malformed non-pair sets need no tail. Use the existing
bounded-recursion certificate on Power(omega_codes x H) and prove its
reference sequence is the actual finite valuation tails, eventually empty.
No range of that native reference sequence is collected in the definition.
Projection of the resulting tail yields the exact original valuation entry
at EVERY Fin index. These theorems need only the supplied hierarchy and
valuation-entry bounds, not Choice, GCH or original soundness.

BoundedDenotationLeaves composes constructor recognition with the actual
singleton-code tripling and the new lookup formula. Its sort/variable
certificates reject other constructor tags; they preserve the SAME original
denotation values, including equality closure. Native syntax inversion is
used to prove correctness, not as an unexplained predicate in the formulas.
The tail graph, tripling graph and recursion have their own bounded syntax
certificates. Original scoped-typing/derivation guards, the remaining three
rule branches and least-closure agreement are still required before the
complete bounded denotation relation exists.

An explicit semantic environment lemma avoids expensive reduction of the
recursion formula in valuation lookup. The earlier slow compiler run and
timing profile both succeeded; they were not timeouts or typing failures.
Exact compiler attempts and fresh audit/CI evidence belong to the dated
syntax/leaves checkpoint linked from STATE.md.

Verification: 11 + 6 closed new source-level reports, 570 from a fresh model
audit, 18 explicit public reports, recursive kernel checks with unchanged
upstream context dependencies, and all 179 local CI stages pass. These
results verify the stated constituents, not the whole-model BZC reduction.

## 2026-10-14 — certify the original selected semantic values

BoundedSemanticOperations composes the existing decoder, dependent-function
set and selector certificates. Its formulas quantify the selected product
code/bijection internally and prove equality with the SAME GlobalOperations
values. Neither a correct selected code nor semantic agreement is assumed as
an extra formula parameter. The existing explicit model and rank/family-bound
premises remain visible in the theorem types.

For lambda values, restrict the body graph to the actual decoded domain and
exclude junk edges with the Cartesian graph bound. For application, unfold
both union-of-fiber steps of the actual inverse application. This certifies
the total operation, including empty/nonfunctional/out-of-domain arguments;
it does not replace application by a beta law requiring argument membership.
The universal family premise and all three operation guards are now checked,
but their composition with original syntactic/typing/lookup guards into the
complete positive denotation operator and least-closure agreement is still
required. No material soundness theorem is claimed.

Use explicit formula environments and witnesses at composition boundaries.
Local opacity for selected projections and concrete Ens application/inverse
definitions prevents pathological elaborator unfolding; it changes neither
the definitions nor kernel checking. Record deliberately terminated compiler
profiles and transient Dune-lock failures separately from type errors and
successful builds. The final module has nine closed source-level reports;
fresh model compilation has 553, the explicit audit has 12, recursive kernel
checks pass with the unchanged upstream context dependency, and all 177 local
CI stages pass. Exact commands/logs are linked from the newest STATE entry.

## 2026-10-14 — localize actual denotation families and encode original judgments

Replace native family witnesses in an auxiliary denotation relation by set
graphs in Power(H x H), using apply_set. Prove unconditional forgetting and
same-value agreement for ALL original typed terms/valid valuations. Derive
the required local code-family extensionality from original coherence;
do not postulate stronger global extensionality or change original typing.
Use the existing ambient model theorem only for this Ens agreement/bound
proof, not as a material BZC soundness axiom.

Encode original terms with distinct constructor tags and preserve lambda
annotations. Encode contexts and valuations by finite tuples, and retain
the scope in each judgment. Prove injectivity and uniform membership in H
using its finite pair closure. This improves the judgment bound to H itself.
The native coding proofs and the bounded tuple/membership formulas do not
yet construct the required recursive relation or its syntactic guard tables.

Compile the actual universal family premise separately: quantify over the
decoded domain, then over H-bounded graph values, extended valuation codes
and child judgment codes. Keep the candidate relation exclusively in a
positive recursive atom. BoundedDenotationFamily proves exact agreement
for this premise in the original extended context/valuation shape. This
certifies a constituent of the denotation rules, not the complete operator
or its least-closure agreement.

BoundedSemanticProduct directly certifies membership and equality of the
actual dependent-function set using the existing bounded decoder and
code-valued family graphs. It avoids constructing a second native family
graph for decoded fibers. Its theorem uses only the hierarchy and code
bounds, not cardinal classification, Choice or original soundness. Selection
and the lambda/application guards still need integration into the operator.

Verification: a fresh model audit compiles with 544 closed reports, the
explicit public audit prints 16 closed reports, recursive checks match the
unchanged upstream dependency context, and all 176 local CI stages pass.
Exact commands and every compiler failure are retained in the denotation
checkpoint linked from STATE.md. These successes do not close the complete
material BZC interpretation obligation.

## 2026-10-14 — justify bounded positive closure without iteration/Replacement

Use a separate positive rule syntax: recursive relation occurrences appear
only positively, and neither bounded guards nor quantifier bounds can refer
to the evolving relation. Compile these rules into the existing pure bounded
set language. Define the least closed relation by intersecting the closed
subsets of the supplied judgment set J, quantifying over Power J, not by
collecting an ordinal sequence or all infinitary derivation trees.

Keep three levels of evidence distinct: Ens semantic equivalence/fixed point;
an actual material BZC derivation of the separation existence instance; and
an arbitrary-membership-structure proof of closure/minimality/fixed point
using only Power Set and the syntactically bounded Separation schema.
The latter also supplies induction for bounded predicates. None of these
is yet the actual denotation rule encoding or original-typed agreement.
Do not turn the remaining agreement goal into a premise of model soundness.

BoundedClosure compiles with ten closed reports. It is integrated into the
audit alias and CI as an additional stage, preserving all existing coverage.
Fresh model compilation, nine explicit transitive assumption audits,
recursive kernel checks and all 172 local CI stages pass. Full verification
and the exact remaining goal are recorded in STATE.md and the dated logs.

## 2026-10-14 — consolidate physical source layout, preserve logical interfaces

Move Interpretation_of_R and ZFC_model into theories as explicitly requested;
do not use the superseded models destination. Preserve every .v source and
all Rocq library names, so downstream imports and theorem types are unchanged.
The original kernel keeps its existing explicitly enumerated Dune theory.

Update current build scripts, CI descriptions, navigation, and guidance.
Keep raw historical logs/packages unchanged rather than rewriting their
recorded commands to imply newer verification. Root and folder READMEs
separate checked public results from material-foundation and external-hardness
obligations. Replace the obsolete arithmetic-only AGENTS scope with current
repo-wide proof integrity, verification, and durable-handoff instructions.
Keep existing CI coverage, timeouts, failure propagation, and pristine baseline.

Verification completed: fresh full build, both original public interpretation
interfaces, model/normalization endpoints, recursive kernel checks, all audit
aliases, and complete 171-stage local CI passed. Record the initial rejected
audit output-basename command as well as its corrected successful invocation.
This is a source-layout change, not a new theorem or a weaker-foundation proof.

## 2026-10-14 — scope the BZC/GCH foundation claim precisely

Audit the actual no-intermediate-cardinal (injection-gap) GCH principle;
do not add initial-ordinal representatives or successor-cardinal existence
silently. A relative V_(omega+omega) countermodel shows that this BZC + GCH
does not itself supply the collected envelope of the current construction.
Existence of the full hierarchy is a sufficient source of the required
rank bounds; its minimality among possible extra axioms is not established.

Global decoder/selector data may live in fixed finite powersets above H;
the set-sized model does not require them to be members of H. This uses
only the ordinary finite set operations once H is available.

Keep the BZC derivability claim OPEN: denotation_family_choice and
paired_relation_choice still use arbitrary-predicate separation. A proposed
bounded material encoding uses a least closed relation over a fixed set J,
quantifying over Power J, but its rule formula and agreement with original
typed denotation must be proved before claiming the full foundation reduction.
The complete audit and exact source references are in ZFC_model/BZC_AUDIT.md.

## 2026-10-14 — discharge original semantic conversion and soundness

Normalize existing ORIGINAL denotation derivations structurally, keeping
their actual values. Derive the required variable certificates from original
valid valuations by induction on context well-formedness; do not restrict
the final model's environments. General certified application uses the
all-rank hereditary theorem for both the codomain and an exposed lambda body.
Normal-form uniqueness and canonical coherence then prove equality of actual
values for originally typed beta-convertible terms. Instantiate the existing
original fundamental theorem with this proved conversion lemma.

ModelSoundness exports original typing soundness, arbitrary-witness
membership/coherence/rank, and actual selector existence with soundness.
Its Bottom code is the original product operation over sort zero and the
identity fiber; its decoding is empty by the proved coding bijection and
the empty fiber. This is external model nontriviality, not internal arithmetic
self-consistency. Keep all hierarchy/classical/cardinal/Choice parameters
explicit. Full ambient semantic soundness is proved; deriving the same
construction internally in BZC + GCH + hierarchy existence remains open.

## 2026-10-14 — all-rank joint hereditary substitution

Use well-founded induction on the cut bound and structural induction on the
full certificate. Choose common syntactic normal forms under binders before
semantic quantification, so empty domains require no witness or choice.
Lift original typed substitutions into the normalized binder independently
of membership. In the neutral-application branch retain the result-type
child; when the function becomes a lambda, derive its actual body value by
semantic beta and invoke the smaller cut rank proved by neutral-head descent.
The resulting theorem normalizes term AND assigned type while retaining both
actual semantic indices for arbitrary ranks. It compiles without a semantic
conversion premise. Certificate totality and agreement with unrestricted
original semantics are still required to obtain original model soundness.

## 2026-10-14 — structural rank certificates and general cut bounds

Use an inductive certificate indexed by both the normal ORIGINAL term and
its normal assigned type, and by both actual semantic values. All semantic
formation/body witnesses are recursive certificates; the neutral application
constructor also retains its normalized result-type certificate. Retain
original binder typing and normality when semantic domains may be empty.
Do not assume certificate totality or replace the original target with it.

Bound the source declaration ranks only for NONVARIABLE substitution images.
This allows lifting under arbitrarily ranked binders. Neutral-spine typing
then proves that every newly exposed lambda has actual domain rank strictly
below the cut bound. The rank-zero simultaneous substitution theorem and
normalized-binder extension compile; general higher-rank hereditary
substitution is still an obligation. A head that stays neutral may have
function rank above the cut bound: use its result-type certificate child.

For root beta with a normal nonlambda argument, derive local body membership
and ranks from certificate children, then preserve the arbitrary canonical
redex value by coherence. Do not generalize this result to lambda arguments
or unrestricted original denotations without the missing proofs.
Validity transport uses actual same-value paired declaration witnesses,
not a constructor asserting the desired validity implication.

## 2026-10-14 — material BZC axioms are not internal model derivations

Define the first-order BZC axioms independently of Ens and PTS semantics.
Include actual von Neumann Infinity and Foundation. The Choice formula has
a graph/no-junk clause and is equivalent to existing ordinary family_choice.
Prove Ens satisfaction and the resulting independent logical soundness with
classical logic and Choice explicit. This does NOT justify constructing
the PTS model inside BZC: the required implication is in the other direction.
The GCH/hierarchy theory and bounded definability of arbitrary denotation
predicates remain open. Follow the user's order: this SAME model first with
the hierarchy-existence assumption, then investigate eliminating it.

## 2026-10-14 — canonical substitution, context transport and ranked root steps

Preserve beta-normal implicit witnesses under substitutions whose images
are normal and not lambdas. This is proved for arbitrary substitutions,
not a finite test suite. In the original PTS a term with type of rank zero
cannot be a lambda: every product type has positive rank. Consequently
normal rank-zero arguments give a genuine semantic substitution base case,
with identical denotation values and unchanged annotations.

For an arbitrary canonical redex denotation with normal original domain,
align its application and lambda witnesses using original typing uniqueness
and normal-form uniqueness. Derive actual product-domain rank descent from
the aligned typing, never from the result term's rank. Root reduction into
canonical denotation additionally requires the proved substitution case;
the general matching root lemma only concludes ORIGINAL denotation.
Local canonical realizations supply actual-witness membership/rank by
unconditional coherence, without an extra semantic-conversion premise.
These local premises and normality restrictions remain explicit. They do
not establish the unrestricted fundamental theorem.

CanonicalApplication removes the old application's explicit coherence
premises using canonical coherence, while retaining the genuine normal
product/normal nonlambda argument restrictions. CanonicalHereditary proves
the rank-one application branch via the actual rank-zero domain. Its normal
lambda case has normal reduct AND normal substituted codomain, with the
same semantic value and original typings. This does not establish the
rank-one SUBSTITUTION case, whose lambda images can expose nested redexes.

Canonical context transport uses original context typing morphisms. Terms,
annotations and normal witnesses are unchanged; no semantic conversion is
needed. It does NOT imply validity transports between converted contexts:
validity additionally compares the semantics of the declaration terms.

Higher-rank hereditary substitution must normalize substituted implicit
witnesses while preserving their values and joint rank/membership evidence.
Raw substitution closure cannot be asserted for lambda images. An NF-based
relation with automatic conversion invariance would still require totality,
compositionality and agreement with the actual model; defining that relation
alone would not solve this obligation.

## 2026-10-14 — independent material language and bounded separation

MaterialSetTheory defines pure first-order membership/equality syntax and
an independent classical natural-deduction system. No deduction constructor
mentions Ens semantics or PTS soundness. Its general logical soundness
theorem explicitly requires satisfaction of the syntactic theory. Embed
the existing bounded formula language with actual membership guards and
state the bounded-separation schema with a fresh output-set variable.

Ens satisfaction of THIS schema is proved using Comp with the predicate
of the actual bounded formula, including its extensionality proof. Thus
the specialized logical soundness theorem discharges theory satisfaction;
classical logic remains an explicit parameter. This is not a definition
of all BZC/GCH/hierarchy axioms, not satisfaction of those axioms, and not
an interpretation of the Ens representation in a weak first-order theory.
Arbitrary Rocq predicates in other uses of Comp remain unaudited until
their bounded defining formulas or eliminations are actually supplied.

## 2026-10-14 — canonical implicit witnesses, not erased annotations

Investigate an auxiliary denotation using beta-normal inferred body types
and application product types. These are type witnesses, NOT new or erased
source-term annotations. Keep the original term/context and the exact same
H, selector and semantic operations. Original typing uniqueness and
Church--Rosser identify normal witnesses syntactically. This permits a
coherence induction on denotation itself, including its genuinely
infinitely branching premises, without a finite-height argument.

CanonicalTypeWitnesses proves existence of the required normal typing
witnesses using original strong normalization and preservation. A direct
normal-or-step proof makes normal-form existence constructive. Lambda
domain annotations remain literally unchanged; only inferred typing
results are normalized. This is syntactic evidence, not a proof that
normalizing a type preserves its decoded denotation.

The auxiliary relation is NOT a replacement target. Its inclusion into
original denotes must preserve the same value. Totality, beta/type
conversion and equivalence with unrestricted denotation remain open.
In particular substitution can create redexes in a normal type, so do not
assert closure under substitution or bootstrap full soundness from
coherence alone. Native typed equality also still needs its own completeness
and semantic proof; these independent prerequisites do not justify each
other circularly.

Possible continuation, NOT PROVED: joint membership and semantic hereditary
substitution for normal terms/type witnesses, following the cut-rank
ordering used by the original Ranks.SL/AL proofs. Newly exposed applications
suggest a smaller domain cut rank. The decreasing measure, all dependent
cases and the semantic theorem must actually be supplied; the syntactic
reference is not itself a semantic proof or a termination assumption.

## 2026-10-14 — native weakening without assuming endpoint regularity

Use an inductive order-preserving context embedding: empty, insert a
natively typed target declaration, or lift both contexts through the same
renamed source declaration. The lift rule needs no typing premise. Prove
preservation of wf/typ/equal mutually; source wf supplies the formation
proof precisely when needed. This avoids hiding native equality endpoint
regularity inside a renaming contract. Context lookup compatibility and
ordinary typing/equality weakening are derived, not assumed. Native
substitution, endpoint regularity and reverse completeness remain open.

## 2026-10-14 — bounded countable selection in actual classification

Use BoundedRecursion to define prefixes by S -> S union {c(X minus S)},
with complement, application and adjoining expressed by bounded formulas.
Project the prefix through the same selector. Prove agreement with the
old chosen sequence, and prove injection directly from the bounded graph.
Route bounded_cardinal_code through the new dichotomy; do not merely add
an unused replacement theorem. The old native sequence remains a reference
for correctness, not the graph used by the new infinite embedding.
Finite-prefix numerical induction and Ens themselves still need a
first-order foundation audit.

## 2026-10-14 — bounds for global data are allowed above H

Retain the actual graph bound in the set-indexed Choice existence proof.
An arbitrary subset_choice X s contract does not constrain garbage edges
of s, so never infer that bound from the contract alone. The existence
theorem chooses a bounded selector and preserves all original witness
values. Decoder edges belong to H by envelope pairing closure, so the
decoder belongs to Power H. Global selector/selection bounds use further
powersets and Cartesian products over H; no unproved membership in H is
asserted. This matches a set-sized structure assembled USING the supplied
hierarchy, rather than incorrectly forcing the whole structure inside it.

## 2026-10-14 — native typed equality as an open conversion prerequisite

The conversion -> realization/coherence -> root-beta route is circular.
Neither raw-term SN nor an unproved finite height of denotes fixes it:
implicit type witnesses can exceed term size, dependent denotation branches
can have no uniform finite witness bound, and substitution can increase
derivation size. The general difficulty and a typed-equality route are
documented by [Siles--Herbelin](https://pauillac.inria.fr/~herbelin/articles/lics-SilHer10-pts-typed-conv.pdf).
The [archived Coq development](https://florisvandoorn.com/ptsf/index.html)
is a reference, NOT an imported theorem or trusted assumption.

Implement only a native mutual typed-equality certificate over existing
Term nat n, with original annotation-preserving projections proved. Do not
silently import an annotation-erasure bridge, change the target calculus,
or assume original-to-certificate completeness. That reverse direction and
the semantic coherence/interpretation theorem still have to be proved.
Projection/reflexivity alone does not break the semantic circularity.

## 2026-10-14 — combine decoder branches with input classification

Before combining branches, prove each application's input is equal to the
appropriate finite/infinite/sort code, with the corresponding exact output.
Use bounded application disjunction over the three already bounded graphs,
separated from Prod omega_codes H. Prove omega_codes equals all_codes and
the complete graph equals the original all_decoding_graph. Preserve the
original decoder and selectors, using equality to justify bounded versions;
do not substitute a new model. The given hierarchy premises are explicit.
This closes the decoder-graph representation gap, not semantic conversion
or derivability of the ambient Ens constructions in first-order BZC.

BoundedDecodedSelection now replaces the code-domain/decoding parameters
by omega_codes/bounded_decoder in the bounded selection graph. Formula
extensionality proves the witness fibers and source domain unchanged.
The selected value is proved equal for the SAME s; ordinary family_choice
still supplies such an s. All typed product sources are covered uniformly.
The old definitions are preserved and related by proved equality, not
silently changed. Fresh build, recursive kernel audit and 147-stage local
CI passed; these are Ens proofs, not first-order BZC soundness certificates.

## 2026-10-14 — exact bounded universe graph and sort decoding

Express universe membership by bounding only the infinite-code indices.
Prove all singleton numerals have an actual Code representative; for each
infinite tag test its recovered index against numeral n or finite_carrier n.
This yields exactly U n, retaining all finite and sort codes. Define the
universe graph by bounded separation, then decode 3*n+2 by two singleton
inversions and bounded tripling. Prove agreement with existing decode for
all sort indices. These are individual branches; their union still needs
off-branch exclusion and full decoder agreement. Semantic conversion and
first-order BZC certification remain unproved. Commit/push is now explicitly
authorized; publish a truthful checkpoint without describing soundness as done.

## 2026-10-14 — infinite decoder uses actual successor tags

Recover the index of repr(infinite n) by one singleton inversion followed
by the uniform tripling graph. Compose with bounded_carrier_graph under
the same supplied hierarchy premises. Prove application, evaluation and
agreement with existing decode for every infinite code. This establishes
the second branch; sort universes and branch combination are still needed
before any claim of a complete bounded decoder. Full soundness remains open.

## 2026-10-14 — uniform code tripling and finite decoding

Generalize bounded iteration to an arbitrary supplied step graph with a
bounded reference family, proved step behavior and uniqueness. Correctness
uses finite separators, not a native graph of the family. Instantiate with
the bounded triple-singleton step on omega_codes; native arithmetic is used
only to verify its uniform numeral(3*n) equation. Combine tripling with the
finite-carrier graph by bounded existential quantification over omega_codes.
The resulting finite decoder handles all indices and the actual 3*n tags.
Do not identify it with the complete decoder: infinite/sort branches and
first-order justification of the Ens framework remain separate obligations.

## 2026-10-14 — certify the existing global coding-witness selector

Specialize bounded formula selection to codeWitnessF and prove its fiber
equals code_witnesses. Define the admissible source domain by bounded
existence of a witness inside the already supplied Cartesian bound. The
resulting graph agrees pointwise with apply_set s (global_code_witnesses H A)
for the SAME s. Prove every typed product's dependent function space is
in that domain under the original cardinal/hierarchy premises. This avoids
changing rank-independent choices and gives the actual model a bounded
graph representation for selection. It does not certify the still-native
decoder or establish semantic conversion/first-order BZC soundness.

## 2026-10-14 — a formula-defined selected graph

For a bounded formula p(x,y), bound its candidate fiber by Power B and
characterize that fiber with the two inclusions. Combine this with the
bounded applyValueF certificate for a selector c. This yields an actual
selection graph by bounded_formula_graph, with function membership and
selection correctness under ordinary set-indexed Choice. Do not extend
the claim to arbitrary semantic predicates: their own bounded definitions
are not supplied by this generic theorem. Denotation coherence/conversion
and first-order BZC proof-system interpretation remain independent gaps.

## 2026-10-14 — choose on a fixed powerset instead of collecting candidates

Refactor bounded_relation_choice through a selector on nonempty subsets
of B. Every candidate set is already a subset of B, so no native
family_range of candidate sets is needed for this use of Choice. The
generic choose_extensional_family theorem remains unchanged elsewhere;
do not infer its arbitrary native-family collection is BZC-justified.
The selected graph still uses native graph, and arbitrary P still needs
its formula specialization to justify candidate separation. This change
narrows an actual dependency of denotation/paired witness selection but
does not complete the first-order foundation or semantic-conversion proof.

## 2026-10-14 — remove native infinite comparison from carrier correctness

Replace carrier_relation in the certificate's correctness proof by a
finite separator built inductively by bounded formula separation. At
index zero restrict the initial value; at each successor retain previous
restrictions and restrict the new value. Prove every separator is closed
under the same successor/powerset operation and forces the correct value
at its index. The proof needs no set of all separators and no native
infinite comparison graph. Keep the earlier comparison lemmas as legacy
facts, but do not use them in carrier_iteration_certificate_correct.
This removes that particular audit concern; it is not a derivation of
the entire Ens construction in first-order BZC or full model soundness.

## 2026-10-14 — uniform carrier graph as least closed relation

Use the least relation containing (zero,omega_codes) and closed under
singleton successor and the certified powerset graph. Candidate relations
are bounded by Power(Prod omega_codes H), so the defining formula has no
unbounded quantifiers. Separation constructs bounded_carrier_graph and
its evaluation is proved equal to carrier n for every numeral. Native
carrier_relation (a sup) is used only as a comparison in the correctness
proof, not as the defined graph. This still leaves a first-order proof
audit: replacing a definition does not automatically eliminate the strength
of auxiliary objects in its proof. No full BZC or soundness claim follows.

## 2026-10-14 — bounded powerset graph using the supplied hierarchy

A bounded powerset formula must carry a bound containing ALL subsets of
its argument; quantifying over an arbitrary ambient set is insufficient.
Prove that adequacy explicitly, then use bounded_formula_graph on Prod W W
for transitive powerset-closed W. Instantiate with the existing supplied
envelope H using envelope_transitive/envelope_power_closed, rather than
adding a new closure premise to the model. The graph evaluates to the
next actual carrier at every index. This certifies the hierarchy's step
operation, not a set-coded recursion collecting all indexed values, and
not the first-order BZC status of Ens or the complete soundness theorem.

## 2026-10-14 — derive arbitrary-denotation regularity from the same conversion premise

Extend RealizationInduction with structural coherence for every typed term,
then membership of every denotation in every denotation of its type, and
universe membership for sort-typed terms. Application coherence transports
codomain typing to the common binder context using original typing
uniqueness/product inversion. All results retain the existing explicit
typed decoded conversion premise; no universal coherence/rank assumptions
are introduced. These are conditional consequences, not a proof of that
premise. In particular they cannot be used circularly to discharge it.
The paper's assertion that the rules are respected supplies no missing
well-founded semantic conversion argument. Full soundness and the BZC
foundation audit remain open.

## 2026-10-14 — assemble realization induction without assuming semantic regularity

RegularTyping is a syntactic induction certificate carrying redundant
type-formation subderivations for lambda, application and conversion.
Proved renaming, substitution, regularity, original-typing embedding and
erasure, and equivalence on original well-formed contexts. No PTS rules
were changed and no semantic assumptions enter the equivalence proof.
This supplies the previously missing induction hypotheses for domain and
codomain realizations. RealizationInduction now proves realization for
ALL original typings under the explicit typed-decoded-conversion premise
and the existing set-construction premises. It assumes no universal rank
bound or component realization beyond what the induction proves.
The conversion premise is not declared as an axiom or hidden in a model
record: it is printed in the theorem type and remains an unproved target.
This is NOT unconditional soundness. Do not use its closed Print Assumptions
report to claim either that premise or first-order BZC derivability.

Before the user's soundness refocus, BoundedFiniteCarriers was completed:
finite_carrier n is the least transitive set containing numeral n as a
subset. A bounded formula quantifies over Power omega_codes; separation
constructs a uniform graph with verified evaluation at every numeral.
It does not yet implement the finite-code tag 3*n or other decoder branches.

## 2026-10-14 — formula-defined function graphs without a Choice premise

Use separation on Prod A B rather than graph A f (whose implementation is
sup-indexed) to construct a graph from a bounded formula p(x,y). Add and
verify general bounded-formula renaming so p is embedded in the edge
certificate without arbitrary Prop atoms. Prove its exact application law,
agreement with graph A f for bounded extensional f, and function membership
and evaluation from totality/uniqueness of p. No family_choice or selected
Ens->Ens function is required. This discharges a generic construction step,
not the bounded definition of the decoder, hierarchy recursion, or the
first-order interpretation of Ens/Prod. Full semantic soundness remains open.

## 2026-10-14 — certify the actual union-of-fiber application

BoundedApplication.applyValueF expresses both inclusions between a proposed
value and the union of the graph's value fiber, using only bounded Formula
constructors. Its correctness does not assume functionality or totality;
the triple-union value_bound supplies a bound for any graph. The original
value_fiber separation is proved equal to separation by applicationF, and
apply_set to the union of that formula-defined fiber. Decoding equality
then has a bounded certificate using the existing decoding graph and its
proved Power(carrier i) value bound. Do not infer bounded first-order graph
existence from this certificate: graph construction, recursion and the
Ens encoding still require the foundation audit. This does not discharge
the open semantic-conversion/fundamental theorem obligations.

## 2026-10-14 — remove redundant beta product-witness premises

Proved lambda_product_body without semantic premises: lambda/product
inversion, original type correctness, and binder typing transport show
that any assigned product's codomain types the lambda body in its annotated
context. Use this in realized_root_beta to transport both fiber denotations
to that context and invoke the existing body-type conversion obligation.
Application domain comparison factors through a denotation of the annotated
domain supplied by its realization. Thus the separate PA/PB premises were
removed, with CA reformulated as conversion of typed domains to the actual
annotation. CA/CB and constituent realization/coherence remain unproved
general facts; this refinement is not a replacement for their joint proof.

Also proved realization transport along context typing morphisms and
well-formed context conversion, and under pointwise set-equal valuations.
These use already proved denotation transport and retain the same value
and type code. They do not imply validity transport when declarations
change: that requires semantic comparison of the declarations, still open.

## 2026-10-14 — arbitrary beta values via derived coherence

RootBeta.realized_root_beta combines the selected shared beta witness with
lambda and application coherence. Lambda coherence needs equality of
decoded domains, not equality of domain codes; generalized its premise
accordingly. Body/argument coherence and local conversion of actual typing
witnesses derive redex coherence, rather than assuming it. Set equality
then transports reduct denotation and result-type membership to any given
redex value. The result type code remains in U k. Universal rank and
membership premises for arbitrary denotations are absent from this route.
The constituent realization/coherence/conversion obligations remain open;
this is not the joint fundamental theorem or a first-order BZC proof.

## 2026-10-14 — construct a shared beta value from realizations

DenotationBeta.realized_beta selects the domain code from its sort
realization and jointly selects ranked body/type witnesses over that
domain. Decoded domain coherence transports argument membership; decoded
codomain coherence supplies ranked pairs from ordinary realizations.
The checked matching-witness beta law and original substitution then give
one value for both redex and reduct, in the actual substituted result type,
whose code lies in U k. No universal rank bound on arbitrary denotations
or assumed redex-coherence premise is used. Realization/coherence of the
constituents still need the joint fundamental proof; this existence result
does not prove arbitrary-denotation preservation by itself.

## 2026-10-14 — ranked witnesses from realizations, not universal rank premises

For lambda, combine a body realization with a realization of its type at
the required sort. Choose the latter's already ranked code and transport
body membership using equality of decoded sets. No code equality or
assertion that every denotation is ranked is needed for this construction.
For application, select a ranked domain/fiber family from their type
realizations, then transport the function's membership to that product.
Generalize product coherence to decoded component equality, which already
suffices for semantic_product_congruence. This removes universal rank
premises from the new application_realization_from_induction theorem.
The required type realizations and decoded coherence remain actual
fundamental-proof obligations; no final soundness theorem is claimed.

## 2026-10-14 — extract arbitrary root-beta witnesses

RootBeta.denotes_root_beta inverts an arbitrary redex denotation and its
function's lambda denotation. Derive the product-witness equalities using
original lambda typing and typing uniqueness, not semantic assumptions.
Original type correctness supplies domain/codomain sorts. Transport both
typing and denotation of the application codomain into the lambda's binder
context before using the local semantic conversion premise. This avoids
requiring conversion for untyped terms or mismatched contexts.
The remaining local domain/codomain conversion, rank bounds, body membership
and argument membership are still obligations of the joint fundamental
proof. They are not added to the model as axioms, nor is a global beta or
soundness contract assumed. This theorem is the root constructor step,
not final unrestricted reduction preservation.

## 2026-10-14 — unconditional type-head normalization

Use the original SN/SNx/WHR_SN machinery to obtain a head form; do not
assume a semantic normalization contract. Original typing rules exclude
sort/product-headed applications and exclude a lambda at a sort type.
Thus well-typed types reduce to sorts, products or variable-headed spines.
Confluence, preservation and typing uniqueness then give a common such
head and equal sort ranks for two convertible well-typed types.
This is only head classification: annotations, product bodies and neutral
arguments need not be fully normal. It does not itself transport denotation
or discharge the joint semantic conversion/rank invariant.

## 2026-10-14 — application coherence transports the binder context

For two application denotations, use original uniqueness_of_typing on the
two product types of the same function, followed by product injectivity.
Derive domain well-typedness from original type correctness and product
inversion; no extra domain-typing contract is needed. The proved binder
context conversion transports the second fiber denotation into the first
context. Semantic application congruence then reduces equality to subterm
coherence and decoded conversion of those particular domains and fibers.
The latter remain local proof obligations, not axioms or a completed
semantic conversion theorem. Do not infer equal decoded fibers merely from
equality of product codes: coding can identify equipotent sets.

## 2026-10-14 — compare lambda result witnesses by original typing uniqueness

DenotationInversion.denotes_lambda_coherence uses original
uniqueness_of_typing to relate the two body-result types. Domain and body
coherence are restricted to the lambda's actual subterms and binder-domain
extensions. The remaining conversion premise concerns only decoded values
of the two body-result types, not equality of the lambda being proved.
Semantic lambda congruence then discharges the constructor case. This is an
induction-step lemma, not a global coherence or soundness theorem; the
conversion premise must still be established in the fundamental proof.
The existing product-coherence lemma now likewise restricts its fiber
coherence premise to members of an actually denoted domain. No caller
depended on the unnecessarily stronger arbitrary-valuation version.

## 2026-10-14 — beta across different product witnesses

Use semantic application congruence before the coded beta law, allowing
the application and lambda witnesses to differ when their decoded domains
and fibers agree. Derive argument typing at the lambda annotation directly
from original redex typing using app/lambda inversion, product injectivity
and typ_conv. Then apply the proved original-syntax substitution theorem.
Do not silently assume the equalities or membership/rank facts: they remain
visible premises of denotes_beta_across_products and obligations of the
future general soundness proof. No global beta/coherence axiom is added.

## 2026-10-14 — lift preservation through original constructors

Prove the six compatible reduction cases directly by denotation inversion,
keeping semantic values/families unchanged and transporting original typing
witnesses with subject/context reduction. Root beta remains separate: do not
add it as an assumed contract and claim a final preservation theorem.
Lambda/application inversion includes EQ closure. Local Opaque for semantic
operations prevents expensive dependent-inversion unfolding only; all
definitions and kernel/guard/universe checking remain intact. Explicit
conjunction splits avoid accidentally descending into set equality proofs.
Binder-body induction hypotheses are restricted to extensions by elements
of an actually denoted domain. Requiring preservation at every valuation
would be too strong for the intended valid-context induction.

## 2026-10-14 — context conversion from original variable typings

Transport denotation with identity simultaneous substitution, once original
variable typings transport. Define structural context convertibility using
only original beta equivalence of corresponding declarations. Prove the
required variable typings from source well-formedness by induction, using
original typ_conv and weakening; then transport denotation both ways when
both contexts are well formed. This is a proved syntactic context-conversion
principle, not an assumed semantic conversion contract. In particular,
context denotation transport does not prove term conversion or transport
valid_valuation across beta-equivalent declarations by itself.

## 2026-10-14 — recover the function's actual product witness

Invert the denotation of the original product syntax, including its EQ
closure, to recover its domain and fiber family. Application must reuse
that family, not choose an independent product witness. Transport function
membership through product equality and argument membership through domain
coherence, then invoke original-syntax substitution for the result type.
The local coherence/rank premises remain unproved induction obligations;
application_realization_from_inversion is not the final soundness theorem.
Product coherence is proved from its two subterm-coherence hypotheses, not
asserted globally. No PTS rule, syntax, conversion or annotation is changed.

## 2026-10-14 — joint selection preserves body/type compatibility

Do not select a body's type code independently from its value and then
assume they are compatible. Select pairs in the explicit Cartesian bound
Prod (U k) (carrier k), using the existing relational-choice theorem. Prove
projection typing and extensionality and preserve the joint predicate
denotes B c /\ denotes t v /\ IN v (decode c). This removes the preselected
codomain-family premise of lambda realization. Pointwise ranked body
witnesses remain a lower-level induction obligation, not an axiom or a
replacement for the final original-typing theorem. This native selection
still requires a first-order bounded predicate certificate.

## 2026-10-14 — bounded witness selection, no class-choice shortcut

Prove extensionality of holds for every syntactically bounded Formula.
Select relational witnesses from Comp B (P x), using a set-indexed family
and ordinary family_choice. The resulting family is apply_set of a set graph
and is EQ-extensional; no meta-level or global choice axiom is added.
Distinguish the general native relational lemma from bounded_formula_choice:
only the latter certifies the candidate predicate as a bounded formula.

For denotation, prove the relation extensional in its binder valuation and
result. Select codomain codes in U k and body values in carrier k. This
discharges product family assembly from the two actual semantic induction
hypotheses in valid contexts. Lambda body assembly still presupposes a
compatible codomain family; proving such compatibility is not replaced by
a premise of a claimed final soundness theorem. Comp of native denotation
is NOT yet certified bounded: its first-order translation remains open.

## 2026-10-14 — structural context validity, explicit rule composition

Define valid_valuation by recursion on context declarations. Each extension
requires a denotation of its declared type and membership of the new value;
it does not quantify over all well-typed terms or assume their soundness.
Prove lookup via denotation weakening and valuation extensionality. Define
realizes as existence of term/type denotations with membership, then prove
sort/variable realization and composition for product/lambda/application.
Application must interpret the original substituted codomain using the
proved denotes_subst, not replace it by an unconnected semantic codomain.

Keep family existence and witness coherence explicit as unsolved induction
obligations. The equality-transport lemma only takes actual set equality;
it is not named or reported as a proof of syntactic conversion. The native
context relation remains subject to the first-order bounded-foundation audit.

## 2026-10-14 — relational denotation and original-syntax substitution

Use a type-directed inductive denotation over unchanged Term nat n. Lambda
and application constructors carry original Typing.typ witnesses to supply
their product type; they are not new typing rules or added annotations.
Do not build semantic membership into the denotation relation as a way of
assuming typing soundness. Prove valuation extensionality, renaming and
simultaneous substitution by induction on denotation. Transport the typing
witnesses with proved original-typing renaming/substitution lemmas.

Single-variable substitution then connects the semantic beta operation to
the original syntactic beta redex and reduct, for matching witnesses and
explicit semantic typing premises. This is deliberately named
denotes_matched_beta: it does not imply arbitrary-denotation coherence,
conversion soundness, or totality. Those remain proof obligations, not
record fields or hypotheses of a claimed final soundness theorem. The
native relation is not yet a first-order BZC interpretation certificate.

## 2026-10-14 — typed global operations before syntax interpretation

Inspection of Syntax.v/Typing.v and paper.tex section rk-model confirms that
application has no type annotation, while the coding inverse depends on its
product type. Do not invent a value-only raw-term evaluator or erase lambda
annotations. Define rank-independent typed semantic operations with product
data explicit, then prove typing, beta and semantic congruence for use in a
typed syntax interpretation. Upstream Inversions.uniqueness_of_typing gives
only syntactic beta-equivalence; semantic conversion and substitution must
still be proved, not assumed from that theorem. The original rules and
syntax remain unchanged.

## 2026-10-14 — rank-independent code selection in the supplied hierarchy

Define candidates from the semantic source set alone, using all universe
codes, their decoding graph, and a common Power(Prod H H) graph bound. Choose
once over nonempty subsets of the bounded candidate space. Do not choose
independently at different ranks. Prove rank admissibility afterward: if a
selected infinite code exceeded a source carrier bound, its coding bijection
would contradict strict powerset growth. Global projections then depend only
on the source set and respect EQ. The supplied hierarchy is explicit and
its identification/existence and first-order bounded construction remain
foundation obligations.

## 2026-10-14 — selected-code projections and semantic congruence

Project witnesses with Cartesian graph maps, preserving the pinned library's
pair encoding. Prove projection beta laws, transport graph/codomain equality
of bijections, and specialize coded_beta to the selected witness. Prove
dependent-product congruence for equal domains and pointwise-equal extensional
fibers, then equality of eligible witness sets and selected outputs at fixed
ranks. This does not replace the original syntax's substitution induction
and does not establish cross-rank coherence.

## 2026-10-14 — code-preserving witnesses and fixed-rank uniform choice

Retain (code, bijection) rather than (carrier, bijection), with the decoded
carrier bounded by Power(carrier k) and related through the decoding graph.
Certify the full predicate in Bounded.Formula. Choose from all nonempty
subsets of carrier(13+k), obtaining one set-coded selection operation for
every product at fixed ranks m,n. This avoids a separate meta-level choice
for each product and does not collect arbitrary Ens -> Ens families. Do not
claim cross-rank coherence or substitution compatibility from this theorem.

## 2026-10-14 — nonempty bounded product-witness sets

Use the decoded-carrier range as the target set for eligible_bijections and
prove it equal to the previously certified bounded decoding range. For rank
k=max(m+1,n), put the actual product and target carriers inside carrier(5+k).
Existing graph/witness bounds then put the eligible set in carrier(13+k).
Use decoded_product_code to prove nonemptiness without assuming it. A generic
choice pullback constructs a graph for an extensional set-indexed family.
Choosing a carrier/bijection pair does not yet choose a syntactic universe
code coherently; retain that obligation rather than identifying the two.

## 2026-10-14 — dichotomy from set-indexed family choice

Use choice on the family of nonempty subsets of X, a subset of Power X.
Native recursion chooses outside each finite prefix. If a remainder is empty,
the prefix enumeration constructs a finite bijection; otherwise the choices
construct an injective countable graph. Family choice is an explicit generic
principle, not a product-coding assumption or global axiom. Combine this with
the powerset hierarchy classification to remove the infinitude side condition
from decoded_product_code. First-order bounded recursion/separation audits
and derivation of cardinal principles in BZC+GCH remain open.

## 2026-10-14 — finite-embedding classification by actual graphs

Compress the selected numeral indices by finite induction, then use an
explicit finite enumeration graph to construct a bijection. For a general
injection into a finite carrier, separate its image inside that carrier and
prove the original graph is a bijection onto the image. This derives the
finite-embedding case with excluded middle explicit, not a cardinality
contract. The finite/countable dichotomy remains a separate proof obligation;
new graph/image constructions still need the weak-foundation audit.

## 2026-10-14 — conditional infinite cardinal classification

Use generic set-cardinal principles, not a code/product-coding contract:
comparability of graph embeddings, and the disjunction X <= K or Power K <= X
whenever omega <= K <= X <= Power K. Induct over the finite powerset hierarchy
to classify countably infinite-or-larger bounded sets, and then exhibit an
allowed code. Specialize using the proved dependent-product upper bound.
Keep these principles and classical logic explicit in theorem types. Do not
claim they have been derived in BZC+GCH or that the finite case is covered.
Carrier-index uniqueness needs only the already proved strict growth theorem.

## 2026-10-14 — bounded comparison gluing and successor

Complete the syntactic certificates for the three separation predicates in
CantorBernstein.v. The successor formula existentially quantifies an element
of the supplied region and its image in B, replacing composed application by
two graph relations. The glued graph formula bounds its endpoints by A and B
and expands the ordered-pair predicate. Transport the existing bijection proof
across extensional equality to the formula-separated graph. The final theorem
keeps excluded middle explicit; no global axiom is introduced. Certificates
for these predicates are not a first-order BZC derivation of the model.

## 2026-10-14 — bounded syntax for the comparison region

After checkpoint 5e08a2c, translate the least-region predicate into a scoped
six-variable bounded formula. Quantify over supplied Power A, A and B, and
replace the composed application term by bounded graph relations. Prove
equivalence under the input injection contracts and equality of the separated
sets. This closes the region's syntactic boundedness audit; successor/gluing
certificates and the full BZC interpretation remain outstanding.

## 2026-10-14 — Schroeder--Bernstein without sequence collection

The pinned ZFC subset and installed Stdlib provided no directly reusable
Schroeder--Bernstein theorem for these set graphs. Construct a least closed
region by separation from A, quantifying over Power A. Prove its one-step
decomposition through another bounded candidate subset, then glue f and the
inverse relation of g to obtain the bijection. The final theorem explicitly
takes excluded middle, as appropriate for a classical set-theory development;
no global axiom is added. Formula-syntax certification, GCH classification
and model soundness remain separate unfinished obligations.

## 2026-10-14 — all-rank decoded dependent-product upper bound

Build Cartesian graph maps explicitly, encode pairs of subsets by disjoint
tags, and propagate square absorption through every powerset level. Combine
with flattening and direct images to get the bound max(m+1,n). For actual
decoded fibers, use their established subset bounds to include their function
space in the constant-carrier function space. This avoids requiring chosen
fiber injections. The result is uniform in m,n,a,b, with no GCH/choice premise.
It proves an upper bound for powerset representatives, not that the product
is equinumerous with an available code. GCH classification and coherent coding
remain required for the original PTS soundness theorem.

## 2026-10-14 — derive the countable subset exponent from Cartesian pairing

After commit 34b85de, combine the explicit flattening injection and powerset
image injection with the countable square bijection. This proves the
countable subset-valued exponent bound, plus a generic square-absorption
lemma and a dependent version with supplied fiber injections. No GCH, choice,
or global family of injections is assumed by the nondependent theorem.

## 2026-10-14 — countable Cartesian base as an actual graph bijection

CountablePairing uses Stdlib.Arith.Cantor's checked pairing/inverse to construct
a graph over the library's set-coded numerals and ordered pairs. Prove graph
typing, functionality, injectivity and surjectivity before exporting the
Cartesian-square cardinal estimate. This is the first Cartesian base needed
for the exponent bound, not the all-rank GCH classification.

## 2026-10-14 — bounded bijection and eligible-witness certificates

BoundedBijections proves syntactic boundedness and equivalence with the existing
bijection definition. Include graph-element shape, totality, functionality,
injectivity, and surjectivity explicitly. Construct eligible_bijections by
separation from Prod T F, with bounded quantifiers over target and graph bounds.
Prove the graph bound omits no eligible bijection, and the full witness set
lies in P^8(W). This supplies a concrete set for later choice; do not replace
the missing GCH classification/nonemptiness proof by an assumed model field.

## 2026-10-14 — bound coding witnesses before selecting them

After checkpoint 5f88ec1, derive the graph bound for any supplied bijection
between subsets of a transitive W, then bound the pair (K,f) in P^7(W).
This validates the needed ambient witness bound without assuming existence
of a suitable cardinal code or bijection. Nonemptiness/GCH and coherent
selection remain explicit missing obligations.

## 2026-10-14 — supplied hierarchy characterization and closure

SuppliedHierarchy uses the membership characterization of a supplied union
of finite powerset levels. Derive powerset/transitive closure and membership
of the actual model's code/carrier/graph constructions; do not assume PTS
model closure as a field. No existence or identification with V_{omega+omega}
is claimed. Next bound the coding witnesses before using set choice.
Corrected the preceding handoff's stage/report counts from the raw logs.

## 2026-10-14 — connect concrete code decoding to hierarchy bounds

CodeHierarchyBounds proves the singleton-numeral base is transitive, every
code universe U_i lies inside it, and decoded members of U_i are subsets of
the corresponding powerset carrier. The decoding graph is typed and bounded
at carrier (i+5). This is model-specific progress toward the supplied
V_{omega+omega} realization. It does not turn Ens.sup into BZC collection,
does not prove coherent cardinal coding/GCH, and does not establish PTS
typing soundness. Keep all those obligations explicit.

## 2026-10-14 — bounded reconstruction of dependent function spaces

BoundedProducts defines graph laws with all quantifiers bounded by A, W,
or a supplied P(W). The five-variable first-order formula has no opaque Prop
atoms or function symbols. The ambient P(A x W) bounds all graph arguments;
this is essential for equivalence to the original unrestricted function_laws.
For a supplied family graph f : A -> P(W), prove equality of the reconstructed
space with dependent_product A (apply_set f), not merely pointwise analogy.
No assumption that the desired PTS model exists is introduced. The typing of
f is an explicit input condition whose model-specific witnesses remain to be
constructed. Keep this distinction and the missing cardinal coding visible.

## 2026-10-14 — reconstruct family ranges from set-coded families

BoundedFamilies replaces sup-indexed family_range in a new construction by
bounded separation from Power W, using a syntactic Formula 3 certificate.
The input is a set graph f rather than a meta-level Ens -> Ens family.
Proved equality with family_range A (apply_set f) for f : A -> Power W,
as well as range and union bounds. This supplied typing premise is a normal
input contract, not evidence that the model's required family graphs exist.
Nor does it certify function_laws itself as bounded. Those are the next
reconstruction obligations; do not claim full BZC soundness from this lemma.

## 2026-10-14 — explicit rank bounds for the existing graph representation

HierarchyBounds uses transitive ambient sets and ordinary powerset iteration,
without assuming closure of a PTS model. The library's ordered pair has an
extra nesting level: bound it in P^3(W), graphs in P^4(W), and the dependent
function space in P^5(W). Indexed family ranges are in P^2(W) when all
fibers are subsets of W. Prove the uniform n+5 estimate, not just samples.
These results bound the existing sup/Comp constructions but do not license
their use in BZC. The next reconstruction must replace indexed constructors
by bounded definitions for set-coded families; an arbitrary Ens -> Ens
parameter is not itself a first-order set-theoretic function graph.
No hierarchy-existence theorem, model closure axiom or soundness hypothesis
was introduced. The immediate target remains the supplied-hierarchy model.

## 2026-10-14 — hierarchy-bounded model first; interpretation afterward

User corrects the foundation goal and sequencing. Reformulate the existing
model in BZC + GCH + existence of V_{omega+omega}, complete its construction
and soundness, and only then seek the stronger interpretation in BZC + GCH.
This supersedes the interpretation-first/two-independent-target wording below.
Use the supplied hierarchy to bound constructions and eliminate stronger
collection/separation uses wherever possible. Any remaining separation must
be explicitly bounded; hierarchy existence alone is not subset comprehension.
The bounded inverse certificate remains useful but is not the main theorem.
No proof claim, PTS rule, or source theorem is changed by this correction.

## 2026-10-14 — bounded syntax certificate for graph inversion

The previous goal-registration turn was progress: it recorded the weaker
targets and an actionable strength audit. This continuation implements the
first certificate rather than merely repeating that audit. BoundedFormulas
has only scoped equality/membership atoms and bounded quantifiers; no opaque
Prop predicates, function symbols or unbounded quantification are admitted
into the syntax. Ordered-pair auxiliaries are bounded inside the pair itself,
matching the pinned library's {{x},{empty,{y}}} representation.

BoundedInverse proves the four-parameter bounded separation formula produces
the same graph as the existing inverse. Ambient Cartesian membership bounds
the witnesses of reverse_edge. This is a semantic equivalence in Ens and a
syntactic boundedness result, not yet a formal BZC derivation or a translation
of all existing Ens constructions into BZC. All nine new audits are closed.
No original PTS rule or goal changed; the overall goal remains active.

## 2026-10-14 — preferred weaker foundation: BZC + GCH

User adds an explicit goal: if possible, obtain an interpretation in Bounded
Zermelo with Choice + GCH, and hence a set-sized model after adding existence
of V_{omega+omega}. “GHZ” is provisionally read as GCH; confirm if corrected.
Track interpretation and set-model realization as distinct unproved claims.
The new goal does not permit assuming model laws or changing the PTS.

ZFC_model/FOUNDATIONS.md records the necessary audit. In particular, closed
Rocq assumption reports for Ens are not proofs of first-order BZC strength.
Arbitrary sup-indexed families, unrestricted Comp predicates, hierarchy
collection and bijection selection must be justified by bounded constructions.
Do not equate external fixed-rank proofs with a uniform internal interpretation.
Preserve existing results; feasibility remains to be determined. No stronger
foundation is to be used silently if the preferred target cannot be obtained.

## 2026-10-14 — powerset images and subset-function exponent step

PowersetEmbedding.v constructs direct images via the existing apply_set.
Set-level extensionality and injection of the original map prove that its
image map on powersets is injective. SubsetFunctions.v constructs the
membership-pair relation of a subset-valued function by separation from
Prod A B. Recovery of every fiber proves the encoding injective. This
gives the concrete exponent step (P(B))^A -> P(A x B), without GCH or choice.
Combining with the earlier fiberwise map gives the corresponding dependent
product bound for supplied fiber injections into P(B).

Do not call this rank-indexed product closure: Cartesian-product estimates,
coherent selection of fiber injections and GCH exact cardinal classification
remain unproved. No model law or cardinal bound is added as an axiom.
All twelve new Print Assumptions reports are closed.

## 2026-10-14 — constructive Cantor theorem and concrete all-rank decoding bound

CardinalGrowth.v proves diagonal non-surjectivity for any extensional map,
then rules out injections Power A -> A using the previously constructed
inverse relation on its image. This needs neither excluded middle nor
choice. Singleton graphs give forward injections, and graph composition
gives transitivity. Every finite powerset iteration strictly increases size.

CardinalHierarchy.v instantiates the arbitrary infinite carriers with the
iterated powersets of omega_codes. Exact code membership and the counting
bijections prove the decoding-size bound uniformly at every rank, with no
carrier assumptions. This removes a real parameter from the construction,
but does not identify powerset iterates with alephs or prove exact product
closure. The GCH classification and exponent bound, coherent cardinal coding
and PTS interpretation remain required; this is not an alternative model
silently dropping those obligations. All fourteen new audits are closed.

## 2026-10-14 — explicit counting bijections and rank-zero carrier bound

CountableCodes.v replaces reliance on a possibly repeating enumeration with
an actual graph bijection U_i -> omega_codes. Number infinite j by j (j<=i),
finite n by i+1+2n, and sort j by i+2+2j. Elementary arithmetic proves this
numbering bijective on the permitted codes. The graph's function laws,
Cartesian bound, injectivity and surjectivity are checked, not assumed.
Existing inverse constructions give a checked round trip. No choice needed.

omega_codes consists of singleton numerals, not von Neumann ordinals.
It is a concrete countably infinite representative. Fixing the rank-zero
infinite carrier to omega_codes proves the decoding bound for all codes
in U_0: finite carriers inject directly, sort carriers use the counting
bijections, and the sole permitted infinite carrier is omega_codes itself.
Higher carriers remain explicit arbitrary parameters; do not claim the
all-rank bound, initial-ordinal hierarchy or GCH product closure from this
base result. All ten new audited theorems are closed.

## 2026-10-14 — dependent-product injection, not assumed cardinal closure

ProductEmbedding.v defines set injections by actual function-set membership
and relational injectivity. Given an extensional family of fiber injections
B(x) -> K, construct the map g |-> (x |-> enc(x)(g(x))) as a set graph.
Prove its typing and injectivity using graph/application extensionality.
When enc is itself supplied as a set graph, application extensionality
discharges the family-extensionality obligation without a new hypothesis.

This is the constructive first inequality of the paper's cardinal argument,
not a renamed premise asserting the dependent-product bound. It still
requires actual fiber injections; their coherent selection and the aleph/GCH
exponent bound are separate unproved obligations. No PTS model-law record or
new axiom has been introduced. All seven new audits are closed.

## 2026-10-14 — concrete inverses and local coded-function laws

SetBijections.v defines a bijection as a member of the actual function set
with relational injectivity and surjectivity. Construct its inverse by
separation from Prod B A, not by choosing inverse values. Prove inverse
typing/bijectivity, both evaluation round trips, and graph composition.
Equinumerosity is an existential over these concrete set graphs; reflexivity,
symmetry and transitivity are proved. No choice or functional extensionality
axiom is introduced. The Cartesian bound is essential when recognizing a
function graph: function laws alone do not exclude non-pair junk elements.

CodedFunctions.v combines those constructions with the dependent-function
graphs. For a supplied ordinary bijection from the dependent product to K,
prove typed encoding/decoding/application and beta, and transport empty-fiber
emptiness to K. This factors out a genuine lemma used by the manuscript;
it is explicitly NOT a soundness theorem with missing model laws moved
into hypotheses. The remaining existence/coherence of cardinal bijections,
aleph/GCH construction and original-typing interpretation remain outstanding.
All fifteen new audited theorems are closed under the global context.

## 2026-10-14 — constructed code universes, parametric infinite carriers

CodeUniverses.v constructs disjoint finite/infinite/sort codes as tagged
singleton numerals in the existing Ens universe. U_i is a subset-indexed
supremum over the codes permitted at level i. Explicit enumeration by nat
proves countability; exact membership proves monotonicity and strict growth.
No countability or code distinctness is an assumed model field.

Extensional decoding is the union of the set of values indexed by codes
whose representations equal the argument. This avoids arbitrary-set equality
decisions and choice. Code injectivity proves the decoding equations. Finite
carriers are bounded-nat-indexed sets of distinct numerals (not asserted to
be von Neumann ordinals); sorts decode to the constructed U_j. An explicit
parameter nat -> Ens supplies the infinite carriers, with NO assumed aleph,
GCH, product-closure or soundness properties. It must later be instantiated
with a genuine hierarchy; the parameter is not a substitute for that proof.

The sort axiom and ordinary decoded-product emptiness now follow from the
construction. The latter still does not establish semantic or syntactic PTS
Bottom nontriviality: the product code and typing interpretation are absent.
All ten new Print Assumptions checks are closed. CI adds the module as a
separate stage and preserves all older stages.

## 2026-10-14 — concrete set application, not assumed model soundness

The latest user explicitly requests finishing the set model, superseding the
old scope exclusion. Inspection found only SetFunctions.v, not a latent
interpreter or pending final soundness lemma. Keep the paper's ZF+GCH
qualification; do not turn the missing cardinal arithmetic, code universes
or coherent coding bijections into assumed model-record fields.

SetApplication.v defines application of ordinary set graphs constructively:
separate the value fiber from Union^3 g and take its union. Three unions are
needed because this ZFC library uses {{x},{empty,{y}}} as its ordered pair.
Prove the fiber characterization and extensionality, graph beta, dependent
application typing/specification, graph reconstruction and function
extensionality. All six audited theorems are closed under the global context.
This avoids choice merely to implement graph evaluation, but does not remove
the manuscript's need for choice/GCH in its cardinal-coding construction.
Graph reconstruction is a set equality, not a new PTS eta-conversion rule.
Add a CI stage for the new module without removing or relaxing existing stages.

Full PTS soundness remains unproved. The next construction is the actual
countable code universes with decoding, followed by finite-aleph/GCH bounds
and coherent coding bijections; graph application alone does not interpret
the cardinal elements that represent functions in the manuscript's model.

## 2026-10-14 — annotation-preserving STLC reduction for completeness

The updated manuscript claims TOWER-completeness of closed well-typed
beta-convertibility. Implement the embedding portion in STLCEmbedding.v,
not an axiom standing for the external lower bound. Independent simple
typing and beta rules share only the original scoped raw syntax. A single
ground type suffices; code its arrows as products and close that type
variable with lambda o:U0. Keep every Church annotation. Normality of type
codes and shape closure under simultaneous substitution imply reflection
of original beta reduction; confluence then implies conversion reflection.
The final theorem packages typing, conversion equivalence and an exact
pair-size increase of 4. All eight new audited results are closed.

Use the Church-style version of Nguyen's Theorem 1 (LMCS 20(3:21), 2024,
https://arxiv.org/html/2305.12601v4), avoiding the manuscript's Curry inference
detour. Linear unification alone does not establish a linear bound for
writing explicit tree annotations. No source hardness theorem or machine
complexity model is in this repository. Consequently this milestone is a
checked reduction supporting the textual completeness proof, NOT a fully
formalized unconditional machine-level TOWER-completeness theorem. Keep
that boundary explicit. Existing normalization operation-cost qualifications
and the conservative-rank repair remain unchanged.

## 2026-10-14 — checked normalization classification with a repaired bound

The semantic head-rank definition is unchanged: rank of the product TYPE of
a redex head, not merely its annotated domain. Typed substitutions, renamings,
and context transport give a structural RankSafe predicate proved equivalent
to RedexBound on original well-typed inputs. Its substitution residual lemma
and the exposed-head lemmas prove strict greedy descent. Thus d-bounded
original-typed terms normalize in d passes; the costed implementation now has
a success theorem, not only an upper bound for unsuccessful attempts.

The manuscript's bridge from maximum abstraction-domain rank B to semantic
(B+1)-boundedness is false under product binders. EstimatorChecks.v proves a
closed witness typed at U3 has estimateRank = 0 and a rank-2 redex head:
B = Pi _:U0.U0, A = Pi _:B.U0,
Pi x:A. Pi y:B. ((lambda z:U0.x) U0) y.
This counterexample does NOT refute TOWER normalization or the success of
the original sharper estimator budget; it refutes that proposed bridge.
Retain rank.agda's faithful translation unchanged and retain the checked
counterexample. Do not silently change the meaning of head rank or input typing.

Use the conservative computed bound 1 + maxRankLiteral t + nodes t for the
automatic normalizer. SortBounds proves the underlying sort bound uniformly
over typed simultaneous substitutions and application spines. This covers
every binder, including products. AutomaticBound proves semantic soundness,
magnitude <= 2*encodingSize+1, and cost <= 7*encodingSize. Normalization.v
combines it with the fixed-rank proof and costs the bound computation as well
as reduction: tower (4*s+3) (18*s+8). All public statements use original typ,
original beta normality and unchanged result typing; no pending proof contract.

The classification is for the documented explicit constructor/callback and
word-operation model with unary-label/index encoding. Cost counters are ghost
accounting, not a claim about running the Gallina unary counters. A separate
machine/extraction or binary-label analysis is not asserted. The sharper Agda
budget is optional future research, not needed for these completed results.

## 2026-10-13 — normalization-complexity library and cost-model separation

- Create independent PTSrk.NormalizationComplexity library under theories,
  depending on the unchanged original kernel; no arithmetic interpretation or
  set-model dependency. Translate rank.agda's reference and optimized variants.
- Prove optimization agreement with the simplified estimator, not an unjustified
  equality between reference and simplified algorithms on ill-typed syntax.
- Count unary labels and variable indices in input encoding. Explicitly charge
  linked-context lookup; state linearity for an abstract word-operation model,
  not Rocq unary-natural bit execution. Prove numeric word-size bounds separately.
- Preserve lambda annotations in greedy reduction. Prove beta soundness and
  exponential/iterated-tower output-size bounds without assuming rank descent.
- Use a checked normal-form test for bounded attempts. Do not call a bounded
  attempt a total typed normalizer until its computed budget is proved sufficient.
- TOWER/ELEMENTARY membership remains open: semantic estimator soundness,
  strict greedy redex-rank descent, and implementation time bounds are still
  required. Closedness/well-typedness restrictions from the paper are retained.
- Add an audit stage to existing CI; no existing stages are weakened or removed.

## 2026-10-13 — instantiate Good and realize all functional axiom indices

- Expose the original Good predicate with a fixed, checked specialization
  term. Its arguments are arbitrary typed d and an exact rank-10 family Q;
  no recursion on host expression trees or new induction principle is added.
- Instantiate Q at the existing annotated invariant_motive. Generic family
  formation and proved beta/renaming equations transport the four constructor
  closure witnesses to the exact binder annotations required by Good.
- Project the uniform negative bounded case from the positive invariant.
  Derive R4 using internal no_back in the large branch, and derive R5 from
  finite equality/order transport or transitivity of the global large bound.
- Package all five original schemes as a uniform Prop-valued existence of
  original PTS typing witnesses. This does not prove the archived generator
  contracts or build the legacy Type-valued witness-selection record.
- Independent functional first-order deduction preservation still must be
  proved. Do not call this axiom-realization milestone the completed Theorem 7.

## 2026-10-13 — multiplication closure with guarded order bounds

- Reuse the addition milestone's negative case eliminator and two-child
  positive-invariant elimination, without changing the carrier or ranks.
- Multiplication propagation requires the OTHER factor to be at least one.
  Keep that premise explicit in both scoped order-bound lemmas. Obtain it
  from equality to a positive numeral or a global large-branch lower bound.
- Handle both zero-factor cases separately, transporting equality through
  multiplication congruence and then using the appropriate original zero law.
  A large factor with a zero factor never enters a propagation branch.
- Cover finite/finite, finite/large, large/finite and large/large branches by
  actual target proof terms. Case analysis only returns the stable CaseAt;
  positive G evidence is retained outside that analysis for invariant closure.
- The next mathematical step after checked closure is Good instantiation at
  the existing rank-10 invariant motive. This does not yet discharge R4/R5 or
  functional first-order deduction preservation.

## 2026-10-13 — addition closure and two-child invariant elimination

- Generalize finite-branch injection to equality with an arbitrary numeral:
  below the cutoff choose the finite branch; above it compose ground order
  with reverse order induced by equality. This remains an internal proof.
- Prove addition's finite/finite branch using original congruence, the existing
  ground-addition theorem, and equality transitivity. Either large operand
  bounds the sum via its original guarded propagation law.
- Package negative case analysis with stable targets and actual context-
  extension callbacks. This reduces nested branch bookkeeping while preserving
  the original PTS typing relation and lambda annotations.
- Compose Positive.extension derivations constructively. Eliminate both child
  positive invariants at the SAME rank-8 answer type; carry their positive G
  evidence and negative cases separately. Feed the parent continuation only
  after independently constructing its G and Case witnesses.
- Addition invariant closure is proved for arbitrary scoped objects, not just
  host expression trees. Multiplication still needs zero/positive-factor cases;
  no bounded-case theorem or Theorem 7 completion follows yet.

## 2026-10-13 — exact-rank functional invariant and successor closure

- Reuse Codes.CaseAt/InvariantAt and NegativeLogic's positive invariant. In
  the functional interpretation both equality and order have rank 6; a
  nonempty flat case list has exact rank 8, independently of cutoff. The
  invariant/motive have rank 10. No cumulativity is used.
- Apply original closed guarded laws in arbitrary contexts by weakening and
  scope-correct substitution. Finite successor branches either advance below
  the bound or provide the global large branch by equality/order congruence;
  a large child propagates by successor order and transitivity.
- Use Positive.extension callbacks when eliminating the invariant under
  continuations. This keeps positive G evidence separate from negative Case
  evidence and lets the successor proof return the parent's SAME rank-8
  answer variable. Negative cases eliminate only into the stable Case target.
- Rewrite a continuation's type through a separately proved equality, not
  its entire typing hypothesis: the latter can inadvertently rewrite the
  context and prevent applying original weakening/extension lemmas.
- Uniform zero and successor closure, motive typing/beta, and case projection
  are proved. Addition/multiplication closure and the final Good instantiation
  remain open; these results alone are not the bounded-case theorem.

## 2026-10-13 — original functional separation and negative ground faithfulness

- Extract the literal two-binder body of Codes.Order, retaining all annotations.
  Prove its two-step reduction and exact equality with the data/law telescope
  and order_suffix. Reduce assembler eq_rect transports explicitly, peel the
  31 product binders and normalize only the remaining closed-substitution goals.
- Obtain observation formation by original subject reduction from Order's
  existing typing theorem. No formation/well-formedness hypothesis is added to
  the public no_back theorem. Lift this closed result under the original LeAt
  binder and use the constructed finite observation to obtain internal Bottom.
- Use no_back plus the existing original order-transitivity law to refute
  every reversed numeral comparison. Partially specialize closed laws to
  residual arrow types; weakening and ordinary arrow introduction/application
  then supply contraposition and permutation of proof arguments.
- Ground order refutation transports the existing term-to-numeral equalities
  through order congruence. Equality implies order on observed terms, so order
  refutation and equality symmetry also give false ground equation refutations
  and uniform R3. A separate equality-table/source bridge is unnecessary here.
- All these are original typ inhabitants, not native-Prop replacements. The
  four-constructor bounded invariant, R4/R5 and independent functional deduction
  preservation remain open; no completion of Theorem 7 is claimed.

## 2026-10-13 — data-only atomic suffix specialization

- Prove telescope prefix preservation from the typed argument-spine relation.
  Embed data-only suffixes with telescope_inclusion and use replace_rename
  pointwise; do not unfold the 23 existential law proofs or assume extensionality.
- The original functional numeral fold in the finite order table reduces to
  the negative entry at min i c and min j c. Backwards-successor separation
  requires c = S n, hence S (S n) selectors; c = n would collapse both indices.
- Export a contextual elimination lemma for the expanded observation. It
  applies real data/law arguments, converts the result to Neg Top and applies
  the actual top proof to obtain Bottom. This is internal PTS typing, not an
  external model argument or a host-Prop arithmetic substitute.
- The source EqAt/LeAt beta/formation bridge is still missing. Neither this
  elimination lemma nor its numeral suffix conversion is advertised as the
  original no_back theorem, negative ground faithfulness, or Theorem 7.

## 2026-10-13 — contextual observation and functional fold equations

- Lift the closed dependent argument spine through the original weakening
  theorem. Track terminal substitutions pointwise and compare replaced terms
  with replace_ext; do not assume function extensionality.
- Choose the finite law terms once, independently of context and the input
  observation proof. Apply the data and law spines sequentially to preserve
  their exact dependent suffix. Connect this theorem to the named source.
- Prove fixed open beta schemas for all four Codes constructors, then
  instantiate them by scope-correct substitution. Numeral folds use the
  functional five-argument carrier; the shared iteration helper is merely
  syntax and does not change the interpretation.
- These results enable, but do not themselves prove, internal no_back.

## 2026-10-13 — binary congruence and order-law observation prefix

- Package binary congruence with all four interleaved guards, retaining the
  original equality-table and binary-operation applications. Specialize the
  existing typed law separately to capped addition and multiplication.
- Extend order congruence through the same four-object discipline, then reuse
  generic reflexivity/transitivity application certificates for Nat.leb.
- Preserve exact source-prefix equalities and dependent suffix substitutions.
  Source matching uses direct application of assemble_prefix_congr; this avoids
  expensive whole-goal reduction/rewriting and changes no source statement.
- All ten arithmetic arguments are now assembled as well. Their rank-five
  formation and beta conversion preserve annotations and multiplication's
  positivity premises. full_observation_specialization reaches the original
  complete nAllObs source, for every named suffix.
- Export observation_certificates and observation_arguments independently of
  any assumed typed observation. This makes the closed finite instance usable
  for future context lifting and internal separation.
- This finishes observation assembly, not Theorem 7. Contextual separation,
  the four-constructor bounded invariant and functional deduction preservation
  remain substantive obligations.

## 2026-10-13 — successor-congruence observation argument

- Retain original predicate, equality-table and unary-operation applications
  in the raw interleaved guard. Prove substitution through that guard and
  exact rank-five formation of its finite specialization.
- Use the checked unary-congruence theorem via beta conversion, preserving
  lambda annotations. Specialize the operation to capped_successor uniformly
  for q>0. No raw selector canonicity is assumed.
- Match the original first sixteen source fields and perform the sixteenth
  dependent application. Fifteen observation arguments remain unassembled.

## 2026-10-13 — equality equivalence-law prefix

- Preserve the source's interleaved object/domain guards for symmetry and
  transitivity, and prove substitution through these raw annotated types.
- Convert predicate/table applications to the existing finite law types using
  beta conversion with exact rank-five formation. Generic certificates work
  for every Boolean symmetric/transitive relation with the stated bounded
  numerical premises; equality discharges these premises without assumptions.
- Source-prefix equalities check firstn 14 and firstn 15 for arbitrary suffixes.
  Actual dependent applications extend the eight-data/four-domain/reflexivity
  prefix through both chosen proof terms. Sixteen further arguments remain;
  this is not yet a closed implementation of the entire observation.

## 2026-10-13 — equality-reflexivity observation application

- Keep the original predicate and relation-table applications in field 104.
  Prove their exact formation and beta conversion to the existing uniformly
  guarded reflexivity certificate; do not substitute a reduced annotation
  without a checked conversion.
- Generalize the relation-table application typing and beta lemma to arbitrary
  ambient scopes. The reflexivity certificate works for any Boolean relation
  reflexive on all indices below q, and in particular finite equality/order.
- Identify the thirteen-field prefix with source assembly for every suffix.
  Apply the equality certificate by tApp and retain the suffix's dependence
  on all five proof arguments. Eighteen further relational arguments remain.

## 2026-10-13 — four-domain-certificate observation prefix

- Package uniform bounded binary-table closure into an interleaved two-object
  PTS certificate. Use guarded_intro and the existing positive delta_binary
  proof; do not apply the rank-at-most-three relational eliminator to the
  rank-four positive membership conclusion.
- Convert each closed certificate to the predicate-application type used by
  the original telescope. Both addition and multiplication discharge the
  generic bounded-table premise uniformly for every q>0.
- Prove simultaneous substitution through the generic binary guard. Identify
  source fields 102 and 103 after all preceding substitutions, retaining any
  suffix dependence on the actual four certificate terms.
- domain_prefix_matches_source checks the original first twelve fields for
  every named body. domain_specialization performs the actual twelve PTS
  applications. This is not the entire observation or an interpretation theorem.

## 2026-10-13 — typed dependent application and ten-argument observation prefix

- Represent an argument spine by original typing judgments at successively
  substituted annotations. Prove arguments_application using only ordinary
  tApp and the simultaneous/single substitution identity; do not replace
  dependent application with a homogeneous list of separately typed terms.
- Prove the eight-data telescope equals assembly of the first eight fields of
  Codes.observation_fields for every named suffix. Repeat the source-prefix
  equality through the zero and successor domain certificate binders.
- Specialize arbitrary typed suffixes through all eight finite data terms and
  the first two domain proofs. The remaining codomain is the exact simultaneous
  substitution, retaining any dependency on the actual proof arguments.
- Reuse Separation.predicate/initial_certificate/step_certificate, which are
  generic finite-membership constructions, not the unary interpretation's O.
  The original functional observation and calculus remain unchanged.
- This is ten of thirty-one arguments, not the complete observation. Binary
  domain closure must still be packaged and its binder conversions checked;
  the nineteen relational proofs must then be applied in their fixed order.

## 2026-10-13 — all five finite order-propagation laws

- Compile unconditional comparisons and one-premise order implications from
  finite expressions. Their PTS bodies have exact ranks two and three,
  respectively. False Boolean premises are handled by the already checked
  negative Horn constructor, not by general positive ex falso.
- Provide separate one- and two-object abstraction theorems, each exporting
  the expanded interleaved domain guards with checked beta conversion and
  rank-five formation. Successor propagation has no dummy second object.
- Retain the observed-one lower bound in each multiplication implication.
  Handle q=1 separately: its sole index is zero. For q>=2 the observed one is
  the native index one, making the numerical product lower bound valid.
- All nineteen relational observation laws now have individual closed PTS
  certificates. This is not yet the complete observation: its eight data and
  twenty-three certificate arguments still need typed dependent assembly.
  The bounded invariant and independent functional deduction preservation
  remain separate unfinished obligations. No interpretation theorem is claimed.

## 2026-10-13 — finite-table expression evaluation and recursion equations

- Introduce a small two-variable expression syntax solely for composing finite
  observation tables. Its denotation is an original annotated PTS term. It is
  not a replacement for the arithmetic-expression domain D or its Good predicate.
- Prove denotation typing, substitution compatibility, bounded numerical
  evaluation and beta evaluation on selector inputs compositionally. These
  lemmas avoid duplicating nested table reductions in each observation law.
- Compile universally valid numerical equations into original PTS negative
  equality inhabitants, then close the two interleaved domain guards. Export
  expanded types with explicit beta-conversion and exact-rank formation proofs.
- Reuse CappedArithmetic.capped_add_succ and capped_mul_succ only as numerical
  side facts. The native observation record is not used as a PTS inhabitant;
  every proof of membership/equality is constructed by checked PTS lemmas.
- All five finite arithmetic equations are now proved. Five finite order laws,
  complete observation assembly, the bounded invariant and independent functional
  deduction preservation remain open. The external set model is out of scope
  under the user's replacement AGENTS instructions.

## 2026-10-13 — finite arithmetic zero laws

- Compile all three zero equations through one guarded, rank-two unary family.
  Its Boolean parameters select the zero argument's side and whether the result
  is zero or the input; they do not add proof assumptions to the public laws.
- Prove every point branch using the existing binary table beta action and
  negative_true, then eliminate positive domain membership through the checked
  guarded telescope lemma. No raw-selector canonicity is assumed.
- Export expanded guarded types and audit their formation and beta conversion.
  The generic constructor requires a pointwise beta equation; each of the three
  public capped-operation laws discharges that equation for all bounded indices.
- Twelve of nineteen relational observation certificates are now available.
  The two successor-recursion equations and five order-propagation laws remain;
  no full observation, separation, bounded invariant or Theorem 7 is claimed.

## 2026-10-13 — finite successor and binary-operation congruence

- Prove generic unary/binary operation congruence from original PTS typing
  and positive domain closure on every selector tuple. On true equality
  branches, native index equality makes the outputs literally identical;
  guarded relation reflexivity constructs their PTS equality certificate.
  Existing capped-operation domain closure discharges all generic premises.
- Generalize Boolean-premise introduction only to negative conclusions of
  rank-one types. A false premise yields Bottom and the negative conclusion
  is constructed by abstraction, not by an unavailable general eliminator.
- Retain the expanded two-/four-object telescopes with interleaved domain
  guards as public types. Check beta conversion and exact rank formation.
  Do not infer canonicity of arbitrary selectors or erase binder annotations.
- These are three more of the nineteen finite relational certificates, not
  the completed observation or Theorem 7. Ten laws, the bounded invariant and
  independent functional deduction preservation remain explicit obligations.

## 2026-10-13 — arbitrary guarded telescopes and finite relational laws

- Factor interleaved selector/domain abstraction into a uniform guarded_intro
  theorem using actual context-extension paths. Open every guard before
  applying delta_eliminate_arguments; never eliminate membership directly
  into the rank-five outer telescope. Prove the telescope's exact rank.
- Compile equality/order transitivity and arbitrary finite-relation equality
  transport using the Boolean Horn branch constructor. Instantiate it with
  fully discharged native truth-table side facts to obtain PTS inhabitants.
- Export the expanded, interleaved-guard law types, not only applications of
  curried family terms. Prove their rank-five formation and explicit beta
  equivalence before converting the constructed certificates.
- These three additional certificates do not by themselves assemble the full
  finite observation or prove Theorem 7. Keep the remaining thirteen relation
  laws, bounded invariant and functional deduction preservation explicit.

## 2026-10-13 — CI interruption and generated-example memory repair

- Distinguish the supplied runner shutdown (143) from a compiler rejection.
  Neither configured timeout had elapsed; the log does not identify the cause.
- Keep generated witnesses compact in Ltac. Compute the scope success tag,
  then kernel-check the selected Gallina expression using the unchanged
  checker and fuel. This avoids expanding a huge syntax tree into the goal;
  it does not remove examples or assume the fallback is typed.
- Preserve signal diagnostics and nonzero exit status. A killed host can still
  prevent artifact upload; shell traps cannot fix hosted-runner shutdowns.

## 2026-10-13 — functional Theorem 7 continuation (not completed)

- Keep the arithmetic-expression carrier and guarded 31-argument observation
  telescope fixed. Theorem 4's unary interpretation is not a replacement for
  this direct functional statement. Source arithmetic operations do not become
  beta arithmetic on expression presentations.
- Proved arbitrary closed-expression evaluation by EqAt, composing the checked
  guarded congruence laws with uniform numeral arithmetic certificates.
  Open-term Good closure supplies observed evidence where those laws require it.
- Atomic stability abstracts the actual full observation telescope and its
  final negative test; fixed certificates are checked in original typ.
- Added actual binary selector tables and positive finite-membership closure.
  Eliminate input membership only at rank-three motives after opening the output
  continuation. Native boundedness is a side condition on indices, not a
  replacement for PTS inhabitants.
- Implemented relation tables and exact-rank lifting, then derived arbitrary-
  arity positive-membership elimination. Guarded equality/order reflexivity
  and equality symmetry are checked closed certificates. Added a uniform
  Boolean Horn-branch compiler producing actual negative PTS conclusions;
  native truth-table validity is only its finite branch side condition.
  The other 16 relational certificates and
  the four-constructor invariant are still required; successful point branches
  alone are not claimed to prove the full observation telescope or Theorem 7.

## 2026-10-13 — complete unary relational Theorem 4

- Proved translated formula stability structurally, including guarded universal
  quantification. Classical elimination constructs original PTS inhabitants;
  no host classical axiom, positive elimination from negative disjunction, or
  change to the PTS rules was used.
- Proved equality transport for every source formula. Bound objects and their
  Good guards are shared between the compared environments; no equality
  invariance of Good is assumed. Binary arithmetic congruence uses annotated
  lambda sections and beta conversion, not eta or annotation erasure.
- Proved every constructor of the independent classical natural deduction
  system sound for the structural translation. Sentence preservation has no
  certificate-record or theorem-soundness premise.
- Connected the concrete SOURCE countermodel to that calculus, proving its
  soundness without classical axioms via decidable atoms and structural
  stability. Universal order reflexivity is underivable there but its guarded
  target translation has the already checked rho witness.
- Assembled Theorem4.theorem4 with all axiom schemes, all classical deductions,
  ground proofs/refutations and nonfaithfulness. The final theorem and each new
  principal dependency pass Print Assumptions with no global assumptions.
  Fresh build and full-suite status are recorded separately in STATE.md.
- Theorem 7, external Bottom nontriviality, internal self-consistency and PTS
  set-model soundness are not consequences claimed by this theorem.

## 2026-10-13 — independent relational syntax and structural translation

- Defined a scoped source language with only 0/S terms and the four atomic
  predicates =, <=, A, M. Source derivability is inductive natural deduction,
  independent of PTS inhabitation, with classical double-negation elimination,
  universal rules with scoped freshness, and full formula equality replacement.
- Falsity, implication and universal quantification are primitive. Conjunction,
  finite disjunction, existential and equivalence are classical abbreviations
  using the manuscript's negative encodings. No source rule assumes target
  soundness, and no native classical axiom was imported.
- Proved structural translation/substitution/renaming and instantiation laws,
  exact formula ranks, and typed/admitted term translation. Ground source terms
  translate to their unary numerals, connecting all four kinds of source atoms
  to genuine PTS proof/refutation inhabitants.
- Proved preservation of the independently stated source axiom schemes, plus
  implication and guarded universal elimination. These do not imply arbitrary
  deduction preservation: stability, equality transport, introduction rules,
  and the derivation induction remain explicit obligations.

## 2026-10-13 — all relational axiom schemes and ground arithmetic

- Proved the full guarded R4 biconditional, not just its forward direction.
  Negative bounded-case elimination uses the checked no_back certificate;
  its target is stable. No positive domain certificate is extracted from it.
- Proved actual unary numeral addition and multiplication by beta conversion
  through fully annotated Church normal forms, with no eta conversion.
  Finite open schemas are substituted at arbitrary terms; index induction
  proves the all-index result, not successful finite examples.
- Used those equations to realize relational R1/R2 with arbitrary admitted
  third arguments, and both proofs and refutations of all ground ternary atoms.
- Added an unconditional all-five-schemes realization theorem in original typ.
  It is explicitly NOT the whole Theorem 4 or the old functional target.
  Independent source deduction preservation, a structural source translation,
  and countermodel soundness/non-derivability remain to be connected.

## 2026-10-13 — uniform unary separation and R3

- Completed the upward separating test with an exact rank-three motive;
  only negative conclusions are obtained from contradictory test evidence.
- Proved unary fold computation on arbitrary scoped arguments by substitution
  into fixed open beta schemas, then induction on the external numeral index.
  Domain annotations are retained and no eta equality is used.
- Instantiated the actual O telescope with all three closed certificates:
  d0, ds and Up. Compact structural telescope types avoid expanding the full
  named order encoding during substitution. No certificate is assumed.
- Proved unconditional uniform no_back, every reversed ground order
  refutation, and all distinct-numeral R3 instances in original Typing.typ.
- Theorem 4 is still incomplete: relational R1/R2, both directions of R4,
  ground ternary arithmetic and independent source deduction preservation
  remain. This is not a claim that Kernel.Theorem5Target (functional) is proved.

## 2026-10-13 — positive finite observations

- Added positive finite membership with rank-3 predicate parameters rather
  than reusing negative disjunction to obtain unrestricted positive results.
- Generic telescope introduction transports actual witnesses only along
  original context extensions; its transport proof uses PTS weakening.
- Instantiated the exact finite delta predicate from the harmonized text.
  All selector certificates and a closed capped-successor certificate are
  checked uniformly in arity. The only bound is q>0, the nonempty telescope
  required for rank four; no raw-selector parametricity is assumed.
- Added transitive assumption audits and dedicated CI stages. No PTS rule,
  target, axiom, admission, eta principle or annotation-erasing bridge changed.
- This is a partial Theorem-4 checkpoint: Up(P), no_back, remaining axiom
  schemes, ground refutations and independent deduction preservation remain.

## 2026-10-13 — relational comparability and uniform finite tables

- Proved the unary relational comparability scheme for all cutoffs, using the
  existing bounded-case invariant, equality-to-order and ground comparisons.
  This axiom does not require finite separation. The original-kernel audit
  states its exact guarded universal type explicitly.
- Added intrinsically scoped finite projection/table builders with uniform
  formation and full-term beta equations. This replaces the need to certify
  the old named assembler's finite table code for the unary interpretation.
  It does not change Domain, Equality, Order, PTS rules, or annotations.
- Capped successor action, separating tests and arbitrary iteration are
  checked, with explicit valid-index bounds. Beta action is not pointwise eta
  reasoning, and no parametricity over all raw selector inhabitants is used.
- The positive delta predicate/certificates and the upward test law still
  need construction. These table lemmas do not by themselves prove no_back,
  R3/R4, ground refutations, or source deduction preservation.
- Expanded CI with finite-table and unary-axiom stages, leaving existing
  stages and timeouts intact. All 27 current unary assumption queries are
  closed. See STATE.md for commands and compiler evidence.

## 2026-10-13 — unary Theorem-4 proof continuation

- Follow the latest request's unary Theorem 4; do not advance the separate
  functional or set-model developments in this session.
- Added fixed closed certificates for the unary basic laws, equality/order
  stability, and a rank-ten positive invariant eliminator. The latter retains
  explicit case-family closure premises and is not advertised as bounded cases.
- Uniform numeral/order proofs use structural application and external
  induction. Variable-arity negative logic uses original typ derivations,
  not a fuel check repeated on finite examples.
- Case_n is exactly the manuscript's flat list of rank-five equalities plus
  one rank-six order atom. Its rank eight, Inv_n's rank ten and both zero
  witnesses compile uniformly. G remains positive and is constructed separately.
- No PTS syntax/rule changes, new axioms, admissions, or positive ex-falso.
  See STATE.md for exact successful and failed compiler transcripts.
- Completed the actual all-cutoff successor closure using stable flat
  elimination, successor congruence and order transitivity. Instantiating
  cases_from_closure with the actual Case_n family now proves the unconditional
  bounded-case lemma for arbitrary Good inhabitants, not expression trees.
- Added a distinct original-typ audit theorem and CI stage. All 15 transitive
  assumption reports are closed; a fresh isolated build of the unary audit,
  old DirectR facade, arithmetic, countermodel and model foundations succeeded.
  This milestone is not Theorem 4: finite separation, complete relational axiom
  realization, ground refutations and first-order preservation remain open.

## 2026-10-13 — imported handoff

- Keep TurtlePU's original scoped beta-only PTS kernel.
- Use arithmetic-expression presentations and certified observations directly;
  no intermediate WF- interpretation.
- Use the modular native target evaluator/checker design; lab code can be
  adapted, not trusted as a bridge to the original typing judgment.
- Keep the section-3 finite observations for INTERNAL arithmetic refutations.
- Reduce the separation API to no_back_n if that simplifies the uniform proof.
  This is a proposed code refactor with an on-paper argument, not compiled yet.
- Set models are excluded. External Bottom-uninhabitation can be a separate
  corollary of normalization/preservation/canonical shapes, not a prerequisite.
- No uniform Theorem 5 proof or successful Rocq build was recorded in this chat.
- User uses ordinary Git and browser GitHub Actions, not gh.

Append dated entries for substantive changes: decision, reason, alternative
rejected, actual evidence and affected theorem statements. Avoid claiming that
an architectural change has been verified before compiling it.

## 2026-10-13 — CI toolchain and local checks

- CI now pins Rocq core 9.2.0, Stdlib 9.1.0, and Equations 1.3.2+9.2.
  The historical upstream uses `Create Rewrite HintDb`, introduced in 9.2;
  run 38328517931 failed parsing it under 9.1.1. The unchanged baseline
  compiled under the updated local toolchain.
- Installed a dedicated native ARM OCaml 4.14.2 switch and matching static
  GMP 6.3.0. Existing Intel Homebrew GMP cannot link with the ARM compiler.
  Local checks use actionlint followed by the actual CI build driver, rather
  than treating YAML parsing alone as workflow validation.
- Repaired evaluator/checker scripts with explicit case analysis, correct
  indexed induction patterns, and properly constrained theorem applications.
  No statements, target rules, assumptions, or checking flags changed.
  Their main soundness theorems compile and report no global assumptions;
  see STATE.md and the infrastructure assumption transcript.
- DirectRCodes excludes Syntax's notation category to avoid the upstream
  lambda/list parser conflict. It still imports the original constructors
  and definitions. DirectRProofs supplies the closed application parameters
  explicitly to `fold_left`.
- An experiment reusing fixed certificate hypotheses in the symbolic tactic
  exposed a further opaque-numeral typing problem and was reverted. Repairing
  that symbolic induction layer remains pending; no uniform theorem completion
  is claimed.

## 2026-10-13 — checked structural and numeral foundations

- Pushed the authorized checkpoint `b6fa20660860258717637426605353e0bf3e38e5`
  with the existing infrastructure fixes, user-supplied handoff, and local CI
  setup. Downloaded `logs/` artifacts were preserved and not added.
- Split the previously monolithic proof dependency into DirectRStructural,
  DirectRFoundations, and the remaining DirectRProofs. Kernel includes
  Foundations, preserving its public names and the Theorem5Target statement.
  CI now reports these two new dependency stages separately without dropping
  any existing stage or relaxing time limits.
- Proved substitution identities without unfolding symbolic numerals or
  closed observation certificates. Direct two-step applications now prove
  observed/admitted successor closure, both uniform numeral families, and
  the ground-addition base case. Their statements use the original typ.
- Added rank-annotated dependent telescopes with explicit annotation formation
  obligations; formation, abstraction, and projection are proved generically.
  Added all-arity selector formation/typing, typed table application, and
  beta-computation to the selected entry. These are not finite tests.
- The new scoped selector implementation is NOT yet identified with the named
  generator's nSelector/nFType encoding. Nor does table application alone
  certify unary/binary capped operation tables, delta elimination, or all
  observation laws. Those integration and realization obligations remain.
- A recursive application-tactic experiment still stalled in the addition
  base case and was removed. The direct base-case lemma compiles. The legacy
  tactic remains only downstream, starting at ground_add_typed's successor
  step; do not treat that source proof as checked.
- The new modules compile under the installed toolchain. Assumption queries
  for telescope formation/abstraction/projection, selector typing/table
  application/computation, both numeral families, and the addition base-case
  application all say `Closed under the global context`.
  Exact transcripts and remaining build status are recorded in STATE.md.

## 2026-10-13 — harmonized Theorems 4 and 7

- The user's harmonized TeX supersedes the old numbering: label main is
  Theorem 4 (unary relational interpretation); thm:direct-R is Theorem 7
  (functional interpretation). Neither is just the old axiom-witness record.
- Completed compilation of the uniform ground addition, multiplication and
  order families, hence R1_realized/R2_realized. Direct structural application
  lemmas replaced the legacy symbolic proof calls. All three main assumption
  queries report no global assumptions.
- Added DirectRUnary for the distinct unary carrier and negative-test
  equality/order. Exact-rank formation, constructor certificates and the
  paper's raw/admitted order-reflexivity terms are checked.
- Added the concrete source countermodel, with proofs of all relational and
  functional axiom schemes and failure of universal order reflexivity. It
  does not replace an independent source deduction system or its soundness.
- Added the functional admitted-reflexivity witness as well. Both target-side
  witnesses are separate from the countermodel's host-logic facts.
- Repaired actual downstream compiler failures: generator notation/type
  inference, explicit intermediate objects in existing native arithmetic
  proofs, and the missing scope parameter in the zero-budget test. No rule,
  target statement, assumption, or CI timeout was weakened.
- User explicitly put the PTS set model in scope as a subsequent task using
  rocq-archive/zfc. Preserve its ZF+GCH premise and audit imported library
  assumptions separately. No model soundness proof has yet been constructed.

## 2026-10-13 — concrete set-function foundations, not model soundness

- Pinned the required Sets/Axioms/Cartesian subset from rocq-archive/zfc at
  ede7126560844c381c2b021003a8dbcb0668ecad, preserving LGPL license and provenance.
  Replaced the removed elimtype tactic only. No logical statement changed.
- Built dependent function sets by separation from a powerset of a Cartesian
  product. Indexing a set directly by all host functions Ens -> Ens would
  exceed the library's set-indexing universe; no universe check was disabled.
- Proved graph introduction, application, uniqueness, beta computation and
  empty-fiber emptiness with the actual set library. All printed assumptions
  are closed. No choice or GCH assumption is needed for these foundations.
- The paper's coding universes/cardinal bound/coherent bijections and original
  PTS typing soundness remain open. This checkpoint does not claim them, nor
  does it call the generic empty-fiber fact a proof of PTS nontriviality.

## 2026-10-13 — completed functional theorem and effective witnesses

Use a separate functional source countermodel with the shared arithmetic
structure to prove nonfaithfulness. Its negative semantics validate all
independent classical deduction rules constructively. No external PTS set
model or native classical axiom enters the interpretation theorem.

Close the Prop-to-Type gap by constructive exhaustive search, NOT choice or
an assumption of generator completeness. DirectRDerivationCertificates
interprets finite trees as original annotated typing derivations. Soundness
and completeness are proved against the unchanged Typing.typ/RankSorts rules.
Beta conversion certificates contain two finite reduction paths to a common
reduct; completeness uses the existing kernel's confluence theorem. Reductions
inside annotations are retained. This does not assert normalization of arbitrary
terms or decidability of typing.

DirectRWitnessSearch enumerates all finite certificates, and Stdlib's
constructive indefinite ground description on naturals selects a successful
stage from its proved existence. All assumptions are closed. This provides
transparent Type-valued witnesses for all axioms and source deductions and
constructs Kernel.Theorem5Target itself. The algorithm is intentionally slow;
the efficient native checker and historical bounded generator remain available,
but their separate totality contracts are not assumed or claimed here.

Theorem7.theorem7 packages all mathematical claims of thm:direct-R. Effective
interfaces accompany it, rather than misrepresenting Prop existence as a
Type-valued function. No rules, source axioms, domain, or theorem premises were
strengthened. Existing relational interpretation remains an independent library.

At the user's request move the existing set-model files from models/ to
ZFC_model/ without changing PTSrkModel or the pinned vendor/zfc dependency.
Update the build target but retain its checks. This is only a relocation of
the incomplete set-model foundations, not a proof of set-model soundness.

## 2026-10-13 — functional equality and deduction preservation

Prove equality transport with two typed Good-admitted environments and internal
equality witnesses. Keep all functional observation premises, deriving GAt from
GoodAt before using symmetry/transitivity/constructor congruence. Transportable
is only a local theorem property, proved for all formulas, never a premise of
the source deduction system or an addition to the domain.

For primitive conjunction/disjunction/existential, reuse the definitionally
equal negative encodings in the transport induction. This does not change the
source syntax or erase any PTS annotation. Preserve the source's actual
natural-deduction rules separately: conjunction and existential elimination
use the already proved stability of the translated conclusion. The existential
eigenvariable case extends the target context by the negated conclusion,
the domain element, Good admission, and the source premise, with explicit
source renaming/substitution lemmas throughout.

Full sentence preservation now compiles in the original typ relation. Do not
equate this Prop-valued constructive existence statement with a Type-valued
effective proof-term selection API. Nonfaithfulness of the independent
functional source calculus and the final theorem package remain separate work.

## 2026-10-13 — independent functional deduction infrastructure

Keep the existing FirstOrder functional syntax and translation, including its
primitive conjunction/disjunction/existential. Define a separate source
natural-deduction relation without target typing/inhabitation in its premises.
Use syntactic source substitutions and proper eigenvariable contexts, not
target inhabitation as a definition of source provability. Adapt structural
proof patterns from the relational development without importing that library.

The original functional R4 (harmonized paper, r:bound) is implication; do not
copy the relational biconditional as a source axiom. Use a classically equivalent
flat negative finite disjunction to match Codes.R4/R5; the source's primitive
binary disjunction remains unchanged. All five independent source schemes now
have unconditional realization theorems for arbitrary scoped environments.

Prove formula formation and stability compositionally for every formula,
including both guarded quantifiers. These are checked prerequisites, not a
claim of deduction preservation or completion of Theorem 7. Equality
replacement and induction over derives remain the next proof obligations.

## 2026-10-13 — independent interpretation libraries

At the user's request, move the DirectR development out of the original
theories/ kernel directory into Interpretation_of_R, with relational/ and
functional/ subdirectories. Each is a separate Dune rocq.theory; the two
interpretation libraries depend on shared infrastructure and PTSrk, never on
each other. No compatibility facade is added to PTSrk: that would introduce
a dependency cycle back from the kernel to its interpretation clients.

Extract CommonCodes (assembler, negative logic, exact-rank lifts, selector
syntax) from functional Codes, which includes those shared definitions.
Extract generic iterations/finite_iterations from UnaryEvaluation, finite
predicate/zero/successor certificates and step_guard from Separation, and
arrow_beta from Unary into Structural. Relational modules may re-export the
extracted APIs, but functional modules import their shared owners directly.
Move functional-specific unfolding out of the shared structural-substitution
tactic and into its Foundations call sites. All term encodings, typing rules
and proof obligations are unchanged. Source countermodel machinery is shared;
the separate external PTS set model stays untouched in models/.

Separate @Interpretation_of_R/relational/audit and
@Interpretation_of_R/functional/audit targets expose the existing assumption
audits. Theorem 4 is complete; the functional directory contains checked
components, NOT a completed Theorem 7. Build evidence and any refactor failures
are recorded in STATE.md. Historical logs keep their original paths.
## 2026-10-13 — normalization cost and semantic rank continuation

Use executable output/cost pairs, with proved projections to the existing
operations, rather than treating output size as runtime. Charge substitution
lifting/renaming and final normal checking explicitly. Costs are ghost
constructor/callback accounting, not the execution cost of unary counters.
The resulting fixed-pass ELEMENTARY and estimator-budget TOWER envelopes
are bounds for attempts; they are not claims that the attempts succeed.

Define TypeRank by original typings of a term and its type at a sort. Define
RedexRank by original product-typed head witnesses and all syntactic occurrence
positions, including annotations. Do not define rank by a successful fuel
budget. Conversion independence and substitution/reduction preservation are
proved using the existing kernel metatheory. A function's argument rank is
strictly smaller, but its result rank is only non-increasing; keep that
distinction in the descent proof. The newly exposed lambda/head bound is now
checked. Substitution residual bounds, context transport, strict descent and
semantic estimator correctness remain obligations, not assumptions.
# arXiv export — 2026-10-17

Keep the editable Markdown/LuaLaTeX manuscript unchanged. arXiv currently
lists XeLaTeX, not LuaLaTeX, so the submission archive must export the already
rendered body and capture the metadata class's actual TeX emission rather than
introducing a second Markdown/YAML parser. The exported main retains renderer
macros and their local style dependencies but never invokes a Lua parser.
Guard only the local markdown.sty's unconditional Lua preloader in the exported
copy; match Markdown's original percent/hash catcodes around the rendered body.
Generate minted v3 caches normally, then enable frozencache with an explicit
non-hidden minted-cache directory. Include the matching minted/latex2pydata
styles and their license headers to pin the cache protocol. Include the bbl
to eliminate server-side Biber requirements. Test an exact ZIP extraction with
three XeLaTeX no-shell-escape passes. This local TeX Live 2026 test is not a
claim of verification on arXiv's TeX Live 2025 deployment.

## 26 October 2026 — hereditary totality versus canonical metadata

The executing hereditary worker remains pure annotated binder-free code.
Generated Normal certificates describe actual bracket/product images; erased
Strong alone omits annotations opened by the algorithm. Actual original PTS
typing and TypeRank discharge the lower-rank recursion; fresh neutral variables
need no value-rank bound. The final total theorem assumes no successful run or
smaller-rank normalizer. The outer traversal separately records typing of
redundant annotations and their numeric domain labels. These conditions still
need a structural source-realization bridge; forward reduction to a typed
normal form cannot supply backwards typing of raw expansion.

Equality of normal native readbacks does not identify all stored metadata.
In particular, a family and its eta expansion may describe the same product
codomain while remaining beta-distinct. No eta equation is added. The next
construction must infer and rebuild metadata from canonical product types.

Native finite atom values retain transparent original syntax. Their proof
adaptation goes through whole typed pairs and small generic classifier-path
lemmas, avoiding expensive re-elaboration of concrete native projections.

## 26 October 2026 — typed bracket compiler specialization

The general source S compiler proof retains the entire ranked residual type
inside its dependent package. Its literal package uses the explicit seven
canonical guard fields used by the assembly theorem; guards-prop supplies a
path from the catalogue's canonical guard expression. This replaces expensive
definitional comparison with an already proved source path. Neither runtime
code nor source equations change. The final compiler recurses on all four
application children and needs only their actual Realizes derivations.

Finite nominal stage comparisons share a telescope readback with a replaced
terminal universe. Structural prefix/domain lemmas and code equality avoid
matching two dependent telescope indices together; the initial such match
produced Cubical computation warnings and was rejected. Target application
chains are proof-side certificates of ordinary guarded applications, not a
second source syntax or an assumed source typing theorem.


## 26 October 2026 — canonical metadata and target guard independence

Canonical metadata fixes one compiler declaration context and requires each
application family to be the literal deterministic bracket of an opened
canonical codomain. Proper retains original Typ evidence for every domain,
opened codomain, head and argument. Original typing recovers metadata omitted
by readback, yielding entire annotated-code uniqueness. The actual full-size
hereditary worker repairs all four recursive annotation children; its all-rank
proof uses the existing original typed substitution and rank descent.

The full-source interpretation may use total target decoder/application
operations whose data computation ignores supplied guards. Invalid target
calls receive independently original-typed fallback values; agreement with
every valid guarded call is proved. These adapters do not change source C,
original PTS rules or the direct binder-free normalizer. Deterministic
proof-side parsing/certificate reconstruction is kept explicit and separate
from that normalizer; no checker relation replaces original Typ.


## 26 October 2026 — computational metadata certificates and source boundary

The public metadata validator uses positive ordinary inductive-equality
witnesses for finite syntax, with proved cubical path conversion and acceptance
on equal inputs. This replaces runtime dependent-Sigma path decisions, whose
J transports blocked even the closed function test. The implementation checks
with --safe, zero warnings, no K or disabled checks. Original Typ remains the
judgment reconstructed by the explicit certificate pass; the direct code
normalizer consumes no native term or proof. Full Type/Term/context repacking
must also make native context indices independent of certificate histories.

Weak C has no established abstraction-image xi or universe-code reflection
path. Runtime strong equality cannot silently be treated as such a C path.
The new independent source relation proves sound image congruence and fixed
head reconstruction. Its sound external five-rule typing calculus has a
classifier-formation bootstrap gap and is explicitly partial. Prefer a
stronger intrinsic Ty-Pi signature with sound restricted image equations,
preserving weak C as reference, over assuming completeness or adding a
general native-to-source quotation rule. No eta/native PTS rule is changed.


## 26 October 2026 — stronger source and deterministic normal records

Keep weak Combinatory/TargetView as references; the canonical compiler helper
cone now explicitly imports StrongCombinatory and is re-elaborated. The three
added equations are restricted by literal compiler-image representation,
finite closed heads, and fixed-rank universe guards. No arbitrary beta law,
native theorem or requested output qualifies an image. Realizes gives the
actual Rep witness and compiler congruence for different represented bodies.
Native interpretation remains a separate obligation.

Normal contexts select native indices from pure telescope/code parsing, with
original typing only as evidence. Type/Term repacking selects all evidence
from deterministic code checks; it does not execute the binder-free normalizer.
The source-equational hereditary induction uses image substitution, restricted
congruence and image beta, and certifies the same existing metadata worker.
Do not infer arbitrary source equality merely from native beta on a possibly
non-Strong input. Source/runtime equations still need their intrinsic bridge.
