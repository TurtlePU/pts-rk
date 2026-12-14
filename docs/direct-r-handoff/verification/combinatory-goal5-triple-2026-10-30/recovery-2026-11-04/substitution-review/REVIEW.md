# Read-only substitution and native-regularity review

Reviewed the three final isolated prototype sources and the existing native
interfaces. No proof file was edited and no proof checker was run for this
review. `sources.json` records the inspected bytes. Focused acceptance below
is reported from the owner's retained results, not a fresh/kernel acceptance.

## External prototype

`ResourceSubstitutionRevival.v:23–36` exhibits the original beta step with an
arbitrary retained annotation, a positive source Analysis with false residual,
and a positive target Analysis with true residual at the SAME literal context
and result type. Every declared resource type is formed. This rules out
unrestricted all-candidate Boolean equivalence for naive proof substitution;
it is not a counterexample to original typed subject reduction or normalization.
It strengthens the earlier order-change and positive-to-structural-failure
boundaries rather than replacing them.

`ResourceSubstitutionRegularity.v:22–52` proves external resource context/type
formation from the independent Derives/Arguments rules, then from successful
Analysis evaluation via actual `infer_sound`. Neither original PTS typing nor
desired target acceptance is a premise. Lambda annotations remain ignored by
these auxiliary resource rules; the result is not original-PTS adequacy.

`ResourceSubstitutionHead.v` passes the substantive coverage review:

- `original_beta:27` keeps the literal annotation and uses exact substitution
  through `shift k` for `(lambda x. x k) u -> u k`.
- `source_analysis:39`, `target_analysis:56` retain separate ordered contexts
  `Gk ++ Gu` and `Gu ++ Gk`. Only an external Permutation is later concluded.
- `compatible_evaluation:63` proves **evaluation equality**, not equality of
  expression trees. Source retains `type_expression F` and `Compare F F`.
  If the argument residual is true, `analysis_type_guard` derives the former;
  if it is false, both conjunctions are false. This uses independent argument
  Analysis at `F = [A] => B`, not target acceptance.
- `source_components:101` reconstructs both children from an arbitrary source
  Analysis at the fixed proof spine. `accepted_source_forward:128` extracts
  `C=A` and `U=F` from actual retained comparison truths, constructs target
  Analysis/acceptance, and proves the context permutation. It adds no target
  graph, validity or classifier-formation premise.
- `parse_head:167` is total syntax-only recognition. `parse_head_exact:214`
  and `parse_head_failure:280` characterize exactly the fixed spine, not all
  resource proofs. `contract_head:176` retains the discarded expected F.
  `parser_accepted_source:236` composes recognition with the real accepted-case
  coverage; it does not inspect acceptance to synthesize its output.
- `compatible_checker_outcomes:256` gives acceptance and rejection iff ONLY
  for independently analysed matching classifiers. Both endpoints then have
  positive Analysis, so rejection here is a false residual. It does not claim
  preservation of structural failure for arbitrary inputs.
  `incompatible_source_rejected:271` correctly makes no target-rejection claim.

Owner results: Revival04 exit0, Regularity03 exit0, Head22 exit0 with11 CLOSED
reports. The parser extension closes the previous review's fixed-spine
recognition boundary. General recursive substitution remains outside scope.

## Smallest next native contract

The useful result is an ORIGINAL-PTS inhabitant of

    Analysis s m d G A e -> Valid e -> Type.Valid A.

Its companion for ArgumentGraph must use the argument-list classifier As:

    ArgumentGraph s u As ds G e -> Valid e -> Types.Valid As.

A joint invariant should additionally recover a genuine low predicate
`ContextValid G` meaning validity of every retained declaration type.
Analysis and ArgumentGraph have DIFFERENT index layouts: the latter carries
As at index2 and G at index4, whereas Analysis carries G at index3 and A at4.
This contract is not proved by the external regularity theorem.

Existing `ResourceAnalysisNative.v:41–42,86–101` fixes the two induction
motives at U4 and graph fibres at U12. `ResourceAnalysisValidity.v:20–43,163`
already produces only `Can2(Eval e)` by such a fold. The desired low validity
implication fits: a Church pair of two U1 predicates has rank3, and
`Unit3 -> (Valid e -> Pair1(ContextValid G,Type.Valid A))` has exact rank4.
If its methods were constructed, the complete consumer can have full type U13.
This is a rank calculation for the proposed conclusion, not a checked native
typing theorem or proof that all methods close.

## Genuinely missing native methods

1. **Comparison truth transports the type observer.** Argument-cons needs
   `Trace(T,A,z,b) -> Holds b -> Type.Valid T -> Type.Valid A` (and preferably
   the list-observer analogue). Existing `ResourceComparisonGuards.guard`
   gives Can2 b, not this implication. Diagonal truth and standard quoted
   comparison agreement do not supply it for arbitrary accepted Trace values.
   This avoids demanding raw C1 equality or assuming b equals the comparison
   compiler. A padded low implication fits Trace's motive U4; its full proposed
   consumer type is U9. Constructing the finite-state transport remains work.

2. **A low context-type observer and operation consumers.** Existing
   `ResourceContextOperationsNative.v:39–47` accepts arbitrary declaration A;
   Ctx means occurrence-list shape, not type validity. Needed contracts are
   `App G D H -> ContextValid G -> ContextValid D -> ContextValid H`,
   `Bnd G As -> ContextValid G -> Types.Valid As`, and
   `Out G D -> ContextValid G -> ContextValid D`, with actual nil/cons laws.
   Their low conclusions fit motive U4; proposed full ranks are11/7/11.
   `ResourceContextOperationLaws.v:15–68` proves right-unit and shape projections
   only. No native ContextValid checker/consumers were found. A finite raw-code
   observer may ignore occurrence indices while retaining their order, since
   the separate Num/operation graphs already carry index provenance; this is
   a design option, not an implemented checker.

3. **Canonicality/generation cannot be smuggled into the low motive.** Actual
   `ResourceTypeAutomatonNative.valid_intro/valid_elim` at229–254 require Gen4
   for both raw children, not just their low validity. Gen4 has fibre U6 and
   cannot be inserted into a U4 motive. Even a conventional Church pair joining
   CanState (U3) to low validity reaches U5. Analysis's recursive fields become
   induction hypotheses in the fold; the original child graph cannot simply
   be reused as an extra argument without constructing a stronger eliminator.
   A separately proved low finite-state observer invariant or justified
   opened-output-algebra construction is still needed. This is a concrete
   rank/proof-design obligation, not an impossibility claim.

4. **Validity splits require real guards.** The existing Boolean conjunction
   eliminators use canonicality. The old graph guard gives it for a complete
   graph, but a new recursive regularity fold must explain how each method
   obtains the child guards it consumes. Can2 alone never establishes validity.

The bounded next experiment should therefore isolate the native comparison
observer transport and the precise low context invariant before claiming a
general native regularity fold. The function-head FORWARD accepted-source
result does not need reverse regularity to be a useful external milestone.
An internal inverse map for the compatible case must actually recover the
extra typeF check; a Prop implication is not that inhabitant. No general
native substitution, PTS adequacy or internal-consistency conclusion follows.
