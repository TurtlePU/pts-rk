(** A concrete selected-occurrence adapter for the sticky failure phase.
    The source/proof/log/suffix programs below are the EXISTING operational
    constructor projections. No Analysis of the replacement at the expected
    resource classifier is supplied. Bottom is retained literally; the False
    expression is accumulated STATUS, not an assertion about analyse's actual
    target residual (which can revive to true or be absent).
    This is not a complete worker, failure detector, or schedule iterator. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceSubstitutionNativeSelectedRealization ResourceSourceSubstitutionRealization
  ResourceSourceSubstitutionCoverage ResourceAnalysisObservations
  ResourceSubstitutionLowValidityExample.
Import ListNotations.

Module ResourceFailureSelected.
Import CommonCodes Core Structural.
Local Notation carrier := BranchingCarrier.BranchingCarrier.carrier.
Local Notation gen := BranchingCarrier.BranchingCarrier.gen.
Local Notation NumTerm := ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.NumTerm.

Definition source_output {n}(k v hk hv:Term nat n) :=
  ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.project
    k v
    (ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.UnaryTerm TVar k)
    v
    (ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.selected_application k v hk hv).
Definition field_output {n} f(k A q rest hk hA hq hr:Term nat n) :=
  ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.extract_term
    f k A q rest hk hA hq hr.

Lemma source_variable_typed k : Typed ε k carrier ->
  Typed ε
    (ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.UnaryTerm TVar k)
    carrier.
Proof.
  intro H;unfold ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.UnaryTerm.
  rewrite lift_closed_zero;apply BranchingCarrier.BranchingCarrier.pair_application;
    [apply BranchingCarrier.BranchingCarrier.atom_typed|exact H].
Qed.
Theorem source_output_typed k v hk hv :
  Typed ε k carrier -> Typed ε v carrier -> Typed ε hk(NumTerm k) ->
  Typed ε hv(app gen v) -> Typed ε(source_output k v hk hv)carrier.
Proof.
  intros Hk Hv Hhk Hhv;unfold source_output.
  apply ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.project_application;
    auto using source_variable_typed,
      ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.selected_application_typed.
Qed.
Theorem source_output_beta {n}(k v hk hv:Term nat n) :
  source_output k v hk hv =ᵝ v.
Proof.
  apply ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.selected_constructor_beta.
Qed.

Theorem field_output_typed f k A q rest hk hA hq hr :
  Typed ε k carrier -> Typed ε A carrier -> Typed ε q carrier -> Typed ε rest carrier ->
  Typed ε hk(NumTerm k) -> Typed ε hA(app gen A) ->
  Typed ε hq(app gen q) -> Typed ε hr(app gen rest) ->
  Typed ε(field_output f k A q rest hk hA hq hr)carrier.
Proof.
  intros Hk HA Hq Hr Hhk HhA Hhq Hhr.
  pose proof(ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.constructor_application
    k A q rest hk hA hq hr Hk HA Hq Hr Hhk HhA Hhq Hhr)as HC.
  assert(Hsource:Typed ε
    (ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.SourceTerm k)carrier).
  { exact(source_variable_typed k Hk). }
  assert(Hproof:Typed ε
    (ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.ProofTerm A)carrier).
  { unfold ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.ProofTerm.
    rewrite lift_closed_zero;apply BranchingCarrier.BranchingCarrier.pair_application;
      [apply BranchingCarrier.BranchingCarrier.atom_typed|exact HA]. }
  assert(Hstream:Typed ε
    (ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.ConsTerm q rest)carrier).
  { unfold ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.ConsTerm.
    rewrite lift_closed_zero;repeat apply BranchingCarrier.BranchingCarrier.pair_application;
      auto using BranchingCarrier.BranchingCarrier.atom_typed. }
  assert(Hlog:Typed ε
    (ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.LogTerm A q)carrier).
  { unfold ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.LogTerm,
      ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.ConsTerm,
      ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.NilTerm.
    rewrite !lift_closed_zero;repeat apply BranchingCarrier.BranchingCarrier.pair_application;
      auto using BranchingCarrier.BranchingCarrier.atom_typed. }
  unfold field_output,
    ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.extract_term.
  rewrite lift_closed_zero.
  eapply NamedBeta.NamedBeta.named_spine_application with
    (fields:=ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.endpoints)
    (e:=fun _=>None)
    (F:=ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.extract_type)
    (body:=BranchingCarrier.BranchingCarrier.C).
  - unfold ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.endpoints,
      ResourceSubstitutionNativeSelected.ResourceSubstitutionNativeSelected.indices,
      ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.output_terms.
    repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
      [reflexivity|first[exact Hk|exact Hsource|exact Hproof|exact Hstream|exact Hq|exact Hlog|exact Hr|exact HC]|]);constructor.
  - apply NamedTemplates.NamedTemplates.close_evaluate.
  - reflexivity.
  - exact(ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.extract_typed f).
Qed.

Theorem field_output_beta {n} f(k A q rest hk hA hq hr:Term nat n) :
  field_output f k A q rest hk hA hq hr =ᵝ
  ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.field_term f k A q rest.
Proof.
  apply ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.extract_constructor_beta.
Qed.
Theorem proof_output_beta {n}(k A q rest hk hA hq hr:Term nat n) :
  field_output ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.output_field
    k A q rest hk hA hq hr =ᵝ q.
Proof. exact(field_output_beta ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.output_field k A q rest hk hA hq hr). Qed.
Theorem used_output_beta {n}(k A q rest hk hA hq hr:Term nat n) :
  field_output ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.used_field
    k A q rest hk hA hq hr =ᵝ
  ResourceSubstitutionNativeSelectedRealization.ResourceSubstitutionNativeSelectedRealization.LogTerm A q.
Proof. exact(field_output_beta ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.used_field k A q rest hk hA hq hr). Qed.
Theorem rest_output_beta {n}(k A q rest hk hA hq hr:Term nat n) :
  field_output ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.rest_field
    k A q rest hk hA hq hr =ᵝ rest.
Proof. exact(field_output_beta ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.rest_field k A q rest hk hA hq hr). Qed.

(** The SAME independently supplied scope proof for the replacement classifies
    the actual source projection. No scope is obtained from low Bottom. *)
Theorem source_output_scope n k v hk hv scope :
  Typed ε k carrier -> Typed ε v carrier -> Typed ε hk(NumTerm k) ->
  Typed ε hv(app gen v) ->
  Typed ε scope(ResourceSourceSubstitutionCoverage.ResourceSourceSubstitutionCoverage.ScopeAt n v) ->
  Typed ε scope(ResourceSourceSubstitutionCoverage.ResourceSourceSubstitutionCoverage.ScopeAt n
    (source_output k v hk hv)).
Proof.
  intros Hk Hv Hhk Hhv Hscope;eapply(tConv(r:=12));[exact Hscope| |].
  - apply ResourceSourceSubstitutionCoverage.ResourceSourceSubstitutionCoverage.scope_at_sorted.
    now apply source_output_typed.
  - symmetry;apply ResourceSourceSubstitutionCoverage.ResourceSourceSubstitutionCoverage.scope_at_equiv.
    apply source_output_beta.
Qed.

Definition status := app InternalComparisonFolds.InternalComparisonFolds.leaf
  (GuardedTables.GuardedTables.point false).
Lemma status_typed : Typed ε status InternalComparisonFolds.InternalComparisonFolds.expression.
Proof.
  apply arrow_application with(A:=GuardedTables.GuardedTables.boolean);
    [exact InternalComparisonFolds.InternalComparisonFolds.leaf_typed|
     exact(GuardedTables.GuardedTables.point_typed false)].
Qed.
Lemma status_is_false : close ResourceExpressionValidity.ResourceExpressionValidity.False eq_refl=status.
Proof. reflexivity. Qed.

Definition ObservationAt {n}(s m d g A e:Term nat n) := NamedBeta.NamedBeta.apply_spine
  (lift_closed(ResourceAnalysisObservations.ResourceAnalysisObservations.observation false))[s;m;d;g;A;e].
Definition abort_at {n}(s m d g A h:Term nat n) := NamedBeta.NamedBeta.apply_spine
  (lift_closed(ResourceAnalysisObservations.ResourceAnalysisObservations.abort false))
    [s;m;d;g;A;lift_closed status;h].
Theorem abort_application {n}(G:Ctx nat n)s m d g A h :
  Typed G s(lift_closed carrier) -> Typed G m(lift_closed carrier) ->
  Typed G d(lift_closed carrier) -> Typed G g(lift_closed carrier) ->
  Typed G A(lift_closed carrier) -> Typed G h(lift_closed Bottom) ->
  Typed G(abort_at s m d g A h)(ObservationAt s m d g A(lift_closed status)).
Proof.
  intros Hs Hm Hd Hg HA Hh;unfold abort_at.
  eapply NamedBeta.NamedBeta.named_spine_application with
    (fields:=ResourceAnalysisObservations.ResourceAnalysisObservations.globals++[(6,NClosed Bottom)])
    (e:=fun _=>None)
    (F:=lift_closed(ResourceAnalysisObservations.ResourceAnalysisObservations.literal_abort_type false))
    (body:=napps(NClosed(ResourceAnalysisObservations.ResourceAnalysisObservations.observation false))
      (map NVar[0;1;2;3;4;5])).
  - unfold ResourceAnalysisObservations.ResourceAnalysisObservations.globals,
      ResourceAnalysisNative.ResourceAnalysisNative.indices.
    repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
      [reflexivity|first[exact Hs|exact Hm|exact Hd|exact Hg|exact HA|
        exact(lift_closed_typed G _ _ status_typed)|exact Hh]|]);constructor.
  - apply NamedTemplates.NamedTemplates.evaluate_close.
  - unfold ObservationAt;eapply NamedAbstraction.NamedAbstraction.evaluate_napps;
      [repeat constructor;reflexivity|reflexivity].
  - apply lift_closed_typed.
    exact(ResourceAnalysisObservations.ResourceAnalysisObservations.literal_abort_typed false).
Qed.

Definition selected_observation {n} s g A k v q rest hk hv hA hq hr(h:Term nat n) :=
  abort_at (lift_closed s)(lift_closed(source_output k v hk hv))
    (lift_closed(field_output ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.output_field
      k A q rest hk hA hq hr))(lift_closed g)(lift_closed A)h.
Theorem selected_observation_typed {n}(G:Ctx nat n)s g A k v q rest hk hv hA hq hr h :
  Typed ε s carrier -> Typed ε g carrier -> Typed ε A carrier ->
  Typed ε k carrier -> Typed ε v carrier -> Typed ε q carrier -> Typed ε rest carrier ->
  Typed ε hk(NumTerm k) -> Typed ε hv(app gen v) -> Typed ε hA(app gen A) ->
  Typed ε hq(app gen q) -> Typed ε hr(app gen rest) -> Typed G h(lift_closed Bottom) ->
  Typed G(selected_observation s g A k v q rest hk hv hA hq hr h)
    (ObservationAt(lift_closed s)(lift_closed(source_output k v hk hv))
      (lift_closed(field_output ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.output_field
        k A q rest hk hA hq hr))(lift_closed g)(lift_closed A)(lift_closed status)).
Proof.
  intros Hs Hg HA Hk Hv Hq Hr Hhk Hhv HhA Hhq Hhr Hh.
  unfold selected_observation;apply abort_application;try exact Hh;
    apply lift_closed_typed;auto using source_output_typed,field_output_typed.
Qed.

(** Decisive regression: enter failure from the ACTUAL rejected source's
    Valid predicate. The context is not postulated to contain Bottom.
    The retained resource classifier is the old []=>o label, while the
    actual projected constant has classifier o. No high target Analysis
    or target-resource-residual agreement is claimed. *)
Definition mismatch_source_output := source_output
  (BranchingCarrier.BranchingCarrier.quote(encode_nat 0))
  (BranchingCarrier.BranchingCarrier.quote(encode_term
    ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.replacement))
  (ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness 0)
  (BranchingCarrier.BranchingCarrier.generation4(encode_term
    ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.replacement)).
Definition mismatch_field_output f := field_output f
  (BranchingCarrier.BranchingCarrier.quote(encode_nat 0))
  (BranchingCarrier.BranchingCarrier.quote
    ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.classifier)
  (BranchingCarrier.BranchingCarrier.quote ResourceTyping.ResourceTyping.rconst)
  (BranchingCarrier.BranchingCarrier.quote(Atom GEmpty))
  (ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness 0)
  (BranchingCarrier.BranchingCarrier.generation4
    ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.classifier)
  (BranchingCarrier.BranchingCarrier.generation4 ResourceTyping.ResourceTyping.rconst)
  (BranchingCarrier.BranchingCarrier.generation4(Atom GEmpty)).
Definition mismatch_observation {n}(h:Term nat n) := abort_at
  (lift_closed(BranchingCarrier.BranchingCarrier.quote(encode_nat 0)))
  (lift_closed mismatch_source_output)
  (lift_closed(mismatch_field_output
    ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.output_field))
  (lift_closed(BranchingCarrier.BranchingCarrier.quote(Atom GEmpty)))
  (lift_closed(BranchingCarrier.BranchingCarrier.quote
    ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.classifier))h.
Definition mismatch_observation_type {n} : Term nat n := ObservationAt
  (lift_closed(BranchingCarrier.BranchingCarrier.quote(encode_nat 0)))
  (lift_closed mismatch_source_output)
  (lift_closed(mismatch_field_output
    ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.output_field))
  (lift_closed(BranchingCarrier.BranchingCarrier.quote(Atom GEmpty)))
  (lift_closed(BranchingCarrier.BranchingCarrier.quote
    ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.classifier))
  (lift_closed status).
Lemma mismatch_source_typed : Typed ε mismatch_source_output carrier.
Proof.
  unfold mismatch_source_output;apply source_output_typed;
    auto using BranchingCarrier.BranchingCarrier.quote_typed,
      BranchingCarrier.BranchingCarrier.generation4_typed,
      ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness_typed.
Qed.
Lemma mismatch_field_typed f : Typed ε(mismatch_field_output f)carrier.
Proof.
  unfold mismatch_field_output;apply field_output_typed;
    auto using BranchingCarrier.BranchingCarrier.quote_typed,
      BranchingCarrier.BranchingCarrier.generation4_typed,
      ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness_typed.
Qed.
Theorem mismatch_output_equations :
  mismatch_source_output =ᵝ BranchingCarrier.BranchingCarrier.quote(encode_term
    ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.replacement) /\
  mismatch_field_output ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.output_field
    =ᵝ BranchingCarrier.BranchingCarrier.quote ResourceTyping.ResourceTyping.rconst /\
  mismatch_field_output ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.used_field
    =ᵝ BranchingCarrier.BranchingCarrier.quote
      (ResourceSubstitutionListsRealization.ResourceSubstitutionListsRealization.log_code
        [(ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.classifier,
          ResourceTyping.ResourceTyping.rconst)]) /\
  mismatch_field_output ResourceSubstitutionNativeSelectedConsumers.ResourceSubstitutionNativeSelectedConsumers.rest_field
    =ᵝ BranchingCarrier.BranchingCarrier.quote(Atom GEmpty).
Proof.
  split;[apply source_output_beta|]. split;[apply proof_output_beta|].
  split;[apply used_output_beta|apply rest_output_beta].
Qed.
Theorem mismatch_source_scope :
  Typed ε
    (ScopeRealization.ScopeRealization.scope_witness
      ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.replacement)
    (ResourceSourceSubstitutionCoverage.ResourceSourceSubstitutionCoverage.ScopeAt 0 mismatch_source_output).
Proof.
  apply ResourceSourceSubstitutionCoverage.ResourceSourceSubstitutionCoverage.scope_from_computation;
    [exact mismatch_source_typed|apply source_output_beta].
Qed.
Theorem mismatch_classifier_remains_distinct :
  ResourceTyping.ResourceTyping.ground <>
    ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.classifier /\
  ResourceTyping.ResourceTyping.infer 0
    ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.replacement
    ResourceTyping.ResourceTyping.rconst=Some([],ResourceTyping.ResourceTyping.ground).
Proof.
  split;[exact ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.classifier_mismatch|
    exact ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.target_infer_ground].
Qed.
Lemma bottom_sorted : Typed ε Bottom(𝓤 1).
Proof. exact(tPi(tU ε 0)(tV(ε & 𝓤 0)fzero)). Qed.
Theorem actual_false_entry p :
  app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ
    GuardedTables.GuardedTables.point false ->
  Typed(ε & ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.ValidAt p)
    (var fzero)(lift_closed Bottom).
Proof.
  intro He;eapply(tConv(r:=1)).
  - exact(tV(ε & ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.ValidAt p)fzero).
  - exact(lift_closed_typed _ _ _ bottom_sorted).
  - change(shift(ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.ValidAt p)
      =ᵝ lift_closed Bottom).
    rewrite <-(lift_closed_zero(ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.ValidAt p))at 1.
    rewrite <-lift_closed_shift.
    apply rename_equiv.
    exact(ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.false_residual_valid_beta p He).
Qed.
Theorem mismatch_from_actual_source_valid : exists p source_witness source_scope,
  Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
  Typed ε source_witness(ResourceAnalysisRealization.ResourceAnalysisRealization.AnalysisAt
    0(encode_term ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.source)
    ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.proof []
    ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.classifier p) /\
  Typed ε source_scope(ResourceAnalysisScope.ResourceAnalysisScope.ScopeAt
    0(encode_term ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.source)) /\
  app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ
    GuardedTables.GuardedTables.point false /\
  Typed(ε & ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.ValidAt p)
    (mismatch_observation(var fzero))mismatch_observation_type.
Proof.
  destruct ResourceSubstitutionLowValidityExample.ResourceSubstitutionLowValidityExample.source_native_realized
    as[p[hs[sc[Hp[Hs[Hsc He]]]]]].
  exists p,hs,sc;split;[exact Hp|]. split;[exact Hs|].
  split;[exact Hsc|]. split;[exact He|].
  unfold mismatch_observation,mismatch_observation_type;apply abort_application.
  - apply lift_closed_typed,BranchingCarrier.BranchingCarrier.quote_typed.
  - apply lift_closed_typed,mismatch_source_typed.
  - apply lift_closed_typed,mismatch_field_typed.
  - apply lift_closed_typed,BranchingCarrier.BranchingCarrier.quote_typed.
  - apply lift_closed_typed,BranchingCarrier.BranchingCarrier.quote_typed.
  - exact(actual_false_entry p He).
Qed.

End ResourceFailureSelected.
Print Assumptions ResourceFailureSelected.field_output_typed.
Print Assumptions ResourceFailureSelected.source_output_scope.
Print Assumptions ResourceFailureSelected.selected_observation_typed.
Print Assumptions ResourceFailureSelected.mismatch_from_actual_source_valid.
