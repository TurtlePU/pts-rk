(** Numerical composition through the actual six-rule source producer.
    All raw inputs and all option outcomes are covered. The bound concerns
    the declared stored fields and primitive charges, not a native execution
    witness, bit runtime, or membership in the intended arithmetic cut. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes StructuralCodes
  CertificateSerialization ContextLookupCodes PositiveNormalizationCertificates
  PositiveNormalizationSerialization PositiveNormalizationSyntaxBounds
  PositiveNormalizationSourceCoverage PositiveNormalizationSourceInput
  PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecutionEnvelope PositiveNormalizationEnvelopeOrder
  PositiveNormalizationExecution PositiveNormalizationExecutionBounds
  PositiveNormalizationSourceExecution.
Import ListNotations.

Module PositiveNormalizationSourceResourceBounds.
Import NativeProofCodes.NativeProofCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage
  PositiveNormalizationSourceInput.PositiveNormalizationSourceInput
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
  PositiveNormalizationEnvelopeOrder.PositiveNormalizationEnvelopeOrder
  PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationExecutionBounds.PositiveNormalizationExecutionBounds
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution.

Definition source_budget stage depth s :=
  iterate (sub_step (application_envelope stage)) depth s.

Lemma source_budget_inflation stage depth s : s <= source_budget stage depth s.
Proof. apply iterate_inflation, sub_step_inflation. Qed.

Lemma source_budget_mono stage d e s t : d <= e -> s <= t ->
  source_budget stage d s <= source_budget stage e t.
Proof.
  intros HD HS; apply iterate_mono_both; try assumption.
  - apply sub_step_mono, (proj1 (numerical_budgets_monotone stage)).
  - apply sub_step_inflation.
Qed.

Lemma local_linear_bound x : 1 <= x -> 32*x+32 <= primitive_envelope x.
Proof. intro H; unfold primitive_envelope; cbn [Nat.pow]; nia. Qed.

Lemma context_encoding_bound n (G : Ctx nat n) :
  code_size (ContextLookupCodes.ContextLookupCodes.encode_ctx G) <=
  3 * context_weight G + 1.
Proof.
  induction G; cbn [ContextLookupCodes.ContextLookupCodes.encode_ctx
    ContextLookupCodes.ContextLookupCodes.empty_code
    ContextLookupCodes.ContextLookupCodes.extend_code code_size context_weight]; [lia|].
  pose proof (serialized_term_bound _ t); lia.
Qed.

Lemma context_scan_bound n (G : Ctx nat n) :
  context_scan G <= 1 + 2 * context_weight G.
Proof.
  induction G; cbn [context_scan context_weight]; [lia|].
  pose proof (literal_scan_linear t); lia.
Qed.

Lemma formation_charge_bound n (G : Ctx nat n) (P : Term nat n) :
  formation_charge G P <= 3 + 2 * context_weight G + 3 * encodingSize P.
Proof.
  unfold formation_charge; pose proof (context_scan_bound _ G).
  pose proof (literal_scan_linear P); pose proof (nodes_encoding _ P); lia.
Qed.

Lemma source_frame_bound n (G : Ctx nat n) (p : Certificate n)
    out local cs extra s L :
  source_input G p <= s -> s <= L -> 1 <= L ->
  output_size encodeN out <= L -> local <= L ->
  fields_volume extra <= L -> children_resource cs <= 3*L ->
  run_resource encodeN (source_frame G p out local cs extra) <= primitive_envelope L.
Proof.
  intros HI HSL HL HO HC HE HCS; rewrite source_frame_resource.
  pose proof (nat_code_value_bound n).
  pose proof (context_encoding_bound _ G).
  pose proof (source_code_weight _ p).
  pose proof (local_linear_bound L HL).
  unfold source_input in HI; lia.
Qed.

Lemma source_frame_step n (G : Ctx nat n) (p : Certificate n)
    out local cs extra stage s R :
  source_input G p <= s -> 1 <= s -> s <= R ->
  let L := primitive_envelope R + application_envelope stage (primitive_envelope R) in
  output_size encodeN out <= L -> local <= L ->
  fields_volume extra <= L -> children_resource cs <= 3*L ->
  run_resource encodeN (source_frame G p out local cs extra) <=
  sub_step (application_envelope stage) R.
Proof.
  intros HI HS HR L HO HC HE HCS; unfold sub_step.
  apply source_frame_bound with (s:=s); try assumption;
    pose proof (local_inflation R); unfold L in *; lia.
Qed.

Lemma two_children_bound (x y : run NCert) R :
  run_resource encodeN x <= R -> run_resource encodeN y <= R ->
  children_resource [child x;child y] <= 2*R.
Proof.
  intros HX HY; pose proof (child_resource_bound _ encodeN x).
  pose proof (child_resource_bound _ encodeN y).
  cbn [children_resource fold_right]; lia.
Qed.

Lemma product_output_bound (x y : run NCert) R :
  run_resource encodeN x <= R -> run_resource encodeN y <= R ->
  output_size encodeN (pair_out (fun a b=>NAtomic(AProduct a b))
    (outcome x) (outcome y)) <= 2*R+8.
Proof.
  intros HX HY; pose proof (output_resource_bound _ encodeN x).
  pose proof (output_resource_bound _ encodeN y).
  destruct (outcome x); destruct (outcome y);
    cbn [pair_out output_size encodeN encodeA code_size] in *; lia.
Qed.

Lemma lambda_output_bound (x y : run NCert) R :
  run_resource encodeN x <= R -> run_resource encodeN y <= R ->
  output_size encodeN (pair_out NLambda (outcome x) (outcome y)) <= 2*R+8.
Proof.
  intros HX HY; pose proof (output_resource_bound _ encodeN x).
  pose proof (output_resource_bound _ encodeN y).
  destruct (outcome x); destruct (outcome y);
    cbn [pair_out output_size encodeN code_size] in *; lia.
Qed.

Theorem source_resource_bounded n (p : Certificate n) :
  forall G s, source_input G p <= s ->
  run_resource encodeN (produce_run G p) <= source_budget (2*s) (source_depth p) s.
Proof.
  induction p as [k i|k i A|k A B a b p IHp q IHq|
    k A t B r p IHp q IHq|k f u A B p IHp q IHq|
    k t A B r p IHp q IHq e]; intros G s HI.
  - assert (HS:1<=s) by (pose proof(source_input_positive _ G (SortRule i));lia).
    change (run_resource encodeN (source_frame G (SortRule i) (Some(NAtomic ASort)) 0 [] [])
      <=sub_step(application_envelope(2*s))s).
    eapply source_frame_step with(s:=s); try eassumption; try lia;
      pose proof(local_linear_bound s HS); cbn[output_size encodeN encodeA code_size fields_volume children_resource fold_right];lia.
  - assert (HS:1<=s) by (pose proof(source_input_positive _ G (VariableRule i A));lia).
    change (run_resource encodeN (source_frame G (VariableRule i A) (Some(NAtomic AVar)) 0 [] [])
      <=sub_step(application_envelope(2*s))s).
    eapply source_frame_step with(s:=s); try eassumption; try lia;
      pose proof(local_linear_bound s HS); cbn[output_size encodeN encodeA code_size fields_volume children_resource fold_right];lia.
  - assert (HP:source_input G p<=s).
    { unfold source_input in *;cbn[source_weight]in HI;lia. }
    assert (HQ:source_input(G & A)q<=s).
    { pose proof(source_weight_positive _ p); unfold source_input in *;cbn[source_weight context_weight]in *;lia. }
    set(R:=source_budget(2*s)(Nat.max(source_depth p)(source_depth q))s).
    assert(HX:run_resource encodeN(produce_run G p)<=R).
    { eapply Nat.le_trans;[exact(IHp G s HP)|];apply source_budget_mono;lia. }
    assert(HY:run_resource encodeN(produce_run(G & A)q)<=R).
    { eapply Nat.le_trans;[exact(IHq (G & A)s HQ)|];apply source_budget_mono;lia. }
    assert(HS:1<=s)by(pose proof(source_input_positive _ G p);lia).
    assert(HR:s<=R)by apply source_budget_inflation.
    pose proof(local_linear_bound R ltac:(lia))as HL.
    pose proof(product_output_bound _ _ R HX HY)as HO.
    pose proof(two_children_bound _ _ R HX HY)as HC.
    change (run_resource encodeN(source_frame G(ProductRule A B a b p q)
      (pair_out(fun dp dq=>NAtomic(AProduct dp dq))
        (outcome(produce_run G p))(outcome(produce_run(G & A)q)))
      0[child(produce_run G p);child(produce_run(G & A)q)][])
      <=sub_step(application_envelope(2*s))R).
    eapply source_frame_step with(s:=s);try eassumption;
      cbn[fields_volume fold_right];lia.
  - assert (HP:source_input G p<=s).
    { unfold source_input in *;cbn[source_weight]in HI;lia. }
    assert (HQ:source_input(G & A)q<=s).
    { pose proof(source_weight_positive _ p); unfold source_input in *;cbn[source_weight context_weight]in *;lia. }
    set(R:=source_budget(2*s)(Nat.max(source_depth p)(source_depth q))s).
    assert(HX:run_resource encodeN(produce_run G p)<=R).
    { eapply Nat.le_trans;[exact(IHp G s HP)|];apply source_budget_mono;lia. }
    assert(HY:run_resource encodeN(produce_run(G & A)q)<=R).
    { eapply Nat.le_trans;[exact(IHq (G & A)s HQ)|];apply source_budget_mono;lia. }
    assert(HS:1<=s)by(pose proof(source_input_positive _ G p);lia).
    assert(HR:s<=R)by apply source_budget_inflation.
    pose proof(local_linear_bound R ltac:(lia))as HL.
    pose proof(lambda_output_bound _ _ R HX HY)as HO.
    pose proof(two_children_bound _ _ R HX HY)as HC.
    change (run_resource encodeN(source_frame G(AbstractionRule A t B r p q)
      (pair_out NLambda(outcome(produce_run G p))(outcome(produce_run(G & A)q)))
      0[child(produce_run G p);child(produce_run(G & A)q)][])
      <=sub_step(application_envelope(2*s))R).
    eapply source_frame_step with(s:=s);try eassumption;
      cbn[fields_volume fold_right];lia.
  - assert(HP:source_input G p<=s).
    { unfold source_input in *;cbn[source_weight]in HI;lia. }
    assert(HQ:source_input G q<=s).
    { unfold source_input in *;cbn[source_weight]in HI;lia. }
    set(R:=source_budget(2*s)(Nat.max(source_depth p)(source_depth q))s).
    assert(HX:run_resource encodeN(produce_run G p)<=R).
    { eapply Nat.le_trans;[exact(IHp G s HP)|];apply source_budget_mono;lia. }
    assert(HY:run_resource encodeN(produce_run G q)<=R).
    { eapply Nat.le_trans;[exact(IHq G s HQ)|];apply source_budget_mono;lia. }
    assert(HS:1<=s)by(pose proof(source_input_positive _ G p);lia).
    assert(HR:s<=R)by apply source_budget_inflation.
    pose proof(local_linear_bound R ltac:(lia))as HL.
    pose proof(two_children_bound _ _ R HX HY)as HC.
    pose proof(output_resource_bound _ encodeN(produce_run G p))as HOP.
    pose proof(output_resource_bound _ encodeN(produce_run G q))as HOQ.
    cbn[produce_run source_depth].
    change(run_resource encodeN
      (match outcome(produce_run G p),outcome(produce_run G q)with
       |Some df,Some du=>source_frame G(ApplicationRule f u A B p q)
         (outcome(apply_run(formation_budget G(Π A B))k df f u du))
         (formation_charge G(Π A B))
         [child(produce_run G p);child(produce_run G q);
          child(apply_run(formation_budget G(Π A B))k df f u du)]
         [encode_nat(formation_budget G(Π A B))]
       |_,_=>source_frame G(ApplicationRule f u A B p q)None 0
         [child(produce_run G p);child(produce_run G q)][]end)
      <=sub_step(application_envelope(2*s))R).
    destruct(outcome(produce_run G p))as[df|]eqn:EP;
      destruct(outcome(produce_run G q))as[du|]eqn:EQ.
    + assert(HStage:formation_budget G(Π A B)<=2*s).
      { pose proof(formation_budget_weight _ G(Π A B)).
        unfold source_input in HI;cbn[source_weight]in HI;
        cbn[encodingSize]in H;lia. }
      assert(HIn:inputs_bounded(formation_budget G(Π A B))0 k
        (encodingSize f)(code_size(encodeN df))(encodingSize u)(code_size(encodeN du))
        (primitive_envelope R)).
      { unfold inputs_bounded;unfold source_input in HI;cbn[source_weight]in HI;
        cbn[output_size]in HOP,HOQ;repeat split;lia. }
      assert(HW:run_resource encodeN(apply_run(formation_budget G(Π A B))k df f u du)
        <=application_envelope(2*s)(primitive_envelope R)).
      { eapply Nat.le_trans.
        - exact(proj1(workers_resource_bound(formation_budget G(Π A B)))
            k df f u du(primitive_envelope R)HIn).
        - apply application_envelope_domination;try exact HStage;lia. }
      pose proof(output_resource_bound _ encodeN
        (apply_run(formation_budget G(Π A B))k df f u du))as HOW.
      pose proof(child_resource_bound _ encodeN
        (apply_run(formation_budget G(Π A B))k df f u du))as HCW.
      assert(HCharge:formation_charge G(Π A B)<=primitive_envelope R).
      { pose proof(formation_charge_bound _ G(Π A B)).
        unfold source_input in HI;cbn[source_weight]in HI;
        cbn[encodingSize]in H;lia. }
      assert(HExtra:fields_volume[encode_nat(formation_budget G(Π A B))]
        <=primitive_envelope R).
      { pose proof(nat_code_value_bound(formation_budget G(Π A B))).
        cbn[fields_volume fold_right];lia. }
      eapply source_frame_step with(s:=s);try eassumption;try lia.
      cbn[children_resource fold_right]in HC|-*;lia.
    + eapply source_frame_step with(s:=s);try eassumption;
        cbn[output_size fields_volume fold_right];lia.
    + eapply source_frame_step with(s:=s);try eassumption;
        cbn[output_size fields_volume fold_right];lia.
    + eapply source_frame_step with(s:=s);try eassumption;
        cbn[output_size fields_volume fold_right];lia.
  - assert(HP:source_input G p<=s).
    { unfold source_input in *;cbn[source_weight]in HI;lia. }
    set(R:=source_budget(2*s)(source_depth p)s).
    assert(HX:run_resource encodeN(produce_run G p)<=R)by apply IHp,HP.
    assert(HS:1<=s)by(pose proof(source_input_positive _ G p);lia).
    assert(HR:s<=R)by apply source_budget_inflation.
    pose proof(local_linear_bound R ltac:(lia))as HL.
    pose proof(output_resource_bound _ encodeN(produce_run G p))as HO.
    pose proof(child_resource_bound _ encodeN(produce_run G p))as HC.
    change(run_resource encodeN(source_frame G(ConversionRule t A B r p q e)
      (outcome(produce_run G p))0[child(produce_run G p)][])
      <=sub_step(application_envelope(2*s))R).
    eapply source_frame_step with(s:=s);try eassumption;
      cbn[children_resource fields_volume fold_right];lia.
Qed.

Definition source_envelope s := source_budget (2*s) s s.

Corollary source_resource_bound n (G : Ctx nat n) (p : Certificate n) :
  run_resource encodeN (produce_run G p) <= source_envelope (source_input G p).
Proof.
  eapply Nat.le_trans;[exact(source_resource_bounded n p G
    (source_input G p)(Nat.le_refl _))|].
  apply source_budget_mono;[|lia].
  pose proof(source_depth_weight _ p);unfold source_input;lia.
Qed.

Corollary source_history_bound n (G : Ctx nat n) (p : Certificate n) :
  code_size(encode_history(execution(produce_run G p))) <
  6*source_envelope(source_input G p).
Proof.
  pose proof(source_execution_code_bound _ G p).
  pose proof(source_resource_bound _ G p);lia.
Qed.

End PositiveNormalizationSourceResourceBounds.
Print Assumptions PositiveNormalizationSourceResourceBounds.source_resource_bounded.
Print Assumptions PositiveNormalizationSourceResourceBounds.source_resource_bound.
Print Assumptions PositiveNormalizationSourceResourceBounds.source_history_bound.
