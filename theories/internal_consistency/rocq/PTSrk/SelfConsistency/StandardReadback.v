(** Exact step-count correspondence with the existing weak readback scripts.
    Discarded-field checks remain mandatory for original strong acceptance. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization PositiveNormalizationEvaluation
  PositiveNormalizationReadback NormalizationReadbackScripts
  StandardReduction StandardReductionNormal StandardReductionForward.

Module StandardReadback.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationEvaluation.PositiveNormalizationEvaluation
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  StandardReduction.StandardReduction StandardReductionNormal.StandardReductionNormal
  StandardReductionForward.StandardReductionForward.

Fixpoint expansions d : nat :=
  match d with NAtomic a=>atomic_expansions a | NLambda a b=>expansions a+expansions b
  | NExpand _ q=>S (expansions q) end
with atomic_expansions a : nat :=
  match a with ASort | AVar=>0 | AProduct a b=>expansions a+expansions b
  | AApplication f u=>atomic_expansions f+expansions u end.

Theorem expansions_size :
  (forall d, expansions d<=code_size (encodeN d)) /\
  (forall a, atomic_expansions a<=code_size (encodeA a)) /\ (forall w : WCert, True).
Proof.
  apply certificates_induction; intros; cbn [expansions atomic_expansions encodeN encodeA code_size]; lia.
Qed.

Theorem readback_standard :
  (forall d n (t u : Term nat n), readN t d=Some u -> exists p : Std t u, count p=expansions d) /\
  (forall a n (t u : Term nat n), readA t a=Some u -> exists p : Std t u, count p=atomic_expansions a) /\
  (forall w : WCert, True).
Proof.
  apply certificates_induction.
  - intros a IH n t u E; apply IH,E.
  - intros da IHA db IHB n t u E; destruct t; try discriminate; cbn [readN] in E.
    destruct (readN t1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 db) as [b|] eqn:Eb; try discriminate; inversion E; subst u.
    destruct (IHA _ _ _ EA) as [pa CA],(IHB _ _ _ Eb) as [pb CB].
    exists (std_lam _ _ _ _ _ (head_refl _) pa pb); cbn [count head_count expansions]; now rewrite CA,CB.
  - intros w _ q IH n t u E; cbn [readN] in E.
    destruct (witness_target t w) as [v|] eqn:EV; try discriminate.
    destruct (IH _ _ _ E) as [p CP].
    exists (prepend (head_cons _ _ _ (witness_target_head_step _ _ _ _ EV) (head_refl _)) p).
    rewrite prepend_count; cbn [head_count expansions]; lia.
  - intros n t u E; destruct t; try discriminate; inversion E; subst u.
    exists (identity (𝓤 n0)); reflexivity.
  - intros n t u E; destruct t; try discriminate; inversion E; subst u.
    exists (identity (var f)); reflexivity.
  - intros da IHA db IHB n t u E; destruct t; try discriminate; cbn [readA] in E.
    destruct (readN t1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 db) as [B|] eqn:EB; try discriminate; inversion E; subst u.
    destruct (IHA _ _ _ EA) as [pa CA],(IHB _ _ _ EB) as [pb CB].
    exists (std_pi _ _ _ _ _ (head_refl _) pa pb); cbn [count head_count atomic_expansions]; now rewrite CA,CB.
  - intros df IHF du IHU n t u E; destruct t; try discriminate; cbn [readA] in E.
    destruct (readA t1 df) as [F|] eqn:EF; try discriminate.
    destruct (readN t2 du) as [U|] eqn:EU; try discriminate; inversion E; subst u.
    destruct (IHF _ _ _ EF) as [pf CF],(IHU _ _ _ EU) as [pu CU].
    exists (std_app _ _ _ _ _ (head_refl _) pf pu); cbn [count head_count atomic_expansions]; now rewrite CF,CU.
  - intros; exact I.
  - intros; exact I.
Qed.

Lemma head_witness n (t u : Term nat n) : RkEval.head_step t=Some u ->
  exists w, witness_target t w=Some u.
Proof.
  revert u; induction t; intros u E; try discriminate.
  destruct t1; try discriminate.
  - inversion E; exists (WBeta (NAtomic ASort) (NAtomic ASort)); reflexivity.
  - change (option_map (fun f=>app f t2) (RkEval.head_step (app t1_1 t1_2))=Some u) in E.
    destruct (RkEval.head_step (app t1_1 t1_2)) as [f|] eqn:EF; try discriminate.
    inversion E; subst u; destruct (IHt1 _ eq_refl) as [w EW].
    exists (WFunction w).
    change (match witness_target (app t1_1 t1_2) w with
      | Some g=>Some (app g t2) | None=>None end=Some (app f t2)).
    now rewrite EW.
Qed.

Lemma prepend_readback n t u (h : @Head n t u) normal d : readN u d=Some normal ->
  exists e, readN t e=Some normal /\ expansions e=head_count h+expansions d.
Proof.
  induction h; intro E.
  - exists d; split; [exact E | reflexivity].
  - destruct (IHh E) as [q [EQ CQ]],(head_witness _ _ _ e) as [w EW].
    exists (NExpand w q); split.
    + cbn [readN]; now rewrite EW.
    + cbn [expansions head_count]; lia.
Qed.

Fixpoint neutral_application d du : NCert :=
  match d with
  | NAtomic a=>NAtomic (AApplication a du)
  | NLambda _ _=>NAtomic ASort
  | NExpand w q=>NExpand (WFunction w) (neutral_application q du)
  end.

Lemma neutral_application_reads d : forall n (f F u U : Term nat n) du,
  readN f d=Some F -> isLambda F=false -> readN u du=Some U ->
  readN (app f u) (neutral_application d du)=Some (app F U) /\
  expansions (neutral_application d du)=expansions d+expansions du.
Proof.
  induction d as [a|da IHA db IHB|w q IH]; intros n f F u U du EF LF EU.
  - cbn [readN] in EF; cbn [neutral_application readN readA expansions atomic_expansions].
    rewrite EF,EU; split; reflexivity.
  - destruct f; try discriminate; cbn [readN] in EF.
    destruct (readN f1 da); try discriminate; destruct (readN f2 db); try discriminate.
    inversion EF; subst F; discriminate.
  - cbn [readN] in EF; destruct (witness_target f w) as [g|] eqn:EG; try discriminate.
    destruct (IH _ _ _ _ _ _ EF LF EU) as [ER CR].
    split; [cbn [neutral_application readN witness_target]; now rewrite EG | cbn [neutral_application expansions]; lia].
Qed.

Theorem standard_readback n t u (p : @Std n t u) : normalb u=true ->
  exists d, readN t d=Some u /\ expansions d=count p.
Proof.
  induction p as [n t i h|n t i h|n t A B C D h pa IHA pb IHB|
    n t A b C d h pa IHA pb IHB|n t f u g v h pf IHF pu IHU]; intro HN.
  - destruct (prepend_readback _ _ _ h _ (NAtomic ASort) eq_refl) as [d [ED CD]].
    exists d; split; [exact ED | cbn [expansions atomic_expansions count] in *; lia].
  - destruct (prepend_readback _ _ _ h _ (NAtomic AVar) eq_refl) as [d [ED CD]].
    exists d; split; [exact ED | cbn [expansions atomic_expansions count] in *; lia].
  - apply andb_true_iff in HN as [HC HD].
    destruct (IHA HC) as [da [EA CA]],(IHB HD) as [db [EB CB]].
    assert (ER : readN (Π A B) (NAtomic (AProduct da db))=Some (Π C D)) by (cbn [readN readA]; now rewrite EA,EB).
    destruct (prepend_readback _ _ _ h _ _ ER) as [e [EE CE]].
    exists e; split; [exact EE | cbn [expansions atomic_expansions count] in *; lia].
  - apply andb_true_iff in HN as [HC HD].
    destruct (IHA HC) as [da [EA CA]],(IHB HD) as [db [EB CB]].
    assert (ER : readN (lam A b) (NLambda da db)=Some (lam C d)) by (cbn [readN]; now rewrite EA,EB).
    destruct (prepend_readback _ _ _ h _ _ ER) as [e [EE CE]].
    exists e; split; [exact EE | cbn [expansions count] in *; lia].
  - apply andb_true_iff in HN as [HN HL]; apply andb_true_iff in HN as [HG HV].
    apply negb_true_iff in HL.
    destruct (IHF HG) as [df [EF CF]],(IHU HV) as [du [EU CU]].
    destruct (neutral_application_reads _ _ _ _ _ _ _ EF HL EU) as [ER CR].
    destruct (prepend_readback _ _ _ h _ _ ER) as [e [EE CE]].
    exists e; split; [exact EE | cbn [count]; lia].
Qed.

Corollary readback_reduction_fuel n t normal d u : readN t d=Some normal ->
  reduces_to nat n t u -> RkEval.normalize (expansions d) u=RkEval.Finished normal.
Proof.
  intros E HR; destruct (proj1 readback_standard _ _ _ _ E) as [p CP].
  apply (reduction_preserves_fuel _ _ _ p _ _).
  - exact (proj1 (proj1 readback_formed _ _ _ _ E)).
  - lia.
  - exact HR.
Qed.

End StandardReadback.
Print Assumptions StandardReadback.readback_standard.
Print Assumptions StandardReadback.standard_readback.
Print Assumptions StandardReadback.readback_reduction_fuel.
