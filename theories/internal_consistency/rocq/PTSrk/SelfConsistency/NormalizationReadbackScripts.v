(** Untyped readback scripts for the algebra of normalized types. A script
    need not pass the original strong-normalization checker: discarded fields
    may lack that evidence. These lemmas do not change or imply original
    certificate acceptance. They only analyze the existing readN/readA. *)
From Stdlib Require Import Bool.Bool Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationEvaluation PositiveNormalizationReadback.

Module NormalizationReadbackScripts.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationEvaluation.PositiveNormalizationEvaluation
  PositiveNormalizationReadback.PositiveNormalizationReadback.

Theorem readback_formed :
  (forall d n (t v : Term nat n), readN t d=Some v ->
    normalb v=true /\ checkN v (stripN d)=true /\ nodes v<=code_size (encodeN d)) /\
  (forall a n (t v : Term nat n), readA t a=Some v ->
    normalb v=true /\ isLambda v=false /\ checkA v (stripA a)=true /\
    nodes v<=code_size (encodeA a)) /\ (forall w : WCert, True).
Proof.
  apply certificates_induction.
  - intros a IH n t v E; destruct (IH _ _ _ E) as [HN [HL [HC HM]]].
    repeat split; try assumption; cbn [encodeN code_size]; lia.
  - intros da IHA db IHB n t v E; destruct t; try discriminate; cbn [readN] in E.
    destruct (readN t1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 db) as [B|] eqn:EB; try discriminate; inversion E; subst v.
    destruct (IHA _ _ _ EA) as [NA [CA MA]],(IHB _ _ _ EB) as [NB [CB MB]].
    cbn [normalb stripN checkN nodes encodeN code_size]; rewrite NA,NB,CA,CB.
    repeat split; try reflexivity; lia.
  - intros w _ q IH n t v E; cbn [readN] in E.
    destruct (witness_target t w) as [u|]; try discriminate.
    destruct (IH _ _ _ E) as [HN [HC HM]]; repeat split; try assumption.
    cbn [encodeN code_size]; lia.
  - intros n t v E; destruct t; try discriminate; inversion E; repeat split; reflexivity.
  - intros n t v E; destruct t; try discriminate; inversion E; repeat split; reflexivity.
  - intros da IHA db IHB n t v E; destruct t; try discriminate; cbn [readA] in E.
    destruct (readN t1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 db) as [B|] eqn:EB; try discriminate; inversion E; subst v.
    destruct (IHA _ _ _ EA) as [NA [CA MA]],(IHB _ _ _ EB) as [NB [CB MB]].
    cbn [normalb isLambda stripA checkA nodes encodeA code_size]; rewrite NA,NB,CA,CB.
    repeat split; try reflexivity; lia.
  - intros df IHF du IHU n t v E; destruct t; try discriminate; cbn [readA] in E.
    destruct (readA t1 df) as [F|] eqn:EF; try discriminate.
    destruct (readN t2 du) as [U|] eqn:EU; try discriminate; inversion E; subst v.
    destruct (IHF _ _ _ EF) as [NF [LF [CF MF]]],(IHU _ _ _ EU) as [NU [CU MU]].
    cbn [normalb isLambda stripA checkA nodes encodeA code_size]; rewrite NF,NU,LF,CF,CU.
    repeat split; try reflexivity; lia.
  - intros; exact I.
  - intros; exact I.
Qed.

Lemma atomic_lambda_none a n (A : Term nat n) b : readA (lam A b) a=None.
Proof. destruct a; reflexivity. Qed.

Lemma atomic_head_finished a : forall n (t v : Term nat n),
  readA t a=Some v -> RkEval.head_step t=None.
Proof.
  induction a as [| |da db|df IH du]; intros n t v E; destruct t;
    try discriminate; try reflexivity.
  cbn [readA] in E; destruct (readA t1 df) as [F|] eqn:EF; try discriminate.
  pose proof (IH _ _ _ EF) as HF; destruct t1; try reflexivity.
  - rewrite atomic_lambda_none in EF; discriminate.
  - change (option_map (fun f=>app f t2) (RkEval.head_step (app t1_1 t1_2))=None).
    now rewrite HF.
Qed.

Lemma atomic_witness_none a n (t v : Term nat n) w :
  readA t a=Some v -> witness_target t w=None.
Proof.
  intro E; destruct (witness_target t w) as [u|] eqn:EU; [|reflexivity].
  pose proof (witness_target_head_step _ _ _ _ EU) as H.
  rewrite (atomic_head_finished _ _ _ _ E) in H; discriminate.
Qed.

Theorem script_unique :
  (forall d n (t u v : Term nat n) e,
    readN t d=Some u -> readN t e=Some v -> u=v) /\
  (forall a n (t u v : Term nat n) b,
    readA t a=Some u -> readA t b=Some v -> u=v) /\ (forall w : WCert, True).
Proof.
  apply certificates_induction.
  - intros a IH n t u v e HU HV; destruct e as [b|da db|w q].
    + eapply IH; eauto.
    + destruct t; try discriminate; cbn [readN] in HU; rewrite atomic_lambda_none in HU; discriminate.
    + cbn [readN] in HV; rewrite (atomic_witness_none _ _ _ _ _ HU) in HV; discriminate.
  - intros da IHA db IHB n t u v e HU HV; destruct t; try discriminate.
    cbn [readN] in HU.
    destruct (readN t1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 db) as [B|] eqn:EB; try discriminate; inversion HU; subst u.
    destruct e as [a|da' db'|w q].
    + cbn [readN] in HV; rewrite atomic_lambda_none in HV; discriminate.
    + cbn [readN] in HV.
      destruct (readN t1 da') as [A'|] eqn:EA'; try discriminate.
      destruct (readN t2 db') as [B'|] eqn:EB'; try discriminate; inversion HV; subst v.
      rewrite (IHA _ _ _ _ _ EA EA'),(IHB _ _ _ _ _ EB EB'); reflexivity.
    + cbn [readN] in HV; rewrite lambda_no_witness in HV; discriminate.
  - intros w _ q IH n t u v e HU HV; cbn [readN] in HU.
    destruct (witness_target t w) as [s|] eqn:ES; try discriminate.
    destruct e as [a|da db|w' q'].
    + rewrite (atomic_witness_none _ _ _ _ _ HV) in ES; discriminate.
    + destruct t; try discriminate; rewrite lambda_no_witness in ES; discriminate.
    + cbn [readN] in HV; destruct (witness_target t w') as [s'|] eqn:ES'; try discriminate.
      pose proof (witness_target_head_step _ _ _ _ ES) as HS.
      pose proof (witness_target_head_step _ _ _ _ ES') as HS'.
      assert (s=s') by congruence; subst s'; eapply IH; eauto.
  - intros n t u v b HU HV; destruct t; try discriminate; destruct b; try discriminate; congruence.
  - intros n t u v b HU HV; destruct t; try discriminate; destruct b; try discriminate; congruence.
  - intros da IHA db IHB n t u v b HU HV; destruct t; try discriminate; destruct b; try discriminate.
    cbn [readA] in HU,HV.
    destruct (readN t1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 db) as [B|] eqn:EB; try discriminate; inversion HU; subst u.
    destruct (readN t1 n0) as [A'|] eqn:EA'; try discriminate.
    destruct (readN t2 n1) as [B'|] eqn:EB'; try discriminate; inversion HV; subst v.
    rewrite (IHA _ _ _ _ _ EA EA'),(IHB _ _ _ _ _ EB EB'); reflexivity.
  - intros df IHF du IHU n t u v b HU HV; destruct t; try discriminate; destruct b; try discriminate.
    cbn [readA] in HU,HV.
    destruct (readA t1 df) as [F|] eqn:EF; try discriminate.
    destruct (readN t2 du) as [U|] eqn:EU; try discriminate; inversion HU; subst u.
    destruct (readA t1 b) as [F'|] eqn:EF'; try discriminate.
    destruct (readN t2 n0) as [U'|] eqn:EU'; try discriminate; inversion HV; subst v.
    rewrite (IHF _ _ _ _ _ EF EF'),(IHU _ _ _ _ _ EU EU'); reflexivity.
  - intros; exact I.
  - intros; exact I.
Qed.

Lemma witness_target_replace w : forall n m (sigma : Fin n -> Term nat m) t v,
  witness_target t w=Some v -> witness_target (replace sigma t) w=Some (replace sigma v).
Proof.
  induction w as [da du|w IH]; intros n m sigma t v E; destruct t; try discriminate.
  - destruct t1; try discriminate; inversion E; subst v; cbn [replace witness_target].
    now rewrite replace_subst.
  - cbn [witness_target] in E.
    destruct (witness_target t1 w) as [f'|] eqn:EF; try discriminate; inversion E; subst v.
    cbn [replace witness_target]; rewrite (IH _ _ _ _ _ EF); reflexivity.
Qed.

Definition extract_atomic d := match d with NAtomic a=>a | _=>ASort end.
Fixpoint quote {n} (t : Term nat n) : NCert :=
  match t with
  | 𝓤 _ => NAtomic ASort | var _ => NAtomic AVar
  | Π A B => NAtomic (AProduct (quote A) (quote B))
  | lam A b => NLambda (quote A) (quote b)
  | app f u => NAtomic (AApplication (extract_atomic (quote f)) (quote u))
  end.

Lemma quote_atomic n (t : Term nat n) :
  isLambda t=false -> quote t=NAtomic (extract_atomic (quote t)).
Proof. destruct t; intros H; try reflexivity; discriminate. Qed.

Theorem quote_normal n (t : Term nat n) : normalb t=true ->
  checkN t (quote t)=true /\ readN t (quote t)=Some t.
Proof.
  induction t; intro H; try solve [split; reflexivity].
  - apply andb_true_iff in H as [HA HB].
    destruct (IHt1 HA) as [CA RA],(IHt2 HB) as [CB RB].
    cbn [quote checkN checkA readN readA]; now rewrite CA,CB,RA,RB.
  - apply andb_true_iff in H as [HA HB].
    destruct (IHt1 HA) as [CA RA],(IHt2 HB) as [CB RB].
    cbn [quote checkN readN]; now rewrite CA,CB,RA,RB.
  - apply andb_true_iff in H as [H HN]; apply andb_true_iff in H as [HF HU].
    apply negb_true_iff in HN.
    destruct (IHt1 HF) as [CF RF],(IHt2 HU) as [CU RU].
    pose proof (quote_atomic _ _ HN) as QF.
    rewrite QF in CF,RF; cbn [checkN] in CF; cbn [readN] in RF.
    change (checkA t1 (extract_atomic (quote t1)) && checkN t2 (quote t2)=true /\
      match readA t1 (extract_atomic (quote t1)),readN t2 (quote t2) with
      | Some f,Some u=>Some (app f u) | _,_=>None end=Some (app t1 t2)).
    now rewrite CF,CU,RF,RU.
Qed.

End NormalizationReadbackScripts.
Print Assumptions NormalizationReadbackScripts.readback_formed.
Print Assumptions NormalizationReadbackScripts.script_unique.
Print Assumptions NormalizationReadbackScripts.witness_target_replace.
Print Assumptions NormalizationReadbackScripts.quote_normal.
