(** Canonical full readback from the existing positive certificates.
    The original Boolean acceptance remains a premise. Agreement on one
    subject uses deterministic head steps, not confluence or type stability. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationEvaluation PositiveNormalizationSerialization.

Module PositiveNormalizationReadback.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationEvaluation.PositiveNormalizationEvaluation
  PositiveNormalizationSerialization.PositiveNormalizationSerialization.

Fixpoint readN {n} (t : Term nat n) (d : NCert) {struct d} : option (Term nat n) :=
  match d with
  | NAtomic a => readA t a
  | NLambda da db =>
      match t with
      | lam A b => match readN A da,readN b db with
          | Some A',Some b' => Some (lam A' b') | _,_ => None end
      | _ => None end
  | NExpand w q => match witness_target t w with
      | Some u => readN u q | None => None end
  end
with readA {n} (t : Term nat n) (a : ACert) {struct a} : option (Term nat n) :=
  match a with
  | ASort => match t with 𝓤 _ => Some t | _ => None end
  | AVar => match t with var _ => Some t | _ => None end
  | AProduct da db =>
      match t with
      | Π A B => match readN A da,readN B db with
          | Some A',Some B' => Some (Π A' B') | _,_ => None end
      | _ => None end
  | AApplication df du =>
      match t with
      | app f u => match readA f df,readN u du with
          | Some f',Some u' => Some (app f' u') | _,_ => None end
      | _ => None end
  end.

Fixpoint stripN d :=
  match d with
  | NAtomic a => NAtomic (stripA a)
  | NLambda a b => NLambda (stripN a) (stripN b)
  | NExpand _ q => stripN q
  end
with stripA a :=
  match a with
  | ASort => ASort | AVar => AVar
  | AProduct a b => AProduct (stripN a) (stripN b)
  | AApplication f u => AApplication (stripA f) (stripN u)
  end.

Theorem readback_accepted :
  (forall d n (t : Term nat n), checkN t d=true -> exists v,
    readN t d=Some v /\ normalb v=true /\ checkN v (stripN d)=true /\
    nodes v <= code_size (encodeN d)) /\
  (forall a n (t : Term nat n), checkA t a=true -> exists v,
    readA t a=Some v /\ normalb v=true /\ isLambda v=false /\
    checkA v (stripA a)=true /\ nodes v <= code_size (encodeA a)) /\
  (forall w : WCert, True).
Proof.
  apply certificates_induction.
  - intros a IH n t H; destruct (IH _ _ H) as [v [E [HN [HL [HC HM]]]]].
    exists v; repeat split; try assumption; cbn [encodeN code_size]; lia.
  - intros da IHA db IHB n t H; destruct t; try discriminate.
    apply andb_true_iff in H as [HA HB].
    destruct (IHA _ _ HA) as [A [EA [NA [CA MA]]]],
      (IHB _ _ HB) as [b [Eb [Nb [Cb Mb]]]].
    exists (lam A b); cbn [readN stripN checkN normalb nodes encodeN code_size].
    rewrite EA,Eb,NA,Nb,CA,Cb; repeat split; try reflexivity; lia.
  - intros w _ q IH n t H; cbn [checkN] in H.
    destruct (witness_target t w) as [u|] eqn:ET; try discriminate.
    apply andb_true_iff in H as [HW HQ].
    destruct (IH _ _ HQ) as [v [E [HN [HC HM]]]].
    exists v; cbn [readN stripN]; rewrite ET; repeat split; try assumption.
    cbn [encodeN code_size]; lia.
  - intros n t H; destruct t; try discriminate.
    eexists; repeat split; reflexivity.
  - intros n t H; destruct t; try discriminate.
    eexists; repeat split; reflexivity.
  - intros da IHA db IHB n t H; destruct t; try discriminate.
    apply andb_true_iff in H as [HA HB].
    destruct (IHA _ _ HA) as [A [EA [NA [CA MA]]]],
      (IHB _ _ HB) as [B [EB [NB [CB MB]]]].
    exists (Π A B); cbn [readA stripA checkA normalb isLambda nodes encodeA code_size].
    rewrite EA,EB,NA,NB,CA,CB; repeat split; try reflexivity; lia.
  - intros df IHF du IHU n t H; destruct t; try discriminate.
    apply andb_true_iff in H as [HF HU].
    destruct (IHF _ _ HF) as [f [EF [NF [LF [CF MF]]]]],
      (IHU _ _ HU) as [u [EU [NU [CU MU]]]].
    exists (app f u); cbn [readA stripA checkA normalb isLambda nodes encodeA code_size].
    rewrite EF,EU,NF,NU,LF,CF,CU; repeat split; try reflexivity; lia.
  - intros; exact I.
  - intros; exact I.
Qed.

Lemma lambda_no_witness n (A : Term nat n) b w : witness_target (lam A b) w=None.
Proof. destruct w; reflexivity. Qed.

Lemma atomic_no_witness a n (t : Term nat n) w :
  checkA t a=true -> witness_target t w=None.
Proof.
  intro H; destruct (witness_target t w) as [u|] eqn:E; [|reflexivity].
  pose proof (witness_target_head_step _ _ _ _ E) as HS.
  rewrite (atomic_head_finished _ _ _ H) in HS; discriminate.
Qed.

Theorem readback_unique :
  (forall d n (t : Term nat n) e, checkN t d=true -> checkN t e=true -> readN t d=readN t e) /\
  (forall a n (t : Term nat n) b, checkA t a=true -> checkA t b=true -> readA t a=readA t b) /\
  (forall w : WCert, True).
Proof.
  apply certificates_induction.
  - intros a IH n t e HA HE; cbn [checkN] in HA; destruct e as [b|da db|w q].
    + apply IH; assumption.
    + destruct t; try discriminate; rewrite atomic_not_lambda in HA; discriminate.
    + cbn [checkN] in HE; rewrite (atomic_no_witness _ _ _ _ HA) in HE; discriminate.
  - intros da IHA db IHB n t e H HE; destruct t; try discriminate.
    apply andb_true_iff in H as [HA HB].
    destruct e as [a|da' db'|w q].
    + cbn [checkN] in HE; rewrite atomic_not_lambda in HE; discriminate.
    + apply andb_true_iff in HE as [HA' HB']; cbn [readN].
      rewrite (IHA _ _ _ HA HA'),(IHB _ _ _ HB HB'); reflexivity.
    + cbn [checkN] in HE; rewrite lambda_no_witness in HE; discriminate.
  - intros w _ q IH n t e H HE; cbn [checkN] in H.
    destruct (witness_target t w) as [u|] eqn:ET; try discriminate.
    apply andb_true_iff in H as [HW HQ].
    destruct e as [a|da db|w' q'].
    + rewrite (atomic_no_witness _ _ _ _ HE) in ET; discriminate.
    + destruct t; try discriminate; rewrite lambda_no_witness in ET; discriminate.
    + cbn [checkN] in HE; destruct (witness_target t w') as [v|] eqn:EV; try discriminate.
      apply andb_true_iff in HE as [HW' HQ'].
      pose proof (witness_target_head_step _ _ _ _ ET) as HT.
      pose proof (witness_target_head_step _ _ _ _ EV) as HT'.
      assert (u=v) by congruence; subst v.
      cbn [readN]; rewrite ET,EV; apply IH; assumption.
  - intros n t b H HB; destruct t; try discriminate; destruct b; try discriminate; reflexivity.
  - intros n t b H HB; destruct t; try discriminate; destruct b; try discriminate; reflexivity.
  - intros da IHA db IHB n t b H HE; destruct t; try discriminate; destruct b; try discriminate.
    apply andb_true_iff in H as [HA HB]; apply andb_true_iff in HE as [HA' HB'].
    cbn [readA]; rewrite (IHA _ _ _ HA HA'),(IHB _ _ _ HB HB'); reflexivity.
  - intros df IHF du IHU n t b H HE; destruct t; try discriminate; destruct b; try discriminate.
    apply andb_true_iff in H as [HF HU]; apply andb_true_iff in HE as [HF' HU'].
    cbn [readA]; rewrite (IHF _ _ _ HF HF'),(IHU _ _ _ HU HU'); reflexivity.
  - intros; exact I.
  - intros; exact I.
Qed.

Corollary accepted_readbacks_equal n (t u v : Term nat n) d e :
  checkN t d=true -> checkN t e=true -> readN t d=Some u -> readN t e=Some v -> u=v.
Proof.
  intros HD HE HU HV; pose proof (proj1 readback_unique d n t e HD HE) as E; congruence.
Qed.

Theorem stripped_readback :
  (forall d n (t : Term nat n), checkN t (stripN d)=true -> readN t (stripN d)=Some t) /\
  (forall a n (t : Term nat n), checkA t (stripA a)=true -> readA t (stripA a)=Some t) /\
  (forall w : WCert, True).
Proof.
  apply certificates_induction.
  - intros; apply H; assumption.
  - intros da IHA db IHB n t H; destruct t; try discriminate.
    apply andb_true_iff in H as [HA HB].
    cbn [stripN readN]; rewrite (IHA _ _ HA),(IHB _ _ HB); reflexivity.
  - intros w _ q IH; exact IH.
  - intros n t H; destruct t; try discriminate; reflexivity.
  - intros n t H; destruct t; try discriminate; reflexivity.
  - intros da IHA db IHB n t H; destruct t; try discriminate.
    apply andb_true_iff in H as [HA HB].
    cbn [stripA readA]; rewrite (IHA _ _ HA),(IHB _ _ HB); reflexivity.
  - intros df IHF du IHU n t H; destruct t; try discriminate.
    apply andb_true_iff in H as [HF HU].
    cbn [stripA readA]; rewrite (IHF _ _ HF),(IHU _ _ HU); reflexivity.
  - intros; exact I.
  - intros; exact I.
Qed.

Theorem readback_rename :
  (forall d n m (rho : Fin n -> Fin m) (t : Term nat n),
    readN (rename rho t) d = option_map (rename rho) (readN t d)) /\
  (forall a n m (rho : Fin n -> Fin m) (t : Term nat n),
    readA (rename rho t) a = option_map (rename rho) (readA t a)) /\
  (forall w : WCert, True).
Proof.
  apply certificates_induction.
  - intros a IH; exact IH.
  - intros da IHA db IHB n m rho t; destruct t; try reflexivity.
    cbn [readN rename]; rewrite IHA,IHB.
    destruct (readN t1 da),(readN t2 db); reflexivity.
  - intros w _ q IH n m rho t; cbn [readN]; rewrite witness_target_rename.
    destruct (witness_target t w); cbn [option_map]; [apply IH|reflexivity].
  - intros n m rho t; destruct t; reflexivity.
  - intros n m rho t; destruct t; reflexivity.
  - intros da IHA db IHB n m rho t; destruct t; try reflexivity.
    cbn [readA rename]; rewrite IHA,IHB.
    destruct (readN t1 da),(readN t2 db); reflexivity.
  - intros df IHF du IHU n m rho t; destruct t; try reflexivity.
    cbn [readA rename]; rewrite IHF,IHU.
    destruct (readA t1 df),(readN t2 du); reflexivity.
  - intros; exact I.
  - intros; exact I.
Qed.

End PositiveNormalizationReadback.
Print Assumptions PositiveNormalizationReadback.readback_accepted.
Print Assumptions PositiveNormalizationReadback.readback_unique.
Print Assumptions PositiveNormalizationReadback.accepted_readbacks_equal.
Print Assumptions PositiveNormalizationReadback.stripped_readback.
Print Assumptions PositiveNormalizationReadback.readback_rename.
