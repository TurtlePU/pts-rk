(** Actual admission for the unchanged rank-stratified strong workers and
    every auxiliary typing object. This is not yet all-original-source
    coverage or a bound on auxiliary witness construction. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeViews
  NormalizedHereditarySubstitution NormalizedTypeReduction StrongSubstitutionEnvironment
  NormalizedStrongSubstitution.

Module NormalizedStrongAdmission.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeViews.NormalizedTypeViews
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalizedTypeReduction.NormalizedTypeReduction
  StrongSubstitutionEnvironment.StrongSubstitutionEnvironment
  NormalizedStrongSubstitution.NormalizedStrongSubstitution.

Theorem application_with_correct k sb : SubCorrect k sb -> AppCorrect (S k) (app_worker sb).
Proof.
  intros HSB n G f u A B df du s HS WG PF PU PP HC HU.
  unfold app_worker; revert n G f u A B du s HS WG PF PU PP HC HU.
  induction df as [a|da IHA db IHB|w q IH]; intros n G f u A B du s HS WG PF PU PP HC HU.
  - exists (NAtomic (AApplication a du)); split; [reflexivity|].
    cbn [checkN] in HC.
    change (checkA f a && checkN u du=true); now rewrite HC,HU.
  - destruct f; try discriminate; apply andb_true_iff in HC as [HAnn Hbody].
    destruct (lambda_inputs k n G f1 f2 A B s PF PP HS)
      as [a dAnn PAnn PA Pbody RAnn Ha].
    destruct (proj1 readback_accepted du n u HU) as [U [ER [HUN Hrest]]].
    destruct (readback_preserves _ _ _ _ _ _ PU ER) as [PUN].
    pose proof (single_environment k n G A u U du a PA (type_normal _ _ _ _ PU)
      PU PUN ER Ha) as E.
    destruct (HSB db 0 n f2 (G & A) G B u U du WG E Pbody ER Hbody HU) as [d [ED HD]].
    exists (NExpand (WBeta da du) d); split.
    + cbn [app_with]; now rewrite ED.
    + change (checkN f1 da && checkN u du && checkN (subst f2 u) d=true).
      apply andb_true_iff; split; [apply andb_true_iff; split; assumption|exact HD].
  - cbn [checkN] in HC; destruct (witness_target f w) as [g|] eqn:ET; try discriminate.
    apply andb_true_iff in HC as [HW HQ].
    destruct (witness_preserves _ _ _ _ _ _ PF ET) as [PG].
    destruct (IH n G g u A B du s HS WG PG PU PP HQ HU) as [d [ED HD]].
    exists (NExpand (WFunction w) d); split.
    + cbn [app_with]; now rewrite ET,ED.
    + cbn [checkN witness_target]; rewrite ET; cbn [option_map checkW]; now rewrite HW,HD.
Qed.

Lemma reject_correct : AppCorrect 0 reject_app.
Proof.
  intros n G f u A B df du s HS WG PF PU PP HC HU.
  pose proof (type_normal _ _ _ _ PF) as HN; apply andb_true_iff in HN as [HA HB].
  destruct (product_parts _ _ _ _ _ PP HA) as [a b PA PB ES].
  pose proof (Nat.le_max_l (S a) b); lia.
Qed.

Theorem workers_correct r : AppCorrect r (fst (workers r)) /\ SubCorrect r (snd (workers r)).
Proof.
  induction r as [|r [HA HS]].
  - split; [exact reject_correct|].
    exact (proj1 (substitution_with_correct 0 reject_app reject_correct)).
  - pose proof (application_with_correct _ _ HS) as HC.
    split; [exact HC|exact (proj1 (substitution_with_correct (S r) _ HC))].
Qed.

Corollary apply_at_succeeds r : AppCorrect r (apply_at r).
Proof. exact (proj1 (workers_correct r)). Qed.
Corollary substitute_at_succeeds r : SubCorrect r (substitute_at r).
Proof. exact (proj2 (workers_correct r)). Qed.

Theorem auxiliary_admission : forall n (G : Ctx nat n) t T, typ G t T ->
  exists d,checkN t d=true.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G -> True) /\
    (forall n (G : Ctx nat n) t T,typ G t T -> exists d,checkN t d=true)).
  { apply judgment_induction.
    - exact I.
    - intros; exact I.
    - intros; exists (NAtomic ASort); reflexivity.
    - intros; exists (NAtomic AVar); reflexivity.
    - intros n G Ann B A da a b PAnn [dAnn HAnn] HR PB [dB HB].
      exists (NAtomic (AProduct dAnn dB)); change (checkN Ann dAnn && checkN B dB=true).
      now rewrite HAnn,HB.
    - intros n G Ann t A B da a b PAnn [dAnn HAnn] HR PA IHA PB IHB HNB Pt [dt Ht].
      exists (NLambda dAnn dt); change (checkN Ann dAnn && checkN t dt=true); now rewrite HAnn,Ht.
    - intros n G f u A B C du U a b dc PF [df HF] PU [dU HU] PUN IHUN PA IHA PB IHB PC IHC HNC HR EC.
      pose proof (type_normal _ _ _ _ PU) as HA.
      pose (PP := typ_product G A B A (quote A) a b PA (proj2 (quote_normal _ _ HA)) PB).
      destruct (apply_at_succeeds (Nat.max (S a) b) n G f u A B df dU (Nat.max (S a) b)
        (Nat.le_refl _) (context_of_typ PF) PF PU PP HF HU) as [d [ED HD]].
      exists d; exact HD.
  }
  exact (proj2 H).
Qed.

End NormalizedStrongAdmission.
Print Assumptions NormalizedStrongAdmission.application_with_correct.
Print Assumptions NormalizedStrongAdmission.workers_correct.
Print Assumptions NormalizedStrongAdmission.apply_at_succeeds.
Print Assumptions NormalizedStrongAdmission.substitute_at_succeeds.
Print Assumptions NormalizedStrongAdmission.auxiliary_admission.
