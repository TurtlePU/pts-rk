(** Actual positive-certificate production from the ORIGINAL six-rule finite
    certificates. Application computes a conservative formation-rank budget
    from its literal product and current context; no formation proof is
    extracted from Prop into the program. Conversion retains the subject's
    generated certificate without normalizing arbitrary equality detours.

    Accepted source certificates in well-formed contexts produce accepted
    positive normalization certificates. This is external all-source coverage
    for this finite checker, not yet a native PTS producer, a resource bound,
    or the exact interpreted internal consistency sentence. *)
From Stdlib Require Import Bool.Bool PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Rank Bounds SortBounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  PositiveNormalizationCertificates PositiveNormalizationStratified.

Module PositiveNormalizationSourceCoverage.
Import NativeProofCodes.NativeProofCodes.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Fixpoint context_literal {n} (G : Ctx nat n) : nat :=
  match G with
  | ε => 0
  | D & A => Nat.max (context_literal D) (RankEstimate.maxRankLiteral A)
  end.

Lemma context_literal_bound n (G : Ctx nat n) d :
  context_literal G <= d -> ContextLiterals G d.
Proof.
  induction G; cbn [context_literal ContextLiterals]; intros H; auto.
  split; [apply IHG |]; lia.
Qed.

Definition formation_budget {n} (G : Ctx nat n) (P : Term nat n) : nat :=
  Nat.max (context_literal G) (RankEstimate.maxRankLiteral P) + nodes P.

Theorem formation_budget_sound n (G : Ctx nat n) P r :
  wf G -> G ⊢ P ⇐ 𝓤 r -> r <= formation_budget G P.
Proof.
  intros HG HP. unfold formation_budget.
  eapply typed_sort_rank_bound; eauto.
  - apply context_literal_bound, Nat.le_max_l.
  - apply Nat.le_max_r.
Qed.

Lemma application_budget n (G : Ctx nat n) f A B :
  wf G -> G ⊢ f ⇐ Π A B ->
  exists r, r <= formation_budget G (Π A B) /\ G ⊢ Π A B ⇐ 𝓤 r.
Proof.
  intros HG HF. destruct (type_is_correct _ _ HF HG) as [r HR].
  exists r; split; [eapply formation_budget_sound; eauto | exact HR].
Qed.

Fixpoint produce {n} (G : Ctx nat n) (p : Certificate n) {struct p} : option NCert :=
  match p in Certificate k return Ctx nat k -> option NCert with
  | SortRule _ => fun _ => Some (NAtomic ASort)
  | VariableRule _ _ => fun _ => Some (NAtomic AVar)
  | ProductRule A B a b p q => fun G =>
      match produce G p, produce (G & A) q with
      | Some dp, Some dq => Some (NAtomic (AProduct dp dq))
      | _, _ => None
      end
  | AbstractionRule A t B r p q => fun G =>
      match produce G p, produce (G & A) q with
      | Some dp, Some dq => Some (NLambda dp dq)
      | _, _ => None
      end
  | @ApplicationRule k f u A B p q => fun G =>
      match produce G p, produce G q with
      | Some df, Some du =>
          PositiveNormalizationStratified.PositiveNormalizationStratified.apply_at
            (formation_budget G (Π A B)) k df f u du
      | _, _ => None
      end
  | ConversionRule t A B r p q e => fun G => produce G p
  end G.

Theorem produce_succeeds n (p : Certificate n) :
  forall G, wf G -> check G p = true ->
  exists d, produce G p = Some d /\ checkN (subject p) d = true.
Proof.
  induction p as [k i | k i A | k A B a b p IHp q IHq |
    k A t B r p IHp q IHq | k f u A B p IHp q IHq |
    k t A B r p IHp q IHq e]; intros G HG HC; cbn [check] in HC.
  - exists (NAtomic ASort). split; reflexivity.
  - exists (NAtomic AVar). split; reflexivity.
  - repeat rewrite andb_true_iff in HC.
    destruct HC as [[[HP HQ] EP] EQ].
    apply matchesb_correct in EP as [ESP ETP], EQ as [ESQ ETQ].
    assert (HA : G ⊢ A ⇐ 𝓤 a).
    { rewrite <- ESP, <- ETP. now apply certificate_sound. }
    destruct (IHp G HG HP) as [dp [EDP HCP]].
    destruct (IHq (G & A) (@wf_cons nat RankSorts _ G A a HG HA) HQ)
      as [dq [EDQ HCQ]].
    exists (NAtomic (AProduct dp dq)). split.
    + cbn [produce]. now rewrite EDP, EDQ.
    + cbn [subject checkN checkA]. rewrite <- ESP, <- ESQ.
      now rewrite HCP, HCQ.
  - repeat rewrite andb_true_iff in HC.
    destruct HC as [[[HP HQ] EP] EQ].
    apply matchesb_correct in EP as [ESP ETP], EQ as [ESQ ETQ].
    assert (HA : G ⊢ A ⇐ 𝓤 r).
    { rewrite <- ESP, <- ETP. now apply certificate_sound. }
    destruct (IHp G HG HP) as [dp [EDP HCP]].
    destruct (IHq (G & A) (@wf_cons nat RankSorts _ G A r HG HA) HQ)
      as [dq [EDQ HCQ]].
    exists (NLambda dp dq). split.
    + cbn [produce]. now rewrite EDP, EDQ.
    + cbn [subject checkN]. rewrite <- ESP, <- ESQ.
      now rewrite HCP, HCQ.
  - repeat rewrite andb_true_iff in HC.
    destruct HC as [[[HP HQ] EP] EQ].
    apply matchesb_correct in EP as [ESP ETP], EQ as [ESQ ETQ].
    assert (HF : G ⊢ f ⇐ Π A B).
    { rewrite <- ESP, <- ETP. now apply certificate_sound. }
    assert (HU : G ⊢ u ⇐ A).
    { rewrite <- ESQ, <- ETQ. now apply certificate_sound. }
    destruct (IHp G HG HP) as [df [EDF HCF]].
    destruct (IHq G HG HQ) as [du [EDU HCU]].
    rewrite ESP in HCF. rewrite ESQ in HCU.
    destruct (application_budget _ G f A B HG HF) as [r [HR HProd]].
    destruct (PositiveNormalizationStratified.PositiveNormalizationStratified.apply_at_succeeds
      (formation_budget G (Π A B)) k G f u A B df du r
      HR HG HF HU HProd HCF HCU) as [d [ED HCD]].
    exists d. split.
    + cbn [produce]. now rewrite EDF, EDU.
    + exact HCD.
  - repeat rewrite andb_true_iff in HC.
    destruct HC as [[[[[[HP HQ] EP] EQ] HE] ES] ET].
    apply matchesb_correct in EP as [ESP ETP].
    destruct (IHp G HG HP) as [d [ED HCD]].
    exists d. split; [exact ED |].
    cbn [subject]. now rewrite <- ESP.
Qed.

Corollary closed_source_succeeds (p : Certificate 0) :
  check ε p = true ->
  exists d, produce ε p = Some d /\ checkN (subject p) d = true.
Proof. apply produce_succeeds. constructor. Qed.

End PositiveNormalizationSourceCoverage.
Print Assumptions PositiveNormalizationSourceCoverage.formation_budget_sound.
Print Assumptions PositiveNormalizationSourceCoverage.produce_succeeds.
Print Assumptions PositiveNormalizationSourceCoverage.closed_source_succeeds.
