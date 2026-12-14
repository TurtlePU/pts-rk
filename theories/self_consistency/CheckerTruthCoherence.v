(** Recover the literal checker-table acceptance from an arbitrary represented
    positive Horn proof, with independent finite generation.  The finite
    interpretation and the checker table use different dispatches, so their
    agreement is proved by cases at rank TWO, before consuming a rank-three
    Horn proof.  Neither rejection nor Bottom emptiness is used here. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting Congruence DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural DirectREval.
From PTSrk.Combinatory Require Import ChurchFinite FiniteGeneratedCodes
  FiniteModelRealization IndexedHornEncoding IndexedHornSoundness FiniteTypeDispatch.
From PTSrk.SelfConsistency Require Import CheckerHornGraph FiniteCheckerInterpretation
  CheckerHornGeneration CheckerNegativeBridge FiniteRawDecoding.

Module CheckerTruthCoherence.
Import CommonCodes DirectRKernel.Core Structural.
Module B := CheckerNegativeBridge.CheckerNegativeBridge.
Module N := CheckerHornGeneration.CheckerHornGeneration.
Module J := FiniteCheckerInterpretation.FiniteCheckerInterpretation.
Module C := CheckerHornGraph.CheckerHornGraph.
Module F := FiniteGeneratedCodes.FiniteGeneratedCodes.
Module M := FiniteModelRealization.FiniteModelRealization.
Module I := IndexedHornEncoding.IndexedHornEncoding.
Module S := IndexedHornSoundness.IndexedHornSoundness.
Module CF := ChurchFinite.ChurchFinite.
Module D := FiniteTypeDispatch.FiniteTypeDispatch.
Module R := FiniteRawDecoding.FiniteRawDecoding.
Local Notation Typed := (@typ nat RankSorts _).

Definition observed {n} b bottom (q : Term nat n) :=
  app (J.truth_predicate b) (app (B.true_map b bottom) q).
Definition transfer {n} b bottom (q : Term nat n) :=
  Arrow (observed b bottom q) (B.accepted b bottom q).
Definition motive {n} b bottom : Term nat n :=
  lam (N.source_type b) (transfer b bottom (var fzero)).
Definition branch {n} b bottom i : Term nat n :=
  lam (M.truth_type (N.answer b bottom i)) (var fzero).

Lemma observed_replace b bottom m n (sigma : Fin m -> Term nat n) q :
  replace sigma (observed b bottom q) = observed b bottom (replace sigma q).
Proof. unfold observed; cbn [replace]; now rewrite J.truth_predicate_replace,B.true_map_replace. Qed.
Lemma transfer_replace b bottom m n (sigma : Fin m -> Term nat n) q :
  replace sigma (transfer b bottom q) = transfer b bottom (replace sigma q).
Proof. unfold transfer; now rewrite replace_arrow,observed_replace,B.accepted_replace. Qed.
Lemma motive_replace b bottom m n (sigma : Fin m -> Term nat n) :
  replace sigma (@motive m b bottom) = @motive n b bottom.
Proof. unfold motive,N.source_type; cbn [replace]; now rewrite I.code_type_replace,transfer_replace. Qed.
Theorem observed_sorted {n} (G : Ctx nat n) b bottom q :
  Typed G q (N.source_type b) -> Typed G (observed b bottom q) (𝓤 1).
Proof. intro H; apply S.truth_query_sorted,B.true_map_application,H. Qed.
Theorem accepted_sorted {n} (G : Ctx nat n) b bottom q :
  Typed G q (N.source_type b) -> Typed G (B.accepted b bottom q) (𝓤 1).
Proof. intro H; apply B.holds_sorted,B.table_application,H. Qed.
Theorem transfer_sorted {n} (G : Ctx nat n) b bottom q :
  Typed G q (N.source_type b) -> Typed G (transfer b bottom q) (𝓤 2).
Proof. intro H; apply (B.arrow_formation G _ _ 1 1); [apply observed_sorted|apply accepted_sorted]; exact H. Qed.
Theorem motive_typed {n} (G : Ctx nat n) b bottom :
  Typed G (motive b bottom) (F.predicate_type (N.count b) 2).
Proof.
  unfold motive,F.predicate_type,D.table_type; eapply typ_λ; [apply N.source_type_sorted|].
  apply transfer_sorted; unfold N.source_type.
  rewrite <- (@I.code_type_rename (N.count b) n (S n) fsucc).
  change (Typed (G & N.source_type b) (var fzero) ((G & N.source_type b) !! fzero)); constructor.
Qed.
Theorem motive_beta {n} b bottom (q : Term nat n) :
  reduces_to nat n (app (motive b bottom) q) (transfer b bottom q).
Proof. unfold motive; eapply rtc_step; [apply step_beta|].
  unfold subst; rewrite transfer_replace; reflexivity. Qed.
Theorem true_root_supported b bottom i : List.In (B.true_root b bottom i) (J.support b).
Proof. destruct bottom; [apply J.bottom_supported|apply J.raw_supported]; apply N.source_member. Qed.
Theorem root_truth b bottom i : J.truth b (J.index b (B.true_root b bottom i)) = N.answer b bottom i.
Proof.
  rewrite J.truth_roundtrip by apply true_root_supported.
  destruct bottom; cbn [B.true_root C.truth N.answer];
    destruct (CertificateSerialization.raw_bottom_check (N.source b i)),
      (CertificateSerialization.raw_check (N.source b i)); reflexivity.
Qed.
Theorem observed_beta {n} b bottom i : reduces_to nat n
  (observed b bottom (CF.selector 0 (N.count b) i)) (M.truth_type (N.answer b bottom i)).
Proof.
  unfold observed; eapply rtc_trans; [apply (@app_cong_r nat (reduces_to nat) _),B.true_map_beta|].
  rewrite <- root_truth; apply S.truth_selector_beta.
Qed.
Lemma holds_boolean {n} a : B.holds (@B.FC.boolean n 0 a) =ᵝ M.truth_type a.
Proof. destruct a; apply (RkEval.convert_equal_sound 64); vm_compute; reflexivity. Qed.
Theorem accepted_canonical {n} b bottom i :
  B.accepted b bottom (CF.selector 0 (N.count b) i) =ᵝ @M.truth_type n (N.answer b bottom i).
Proof. transitivity (@B.holds n (B.FC.boolean 0 (N.answer b bottom i)));
  [apply B.holds_equiv,D.reduction_equiv,B.table_beta|apply holds_boolean]. Qed.
Theorem branch_typed {n} (G : Ctx nat n) b bottom i :
  Typed G (branch b bottom i) (app (motive b bottom) (CF.selector 0 (N.count b) i)).
Proof.
  eapply typ_conv with (T:=Arrow (M.truth_type (N.answer b bottom i)) (M.truth_type (N.answer b bottom i))).
  - unfold branch; eapply typ_λ; [apply M.truth_type_sorted|].
    change (Typed (G & M.truth_type (N.answer b bottom i)) (var fzero)
      ((G & M.truth_type (N.answer b bottom i)) !! fzero)); constructor.
  - eapply F.predicate_application; [apply motive_typed|apply CF.selector_typed].
  - transitivity (@transfer n b bottom (CF.selector 0 (N.count b) i)).
    + unfold transfer,Arrow; apply beta_pi.
      * symmetry; apply D.reduction_equiv,observed_beta.
      * unfold shift; apply rename_equiv; symmetry; apply accepted_canonical.
    + symmetry; apply D.reduction_equiv,motive_beta.
Qed.

Definition coherence {n} b bottom : Term nat n :=
  F.uniform_eliminator (N.count b) 2 (motive b bottom) (branch b bottom).
Definition coherence_type {n} b bottom : Term nat n :=
  F.uniform_type (N.count b) 2 (motive b bottom).
Theorem coherence_typed {n} (G : Ctx nat n) b bottom :
  Typed G (coherence b bottom) (coherence_type b bottom).
Proof. apply F.uniform_eliminator_typed; [apply motive_typed|apply branch_typed]. Qed.
Theorem coherence_type_sorted {n} (G : Ctx nat n) b bottom :
  Typed G (coherence_type b bottom) (𝓤 4).
Proof. rewrite <- (proj2 (proj2 (proj2 (F.low_ranks (N.count b))))).
  apply F.uniform_type_sorted,motive_typed. Qed.
Theorem arbitrary_truth_acceptance {n} (G : Ctx nat n) b bottom q e v :
  Typed G q (N.source_type b) -> Typed G e (B.generated b q) ->
  Typed G v (observed b bottom q) ->
  Typed G (app (app (app (coherence b bottom) q) e) v) (B.accepted b bottom q).
Proof.
  intros HQ HE HV; apply arrow_application with (A:=observed b bottom q); [|exact HV].
  eapply typ_conv.
  - apply F.arbitrary_generated_sound; [apply motive_typed|apply branch_typed|exact HQ|exact HE].
  - apply transfer_sorted,HQ.
  - apply D.reduction_equiv,motive_beta.
Qed.
Definition recover_body {n} b bottom (q e h : Term nat n) :=
  app (app (app (coherence b bottom) q) e)
    (app (app (J.reflect b) (app (B.true_map b bottom) q)) h).
Theorem arbitrary_horn_acceptance {n} (G : Ctx nat n) b bottom q e h :
  Typed G q (N.source_type b) -> Typed G e (B.generated b q) ->
  Typed G h (B.horn b bottom q) ->
  Typed G (recover_body b bottom q e h) (B.accepted b bottom q).
Proof.
  intros HQ HE HH; apply arbitrary_truth_acceptance; [exact HQ|exact HE|].
  apply J.arbitrary_query_sound; [apply B.true_map_application,HQ|exact HH].
Qed.
Theorem canonical_coherence_beta {n} b bottom i : reduces_to nat n
  (F.eliminate (N.count b) 2 (motive b bottom) (branch b bottom)
    (CF.selector 0 (N.count b) i) (F.point (N.count b) 2 i)) (branch b bottom i).
Proof. apply R.generated_point_beta. Qed.

Lemma branch_replace b bottom i m n (sigma : Fin m -> Term nat n) :
  replace sigma (@branch m b bottom i) = @branch n b bottom i.
Proof. unfold branch; cbn [replace]; now rewrite M.truth_type_replace. Qed.
Theorem coherence_beta {n} b bottom (q e : Term nat n) :
  reduces_to nat n (app (app (coherence b bottom) q) e)
    (F.eliminate (N.count b) 2 (motive b bottom) (branch b bottom) q e).
Proof.
  unfold coherence,F.uniform_eliminator,F.eliminator_at.
  eapply rtc_trans; [apply (@app_cong_l nat (reduces_to nat) _),rtc_in,step_beta|].
  unfold subst; cbn [replace]; rewrite F.generated_replace,N.eliminate_replace.
  cbn [replace transpose fin_match].
  eapply rtc_step; [apply step_beta|].
  unfold subst; rewrite N.eliminate_replace; cbn [replace fin_match].
  unfold shift; rewrite !replace_rename,!motive_replace.
  unfold F.eliminate; erewrite R.supply_ext; [reflexivity|].
  intro i; rewrite !replace_rename,!branch_replace; reflexivity.
Qed.
Theorem canonical_transfer_beta {n} b bottom i (v : Term nat n) :
  reduces_to nat n
    (app (app (app (coherence b bottom) (CF.selector 0 (N.count b) i))
      (F.point (N.count b) 2 i)) v) v.
Proof.
  eapply rtc_trans; [apply (@app_cong_l nat (reduces_to nat) _),coherence_beta|].
  eapply rtc_trans; [apply (@app_cong_l nat (reduces_to nat) _),canonical_coherence_beta|].
  apply rtc_in,step_beta.
Qed.
Theorem canonical_recovery_beta {n} b bottom i (h : Term nat n) :
  reduces_to nat n
    (recover_body b bottom (CF.selector 0 (N.count b) i) (F.point (N.count b) 2 i) h)
    (app (app (J.reflect b) (J.query_code b (B.true_root b bottom i))) h).
Proof.
  unfold recover_body; eapply rtc_trans; [apply canonical_transfer_beta|].
  apply (@app_cong_l nat (reduces_to nat) _),(@app_cong_r nat (reduces_to nat) _),B.true_map_beta.
Qed.

End CheckerTruthCoherence.
