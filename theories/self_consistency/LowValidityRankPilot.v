(** Fixed-rank generation and motive padding for the low-validity experiment.
    This is a rank prerequisite only: no typing/checker-validity preservation,
    normalization, or all-budget soundness is asserted here. Existing raw code
    constructors and the original PTS rules are unchanged. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier.
Import ListNotations.

Module LowValidityRankPilot.
Import CommonCodes Core Structural InternalCarrier.InternalCarrier.

(** Gen eliminates at EXACT motive rank 4. Its fibre has rank 6; binding
    a generation certificate requires rank 7. Neither is cumulativity. *)
Definition gen_fields := [(200, nArrow (NClosed carrier) (NSort 4))] ++
  case_fields ++ [(205, pair_case)].
Definition gen : closed_term := close
  (NLam 0 (NClosed carrier)
    (npis gen_fields (NApp (NVar 200) (NVar 0)))) eq_refl.
Definition gen_atom t : closed_term := close
  (nlams gen_fields (NVar (300 + tag_number t)))
    (ltac:(destruct t; reflexivity)).
Definition gen_pair : closed_term := close
  (nlams [(0, NClosed carrier); (1, NClosed carrier);
    (2, NApp (NClosed gen) (NVar 0)); (3, NApp (NClosed gen) (NVar 1))]
    (nlams gen_fields (napps (NVar 205)
      [NVar 0; NVar 1; use_guard (NVar 2); use_guard (NVar 3)]))) eq_refl.

Definition Gen {n} (x : Term nat n) := app (lift_closed gen) x.
Definition gen_pair_type : closed_term :=
  Π carrier (Π (lift_closed carrier)
    (Arrow (Gen (var (fsucc fzero)))
      (Arrow (Gen (var fzero))
        (Gen (PairTerm (var (fsucc fzero)) (var fzero)))))).

Theorem gen_sorted : Typed ε gen (Arrow carrier (𝓤 6)).
Proof. RkCheck.certify_with 256. Qed.
Theorem gen_atom_typed t : Typed ε (gen_atom t) (app gen (atom t)).
Proof. destruct t; RkCheck.certify_with 256. Qed.
Theorem gen_pair_type_sorted : Typed ε gen_pair_type (𝓤 7).
Proof. RkCheck.certify_with 256. Qed.
Theorem gen_pair_typed : Typed ε gen_pair gen_pair_type.
Proof. RkCheck.certify_with 256. Qed.

Lemma Gen_replace {m n} (f : Fin m -> Term nat n) x :
  replace f (Gen x) = Gen (replace f x).
Proof. unfold Gen; cbn [replace]; rewrite replace_lift_closed; reflexivity. Qed.
Lemma Gen_sorted {n} (G : Ctx nat n) x :
  Typed G x (lift_closed carrier) -> Typed G (Gen x) (𝓤 6).
Proof.
  intro Hx. unfold Gen. eapply arrow_application; [|exact Hx].
  pose proof (lift_closed_typed G _ _ gen_sorted) as H.
  unfold lift_closed at 2 in H; rewrite rename_arrow in H; exact H.
Qed.

Lemma gen_pair_application x y gx gy :
  Typed ε x carrier -> Typed ε y carrier ->
  Typed ε gx (app gen x) -> Typed ε gy (app gen y) ->
  Typed ε (app (app (app (app gen_pair x) y) gx) gy)
    (app gen (app (app pair x) y)).
Proof.
  intros Hx Hy Hgx Hgy.
  pose proof (tApp gen_pair_typed Hx) as H.
  unfold gen_pair_type in H.
  structural_substitution_in H.
  repeat rewrite Gen_replace in H; repeat rewrite PairTerm_replace in H.
  cbn [replace transpose fin_match] in H.
  pose proof (tApp H Hy) as J.
  structural_substitution_in J.
  repeat rewrite Gen_replace in J; repeat rewrite PairTerm_replace in J.
  cbn [replace transpose fin_match] in J.
  rewrite !replace_shift_substitution in J.
  unfold Gen, PairTerm in J; rewrite !lift_closed_zero in J.
  eapply arrow_application; [|exact Hgy].
  eapply arrow_application; [exact J |exact Hgx].
Qed.

Fixpoint generation4 (c : code) : closed_term :=
  match c with
  | Atom t => gen_atom t
  | Pair a b => app (app (app (app gen_pair (quote a)) (quote b))
      (generation4 a)) (generation4 b)
  end.

Theorem generation4_typed c : Typed ε (generation4 c) (app gen (quote c)).
Proof.
  induction c; cbn [generation4 quote]; [apply gen_atom_typed |].
  apply gen_pair_application; auto using quote_typed.
Qed.

Theorem all_raw_codes_generated c :
  Typed ε (quote c) carrier /\ Typed ε (generation4 c) (app gen (quote c)).
Proof. split; [apply quote_typed |apply generation4_typed]. Qed.


(** An inhabited type at exact rank 3 gives an explicit padding operation
    from rank 3 to rank 4. The inhabitant, not an implicit universe coercion,
    removes the padding. *)
Definition unit3 : closed_term := close
  (NPi 40 (NSort 2) (nArrow (NVar 40) (NVar 40))) eq_refl.
Definition star3 : closed_term := close
  (nlams [(40,NSort 2);(41,NVar 40)] (NVar 41)) eq_refl.
Definition pad3 : closed_term := close
  (NLam 40 (NSort 3) (nArrow (NClosed unit3) (NVar 40))) eq_refl.
Definition raise3_type : closed_term := close
  (NPi 40 (NSort 3) (nArrow (NVar 40)
    (nArrow (NClosed unit3) (NVar 40)))) eq_refl.
Definition raise3 : closed_term := close
  (nlams [(40,NSort 3);(41,NVar 40);(42,NClosed unit3)] (NVar 41)) eq_refl.
Definition lower3_type : closed_term := close
  (NPi 40 (NSort 3) (nArrow (nArrow (NClosed unit3) (NVar 40))
    (NVar 40))) eq_refl.
Definition lower3 : closed_term := close
  (nlams [(40,NSort 3);(41,nArrow (NClosed unit3) (NVar 40))]
    (NApp (NVar 41) (NClosed star3))) eq_refl.
Theorem unit3_sorted : Typed ε unit3 (𝓤 3).
Proof. RkCheck.certify_with 128. Qed.
Theorem star3_typed : Typed ε star3 unit3.
Proof. RkCheck.certify_with 128. Qed.
Theorem pad3_typed : Typed ε pad3 (Arrow (𝓤 3) (𝓤 4)).
Proof. RkCheck.certify_with 128. Qed.
Theorem raise3_sorted : Typed ε raise3_type (𝓤 4).
Proof. RkCheck.certify_with 128. Qed.
Theorem raise3_typed : Typed ε raise3 raise3_type.
Proof. RkCheck.certify_with 128. Qed.
Theorem lower3_sorted : Typed ε lower3_type (𝓤 5).
Proof. RkCheck.certify_with 128. Qed.
Theorem lower3_typed : Typed ε lower3 lower3_type.
Proof. RkCheck.certify_with 128. Qed.


Theorem lower_raise_beta {n} (P p : Term nat n) :
  reduces_to nat n
    (app (app (lift_closed lower3) P)
      (app (app (lift_closed raise3) P) p)) p.
Proof.
  do 5 (eapply rtc_step;
    [apply RkEval.head_step_sound; reflexivity|]).
  change (reduces_to nat n (subst (shift p) (lift_closed star3)) p).
  unfold subst; rewrite replace_shift_substitution; reflexivity.
Qed.

(** The old motive-1 Good predicate itself has fibre rank 4, so it is a
    legal motive for Gen. This direction needs no semantic checker facts;
    the converse is not asserted. *)
Definition forget_type : closed_term := close
  (npis [(0,NClosed carrier);(1,NApp (NClosed gen) (NVar 0))]
    (NApp (NClosed good) (NVar 0))) eq_refl.
Definition forget : closed_term := close
  (nlams [(0,NClosed carrier);(1,NApp (NClosed gen) (NVar 0))]
    (napps (NVar 1) ([NClosed good] ++
      map (fun t => NClosed (good_atom t)) tags ++ [NClosed good_pair]))) eq_refl.
Theorem forget_sorted : Typed ε forget_type (𝓤 7).
Proof. RkCheck.certify_with 512. Qed.
Theorem forget_typed : Typed ε forget forget_type.
Proof. RkCheck.certify_with 512. Qed.

(** A concrete exact-rank eliminator for arbitrary rank-3 motives. The
    generation proof remains OUTSIDE its motive; its rank-6 type is never
    smuggled into a rank-4 motive. *)
Definition low_case_fields := map (fun t =>
  (300 + tag_number t, NApp (NVar 200) (NClosed (atom t)))) tags.
Definition low_fields := [(200,nArrow (NClosed carrier) (NSort 3))] ++
  low_case_fields ++ [(205,pair_case)].
Definition padded_motive := NLam 201 (NClosed carrier)
  (nArrow (NClosed unit3) (NApp (NVar 200) (NVar 201))).
Definition padded_atom t := NLam 210 (NClosed unit3) (NVar (300 + tag_number t)).
Definition padded_pair := nlams [(201,NClosed carrier);(202,NClosed carrier);
  (206,nArrow (NClosed unit3) (NApp (NVar 200) (NVar 201)));
  (207,nArrow (NClosed unit3) (NApp (NVar 200) (NVar 202)));
  (210,NClosed unit3)]
  (napps (NVar 205) [NVar 201;NVar 202;
    NApp (NVar 206) (NClosed star3);NApp (NVar 207) (NClosed star3)]).
Definition eliminate3_type : closed_term := close
  (npis (low_fields ++ [(0,NClosed carrier);(1,NApp (NClosed gen) (NVar 0))])
    (NApp (NVar 200) (NVar 0))) eq_refl.
Definition eliminate3 : closed_term := close
  (nlams (low_fields ++ [(0,NClosed carrier);(1,NApp (NClosed gen) (NVar 0))])
    (napps (NVar 1) ([padded_motive] ++ map padded_atom tags ++
      [padded_pair;NClosed star3]))) eq_refl.
Theorem eliminate3_sorted : Typed ε eliminate3_type (𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem eliminate3_typed : Typed ε eliminate3 eliminate3_type.
Proof. RkCheck.certify_with 1024. Qed.

End LowValidityRankPilot.
