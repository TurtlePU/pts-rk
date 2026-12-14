(** A left-continuation consumer for the independent one-layer raw view.
    Arbitrary Boolean suffixes remain opaque.  Only beta conversion under
    Holds is used: no Boolean canonicity, eta or semantic admission premise.
    This does not extract a right-hand conjunct from arbitrary selectors. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectREval DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  GuardedTables InternalCodeComparison InternalExecutionGraph InternalHeadObservation
  NamedTemplates NamedBeta RepresentedCheckerClauses.
Import ListNotations.

Module HeadContinuation.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module GT := GuardedTables.GuardedTables.
Module CMP := InternalCodeComparison.InternalCodeComparison.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Module IH := InternalHeadObservation.InternalHeadObservation.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.

Definition C := NClosed IC.carrier.
Definition B := NClosed GT.boolean.
Definition And b c := napps (NClosed CMP.conjunction) [b;c].
Definition Holds b := IH.Holds b.
Definition Test y := NApp (NClosed (CMP.is_atom TSort)) y.
Definition suffix_result y k := nArrow (Holds (And (Test y) k)) (NClosed Bottom).
Definition result y := npis [(31,IH.NotSort y);(32,B)] (suffix_result y (NVar 32)).
Definition motive := NLam 201 C (result (NVar 201)).
Definition motive_term := close motive eq_refl.
Theorem motive_typed : Typed ε motive_term (Arrow IC.carrier (𝓤 2)).
Proof. RkCheck.certify_with 512. Qed.

Definition atom_case t := close
  (nlams [(31,IH.NotSort (NClosed (IC.atom t)));(32,B);
    (33,Holds (And (Test (NClosed (IC.atom t))) (NVar 32)))]
    (NVar (if IH.sort_tag t then 31 else 33))) (ltac:(destruct t;reflexivity)).
Definition pair_case := close
  (nlams [(201,C);(202,C);(31,IH.NotSort (IH.Pair (NVar 201) (NVar 202)));(32,B);
    (33,Holds (And (Test (IH.Pair (NVar 201) (NVar 202))) (NVar 32)))]
    (NVar 33)) eq_refl.
Definition arguments := [motive] ++
  map (fun t=>NClosed (atom_case t)) IC.tags ++ [NClosed pair_case].
Definition fields := [(0,C);(1,IH.View (NVar 0))].
Definition refuter_type := close (npis fields (result (NVar 0))) eq_refl.
Definition refuter := close (nlams fields (napps (NVar 1) arguments)) eq_refl.
Theorem refuter_type_sorted : Typed ε refuter_type (𝓤 5).
Proof. RkCheck.certify_with 1024. Qed.
Theorem refuter_typed : Typed ε refuter refuter_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition result_at {n} (y:Term nat n) :=
  RC.open_term (result (NVar 0)) (NT.update (fun _=>None) 0 y) eq_refl.
Definition refute_at {n} (y v:Term nat n) := NB.apply_spine (lift_closed refuter) [y;v].
Theorem refute_application {n} (G:Ctx nat n) y v :
  Typed G y (lift_closed IC.carrier) -> Typed G v (IH.view_at y) ->
  Typed G (refute_at y v) (result_at y).
Proof.
  intros Hy Hv; unfold refute_at,result_at.
  eapply NB.named_spine_application with (fields:=fields)
    (e:=fun _=>None) (body:=result (NVar 0)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hy|].
    eapply NB.named_spine_cons; [reflexivity|exact Hv|constructor].
  - exact (NT.evaluate_close (npis fields (result (NVar 0))) eq_refl n (fun _=>None)).
  - reflexivity.
  - exact (lift_closed_typed G _ _ refuter_typed).
Qed.

Definition suffix_at {n} (y v h k:Term nat n) :=
  NB.apply_spine (lift_closed refuter) [y;v;h;k].
Theorem suffix_application {n} (G:Ctx nat n) y v h k :
  Typed G y (lift_closed IC.carrier) -> Typed G v (IH.view_at y) ->
  Typed G h (IH.IsNotSort y) -> Typed G k (lift_closed GT.boolean) ->
  Typed G (suffix_at y v h k)
    (Arrow (EG.holds_at (CMP.conjunction_at (app (lift_closed (CMP.is_atom TSort)) y) k))
      (lift_closed Bottom)).
Proof.
  intros Hy Hv Hh Hk; unfold suffix_at.
  eapply NB.named_spine_application with
    (fields:=fields++[(31,IH.NotSort (NVar 0));(32,B)])
    (e:=fun _=>None) (body:=suffix_result (NVar 0) (NVar 32)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hy|].
    eapply NB.named_spine_cons; [reflexivity|exact Hv|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|].
    eapply NB.named_spine_cons; [reflexivity|exact Hk|constructor].
  - exact (NT.evaluate_close (npis fields (result (NVar 0))) eq_refl n (fun _=>None)).
  - reflexivity.
  - exact (lift_closed_typed G _ _ refuter_typed).
Qed.
Theorem refute_accepted {n} (G:Ctx nat n) y v h k p :
  Typed G y (lift_closed IC.carrier) -> Typed G v (IH.view_at y) ->
  Typed G h (IH.IsNotSort y) -> Typed G k (lift_closed GT.boolean) ->
  Typed G p (EG.holds_at (CMP.conjunction_at (app (lift_closed (CMP.is_atom TSort)) y) k)) ->
  Typed G (app (suffix_at y v h k) p) (lift_closed Bottom).
Proof.
  intros Hy Hv Hh Hk Hp; eapply arrow_application;
    [apply suffix_application; assumption|exact Hp].
Qed.

Definition fold_arguments {n} : list (Term nat n) :=
  [lift_closed motive_term] ++ map (fun t=>lift_closed (atom_case t)) IC.tags ++
  [lift_closed pair_case].
Theorem refute_beta {n} (y v:Term nat n) :
  reduces_to nat n (refute_at y v) (NB.apply_spine v fold_arguments).
Proof.
  unfold refute_at,refuter; eapply RC.closed_spine_reduce;
    [repeat constructor|reflexivity].
Qed.
Theorem suffix_beta {n} (y v h k:Term nat n) :
  reduces_to nat n (suffix_at y v h k)
    (NB.apply_spine (NB.apply_spine v fold_arguments) [h;k]).
Proof.
  change (reduces_to nat n (NB.apply_spine (refute_at y v) [h;k])
    (NB.apply_spine (NB.apply_spine v fold_arguments) [h;k])).
  apply RC.spine_reduces,refute_beta.
Qed.

(** These identities hold at arbitrary, even untyped, Boolean-shaped inputs.
    The right-unit identity is ONLY under Holds; no selector eta is used. *)
Lemma holds_associativity_schema :
  EG.holds_at (CMP.conjunction_at
    (CMP.conjunction_at (@var nat 3 (fsucc (fsucc fzero))) (var (fsucc fzero))) (var fzero)) =ᵝ
  EG.holds_at (CMP.conjunction_at (var (fsucc (fsucc fzero)))
    (CMP.conjunction_at (var (fsucc fzero)) (var fzero))).
Proof. apply (RkEval.convert_equal_sound 256); vm_compute; reflexivity. Qed.
Theorem holds_associativity {n} (b c k:Term nat n) :
  EG.holds_at (CMP.conjunction_at (CMP.conjunction_at b c) k) =ᵝ
  EG.holds_at (CMP.conjunction_at b (CMP.conjunction_at c k)).
Proof.
  pose proof (replace_equiv
    (fin_match k (fin_match c (fin_match b (fun i:Fin 0=>match i with end))))
    _ _ holds_associativity_schema) as H.
  unfold EG.holds_at,CMP.conjunction_at in H; structural_substitution_in H; exact H.
Qed.
Lemma holds_right_unit_schema :
  EG.holds_at (CMP.conjunction_at (@var nat 1 fzero) (lift_closed (GT.point true))) =ᵝ
  EG.holds_at (var fzero).
Proof. apply (RkEval.convert_equal_sound 256); vm_compute; reflexivity. Qed.
Theorem holds_right_unit {n} (b:Term nat n) :
  EG.holds_at (CMP.conjunction_at b (lift_closed (GT.point true))) =ᵝ EG.holds_at b.
Proof.
  pose proof (replace_equiv (fin_match b (fun i:Fin 0=>match i with end))
    _ _ holds_right_unit_schema) as H.
  unfold EG.holds_at,CMP.conjunction_at in H; structural_substitution_in H; exact H.
Qed.
Lemma holds_false_left_schema :
  EG.holds_at (CMP.conjunction_at (lift_closed (GT.point false)) (@var nat 1 fzero)) =ᵝ
  lift_closed Bottom.
Proof. apply (RkEval.convert_equal_sound 256); vm_compute; reflexivity. Qed.
Theorem holds_false_left {n} (k:Term nat n) :
  EG.holds_at (CMP.conjunction_at (lift_closed (GT.point false)) k) =ᵝ lift_closed Bottom.
Proof.
  pose proof (replace_equiv (fin_match k (fun i:Fin 0=>match i with end))
    _ _ holds_false_left_schema) as H.
  unfold EG.holds_at,CMP.conjunction_at in H; structural_substitution_in H; exact H.
Qed.

End HeadContinuation.
