(** Exact rank boundaries for the DIRECT same-graph prefix invariant.
    These refute these motive instantiations, not native prefix extraction
    by every possible encoding or the consistency programme. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRStructural DirectRCheck.
From PTSrk.SelfConsistency Require Import BranchingCarrier ResourceSourceLiftBinary
 PositiveNormalizationNativeTower.
Import ListNotations.
Module PositiveNormalizationNativeTowerBoundary.
Import CommonCodes Core Structural ResourceSourceLiftBinary.ResourceSourceLiftBinary
 PositiveNormalizationNativeTower.PositiveNormalizationNativeTower.

Definition continuation h result := npis[(51,C);(52,Tower h(NVar 51))]result.
Definition prefix_package (negative:bool) := close(NLam 0 C
 (if negative then nArrow(continuation(NVar 0)(NClosed Bottom))(NClosed Bottom)
 else NPi 50(NSort 0)(nArrow(continuation(NVar 0)(NVar 50))(NVar 50))))
 (ltac:(destruct negative;reflexivity)).
Definition package_type := Arrow BranchingCarrier.BranchingCarrier.carrier(𝓤 12).
Theorem package_sorted negative:Typed ε(prefix_package negative)package_type.
Proof. destruct negative;RkCheck.certify_with 8192. Qed.

Theorem package_instance_sorted {n}(G:Ctx nat n)negative h:
 Typed G h(lift_closed BranchingCarrier.BranchingCarrier.carrier) ->
 Typed G(app(lift_closed(prefix_package negative))h)(𝓤 12).
Proof.
 intro Hh;pose proof(lift_closed_typed G _ _ (package_sorted negative))as H.
 unfold package_type in H;unfold lift_closed at 2 in H;rewrite rename_arrow in H.
 eapply arrow_application;[exact H|exact Hh].
Qed.
Theorem package_not_motive {n}(G:Ctx nat n)negative h:
 Typed G h(lift_closed BranchingCarrier.BranchingCarrier.carrier) ->
 ~Typed G(app(lift_closed(prefix_package negative))h)(𝓤 8).
Proof.
 intros Hh H;pose proof(uniqueness_of_typing G _ _ _
  (package_instance_sorted G negative h Hh)H)as E.
 apply equiv_𝓤_inversion in E;discriminate.
Qed.

(** Retaining a child graph for later use also exceeds the input motive,
    even when its result has rank zero. Opening just the existential's
    result sort therefore does not justify this callback as a motive. *)
Definition child_callback := close(nlams[(0,C);(1,C);(50,NSort 0)]
 (nArrow(Tower(NVar 0)(NVar 1))(NVar 50)))eq_refl.
Definition callback_type := close(npis[(0,C);(1,C);(50,NSort 0)](NSort 11))eq_refl.
Theorem callback_sorted:Typed ε child_callback callback_type.
Proof. RkCheck.certify_with 8192. Qed.

(** A predecessor-style fold that retains two results of its opened
    U8 algebra needs a U10 Church pair. The negative pair has the same
    obstruction. Lower result algebras can avoid this particular gap. *)
Definition opened_pair (negative:bool) := close(nlams[(0,NSort 8);(1,NSort 8)]
 (if negative then
  nArrow(nArrow(NVar 0)(nArrow(NVar 1)(NClosed Bottom)))(NClosed Bottom)
 else NPi 50(NSort 8)
  (nArrow(nArrow(NVar 0)(nArrow(NVar 1)(NVar 50)))(NVar 50))))
 (ltac:(destruct negative;reflexivity)).
Definition pair_type := close(npis[(0,NSort 8);(1,NSort 8)](NSort 10))eq_refl.
Theorem pair_sorted negative:Typed ε(opened_pair negative)pair_type.
Proof. destruct negative;RkCheck.certify_with 1024. Qed.

Theorem reranking_does_not_close_package_gap motive graph_rank:
 motive<graph_rank ->motive<Nat.max(S(Nat.max(S graph_rank)0))0.
Proof. lia. Qed.
Theorem reranking_does_not_close_pair_gap motive:
 motive<Nat.max(S(Nat.max(S motive)(Nat.max(S motive)motive)))motive.
Proof. lia. Qed.
End PositiveNormalizationNativeTowerBoundary.
Print Assumptions PositiveNormalizationNativeTowerBoundary.package_sorted.
Print Assumptions PositiveNormalizationNativeTowerBoundary.package_not_motive.
Print Assumptions PositiveNormalizationNativeTowerBoundary.callback_sorted.
Print Assumptions PositiveNormalizationNativeTowerBoundary.pair_sorted.
Print Assumptions PositiveNormalizationNativeTowerBoundary.reranking_does_not_close_package_gap.
Print Assumptions PositiveNormalizationNativeTowerBoundary.reranking_does_not_close_pair_gap.
