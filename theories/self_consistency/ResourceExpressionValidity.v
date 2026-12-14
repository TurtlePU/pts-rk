(** Independent generation of residual programs and their low validity.
    Both Boolean leaves are generated, irrespective of acceptance. This is
    expression provenance only; resource-source analysis is a separate bridge. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import GuardedTables InternalComparisonFolds
  BranchingCarrierValidity LowValidityRankPilot.
Import ListNotations.
Module ResourceExpressionValidity.
Import CommonCodes Core Structural.
Module F := InternalComparisonFolds.InternalComparisonFolds.
Module V := BranchingCarrierValidity.BranchingCarrierValidity.
Module GT := GuardedTables.GuardedTables.
Module L := LowValidityRankPilot.LowValidityRankPilot.
Definition E := NClosed F.expression.
Definition Leaf b := NApp(NClosed F.leaf)b.
Definition Both x y := napps(NClosed F.both)[x;y].
Definition Eval x := NApp(NClosed F.evaluate)x.
Definition Valid x := V.Holds(Eval x).
Definition True := Leaf GT.T.
Definition False := Leaf GT.F.
Definition fields := [(20,nArrow E(NSort 4));
  (21,NApp(NVar 20)True);(22,NApp(NVar 20)False);
  (23,npis[(30,E);(31,E);(32,NApp(NVar 20)(NVar 30));
    (33,NApp(NVar 20)(NVar 31))](NApp(NVar 20)(Both(NVar 30)(NVar 31))))].
Definition gen := close(NLam 0 E(npis fields(NApp(NVar 20)(NVar 0))))eq_refl.
Definition Gen x := NApp(NClosed gen)x.
Definition gen_leaf (b:bool) := close(nlams fields(NVar(if b then 21 else 22)))
  (ltac:(destruct b;reflexivity)).
Definition gen_args := [(0,E);(1,E);(2,Gen(NVar 0));(3,Gen(NVar 1))].
Definition use g := napps g [NVar 20;NVar 21;NVar 22;NVar 23].
Definition gen_both_type := close(npis gen_args(Gen(Both(NVar 0)(NVar 1))))eq_refl.
Definition gen_both := close(nlams(gen_args++fields)
  (napps(NVar 23)[NVar 0;NVar 1;use(NVar 2);use(NVar 3)]))eq_refl.
Theorem gen_sorted : Typed ε gen(Arrow F.expression(𝓤 6)).
Proof. RkCheck.certify_with 256. Qed.
Theorem gen_leaf_typed b : Typed ε(gen_leaf b)
  (app gen(app F.leaf(GT.point b))).
Proof. destruct b;RkCheck.certify_with 256. Qed.
Theorem gen_both_type_sorted : Typed ε gen_both_type(𝓤 7).
Proof. RkCheck.certify_with 512. Qed.
Theorem gen_both_typed : Typed ε gen_both gen_both_type.
Proof. RkCheck.certify_with 512. Qed.

Definition guarded x := nArrow(NClosed L.unit3)(V.Can(Eval x)).
Definition guard_motive := NLam 30 E(guarded(NVar 30)).
Definition guard_leaf b := NLam 40(NClosed L.unit3)(NClosed(GT.canonical 2 b)).
Definition guard_both := nlams[(30,E);(31,E);
  (32,guarded(NVar 30));(33,guarded(NVar 31));(40,NClosed L.unit3)]
  (napps(NClosed V.and_guard)[Eval(NVar 30);NApp(NVar 32)(NVar 40);
    Eval(NVar 31);NApp(NVar 33)(NVar 40)]).
Definition guard_type := close(npis[(0,E);(1,Gen(NVar 0))](V.Can(Eval(NVar 0))))eq_refl.
Definition guard := close(nlams[(0,E);(1,Gen(NVar 0))]
  (NApp(napps(NVar 1)[guard_motive;guard_leaf true;guard_leaf false;guard_both])
    (NClosed L.star3)))eq_refl.
Theorem guard_type_sorted : Typed ε guard_type(𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem guard_typed : Typed ε guard guard_type.
Proof. RkCheck.certify_with 1024. Qed.
Definition validity := close(NLam 0 E(Valid(NVar 0)))eq_refl.
Theorem validity_sorted : Typed ε validity(Arrow F.expression(𝓤 1)).
Proof. RkCheck.certify_with 256. Qed.

End ResourceExpressionValidity.
Print Assumptions ResourceExpressionValidity.gen_both_typed.
Print Assumptions ResourceExpressionValidity.guard_typed.
Print Assumptions ResourceExpressionValidity.validity_sorted.
