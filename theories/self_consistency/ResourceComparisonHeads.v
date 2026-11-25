(** C1-indexed execution of the actual old-carrier comparison program.
    Generation guards classify atom heads; they never assert an answer.
    Trace constructors retain the concrete Zip witness and Boolean operation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  InternalCodeComparison InternalExecutionGraph GuardedTables
  BranchingCarrier BranchingCarrierValidity LowValidityRankPilot ResourceCarrierBridge.
Import ListNotations.
Module ResourceComparisonHeads.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module CMP := InternalCodeComparison.InternalCodeComparison.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Module GT := GuardedTables.GuardedTables.
Module BC := BranchingCarrier.BranchingCarrier.
Module V := BranchingCarrierValidity.BranchingCarrierValidity.
Module L := LowValidityRankPilot.LowValidityRankPilot.
Module Bridge := ResourceCarrierBridge.ResourceCarrierBridge.
Definition C := BC.C.
Definition B := GT.B.
Definition Down := Bridge.Down.
Definition Test t y := NApp(NClosed(CMP.is_atom t))(Down y).
Definition And x y := napps(NClosed CMP.conjunction)[x;y].
Definition Can2 := GT.Can 2.
Definition Can4 := GT.Can 4.
Definition bool4_fields := [(40,nArrow B(NSort 4));
 (41,NApp(NVar 40)GT.T);(42,NApp(NVar 40)GT.F)].
Definition head_pred t y := NApp(NVar 40)(Test t y).
Definition head4_pair t := nlams[(201,C);(202,C);
 (206,head_pred t(NVar 201));(207,head_pred t(NVar 202))](NVar 42).
Definition head_guard4_type t := close(npis[(0,C);(1,BC.G(NVar 0))](Can4(Test t(NVar 0))))
 (ltac:(destruct t;reflexivity)).
Definition head_guard4 t := close(nlams([(0,C);(1,BC.G(NVar 0))]++bool4_fields)
 (napps(NVar 1)([NLam 201 C(head_pred t(NVar 201))]++
 map(fun u=>NVar(if Nat.eqb(IC.tag_number t)(IC.tag_number u)then 41 else 42))IC.tags++
 [head4_pair t]))) (ltac:(destruct t;reflexivity)).
Theorem head_guard4_type_sorted t : Typed ε(head_guard4_type t)(𝓤 7).
Proof. destruct t;RkCheck.certify_with 1024. Qed.
Theorem head_guard4_typed t : Typed ε(head_guard4 t)(head_guard4_type t).
Proof. destruct t;RkCheck.certify_with 2048. Qed.
Definition low_guard y := nArrow(NClosed L.unit3)(Can2 y).
Definition lower4_type := close(npis[(0,B);(1,Can4(NVar 0))](Can2(NVar 0)))eq_refl.
Definition lower4 := close(nlams[(0,B);(1,Can4(NVar 0))]
 (NApp(napps(NVar 1)[NLam 10 B(low_guard(NVar 10));
 NLam 11(NClosed L.unit3)(NClosed(GT.canonical 2 true));
 NLam 11(NClosed L.unit3)(NClosed(GT.canonical 2 false))])(NClosed L.star3)))eq_refl.
Theorem lower4_typed : Typed ε lower4 lower4_type.
Proof. RkCheck.certify_with 1024. Qed.
Definition head_guard2_type t := close(npis[(0,C);(1,BC.G(NVar 0))](Can2(Test t(NVar 0))))
 (ltac:(destruct t;reflexivity)).
Definition head_guard2 t := close(nlams[(0,C);(1,BC.G(NVar 0))]
 (napps(NClosed lower4)[Test t(NVar 0);napps(NClosed(head_guard4 t))[NVar 0;NVar 1]]))
 (ltac:(destruct t;reflexivity)).
Theorem head_guard2_typed t : Typed ε(head_guard2 t)(head_guard2_type t).
Proof. destruct t;RkCheck.certify_with 2048. Qed.

End ResourceComparisonHeads.
Print Assumptions ResourceComparisonHeads.head_guard4_typed.
Print Assumptions ResourceComparisonHeads.head_guard2_typed.
