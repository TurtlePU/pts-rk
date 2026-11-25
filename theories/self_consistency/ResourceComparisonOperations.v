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
From PTSrk.SelfConsistency Require Import ResourceComparisonHeads.
Module ResourceComparisonOperations.
Import CommonCodes Core Structural.
Include ResourceComparisonHeads.ResourceComparisonHeads.
Definition Zip x y := napps(NClosed CMP.zip)[Down x;Down y].
Definition AtomZip t y := NApp(NClosed(CMP.atom_zip t))(Down y).
Definition PairAtomZip t x y := napps(NClosed(CMP.pair_atom_zip t))[Down x;Down y].
Definition PairZip a b c d z w := napps(NClosed CMP.pair_pair_zip)
 [Down a;Down b;Down c;Down d;z;w].
Definition Compare x y z := napps(NClosed CMP.compare)[Down x;Down y;z].
Definition Same x y := napps(NClosed EG.same)[x;y].
Definition indices := [(0,C);(1,C);(2,Zip(NVar 0)(NVar 1));(3,B)].
Definition predicate := npis indices(NSort 4).
Definition At x y z b := napps(NVar 200)[x;y;z;b].
Definition atom_args := [(201,C);(211,BC.G(NVar 201))].
Definition atom_conclusion t := At(NClosed(BC.atom t))(NVar 201)
 (AtomZip t(NVar 201))(Test t(NVar 201)).
Definition atom_case t := npis atom_args(atom_conclusion t).
Definition pair_atom_args := [(201,C);(202,C)].
Definition pair_atom_conclusion t := At(BC.Node(NVar 201)(NVar 202))(NClosed(BC.atom t))
 (PairAtomZip t(NVar 201)(NVar 202))GT.F.
Definition pair_atom_case t := npis pair_atom_args(pair_atom_conclusion t).
Definition pair_args := [(201,C);(202,C);(203,C);(204,C);
 (205,Zip(NVar 201)(NVar 203));(206,Zip(NVar 202)(NVar 204));(207,B);(208,B)].
Definition pair_conclusion := At(BC.Node(NVar 201)(NVar 202))(BC.Node(NVar 203)(NVar 204))
 (PairZip(NVar 201)(NVar 202)(NVar 203)(NVar 204)(NVar 205)(NVar 206))
 (And(NVar 207)(NVar 208)).
Definition pair_case := npis(pair_args++
 [(209,At(NVar 201)(NVar 203)(NVar 205)(NVar 207));
  (210,At(NVar 202)(NVar 204)(NVar 206)(NVar 208))])pair_conclusion.
Definition fields := [(200,predicate)]++
 map(fun t=>(300+IC.tag_number t,atom_case t))IC.tags++
 map(fun t=>(400+IC.tag_number t,pair_atom_case t))IC.tags++[(500,pair_case)].
Definition trace_type := close(npis indices(NSort 8))eq_refl.
Definition trace := close(nlams indices(npis fields(At(NVar 0)(NVar 1)(NVar 2)(NVar 3))))eq_refl.
Definition Trace x y z b := napps(NClosed trace)[x;y;z;b].
Definition use_trace h := napps h([NVar 200]++
 map(fun t=>NVar(300+IC.tag_number t))IC.tags++
 map(fun t=>NVar(400+IC.tag_number t))IC.tags++[NVar 500]).
Theorem trace_type_sorted : Typed ε trace_type(𝓤 5).
Proof. RkCheck.certify_with 1024. Qed.
Theorem trace_sorted : Typed ε trace trace_type.
Proof. RkCheck.certify_with 4096. Qed.
End ResourceComparisonOperations.
Print Assumptions ResourceComparisonOperations.trace_sorted.
