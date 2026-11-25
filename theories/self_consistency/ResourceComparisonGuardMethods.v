(** Derive low Boolean generation and evaluator observation from an actual
    source-indexed comparison trace. Output guards are not trace fields. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Inversions Preservation AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  GuardedTables InternalExecutionGraph BranchingCarrierValidity LowValidityRankPilot
  ResourceComparisonOperations NamedTemplates NamedBeta RepresentedCheckerClauses HeadConversionCheck.
Import ListNotations.
Module ResourceComparisonGuardMethods.
Import CommonCodes Core Structural.
Module O := ResourceComparisonOperations.ResourceComparisonOperations.
Module GT := GuardedTables.GuardedTables.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Module V := BranchingCarrierValidity.BranchingCarrierValidity.
Module L := LowValidityRankPilot.LowValidityRankPilot.
Module IC := InternalCarrier.InternalCarrier.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.
Definition args_from trace := O.indices++[(4,napps trace(map NVar[0;1;2;3]))].
Definition args := args_from(NClosed O.trace).
Definition guard_motive := nlams O.indices(O.low_guard(NVar 3)).
Definition guard_atom_from (head:tag->named) t := nlams(O.atom_args++[(220,NClosed L.unit3)])
 (napps(head t)[NVar 201;NVar 211]).
Definition guard_atom := guard_atom_from(fun t=>NClosed(O.head_guard2 t)).
Definition guard_pair_atom (t:tag) := nlams(O.pair_atom_args++[(220,NClosed L.unit3)])
 (NClosed(GT.canonical 2 false)).
Definition guard_pair := nlams(O.pair_args++
 [(209,O.low_guard(NVar 207));(210,O.low_guard(NVar 208));(220,NClosed L.unit3)])
 (napps(NClosed V.and_guard)[NVar 207;NApp(NVar 209)(NVar 220);
  NVar 208;NApp(NVar 210)(NVar 220)]).
Definition motive_term := close guard_motive eq_refl.
Definition AtM x y z b := napps(NClosed motive_term)[x;y;z;b].
Definition atom_handler t := close(guard_atom t)(ltac:(destruct t;reflexivity)).
Definition atom_type t := close(npis O.atom_args
 (AtM(NClosed(O.BC.atom t))(NVar 201)(O.AtomZip t(NVar 201))(O.Test t(NVar 201))))
 (ltac:(destruct t;reflexivity)).
Definition pair_atom_handler t := close(guard_pair_atom t)eq_refl.
Definition pair_atom_type t := close(npis O.pair_atom_args
 (AtM(O.BC.Node(NVar 201)(NVar 202))(NClosed(O.BC.atom t))
   (O.PairAtomZip t(NVar 201)(NVar 202))GT.F))(ltac:(destruct t;reflexivity)).
Definition pair_handler := close guard_pair eq_refl.
Definition pair_type := close(npis(O.pair_args++
 [(209,AtM(NVar 201)(NVar 203)(NVar 205)(NVar 207));
  (210,AtM(NVar 202)(NVar 204)(NVar 206)(NVar 208))])
 (AtM(O.BC.Node(NVar 201)(NVar 202))(O.BC.Node(NVar 203)(NVar 204))
 (O.PairZip(NVar 201)(NVar 202)(NVar 203)(NVar 204)(NVar 205)(NVar 206))
 (O.And(NVar 207)(NVar 208))))eq_refl.
Definition motive_type := close O.predicate eq_refl.
Theorem motive_typed : Typed ε motive_term motive_type.
Proof. RkCheck.certify_with 1024. Qed.
Theorem atom_type_sorted t : Typed ε(atom_type t)(𝓤 7).
Proof. destruct t;RkCheck.certify_with 1024. Qed.
Theorem atom_typed t : Typed ε(atom_handler t)(atom_type t).
Proof.
 destruct t;(eapply(HeadConversionCheck.infer_from_sorted 1024);
 [constructor|apply atom_type_sorted|vm_compute;reflexivity]).
Qed.
Theorem pair_atom_type_sorted t : Typed ε(pair_atom_type t)(𝓤 4).
Proof. destruct t;RkCheck.certify_with 1024. Qed.
Theorem pair_atom_typed t : Typed ε(pair_atom_handler t)(pair_atom_type t).
Proof.
 destruct t;(eapply(HeadConversionCheck.infer_from_sorted 1024);
 [constructor|apply pair_atom_type_sorted|vm_compute;reflexivity]).
Qed.
Theorem pair_type_sorted : Typed ε pair_type(𝓤 5).
Proof. RkCheck.certify_with 1024. Qed.
Theorem pair_typed : Typed ε pair_handler pair_type.
Proof. eapply(HeadConversionCheck.infer_from_sorted 1024);[constructor|apply pair_type_sorted|vm_compute;reflexivity]. Qed.

End ResourceComparisonGuardMethods.
Print Assumptions ResourceComparisonGuardMethods.atom_typed.
Print Assumptions ResourceComparisonGuardMethods.pair_atom_typed.
Print Assumptions ResourceComparisonGuardMethods.pair_typed.
