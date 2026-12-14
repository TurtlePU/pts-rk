(** Actual two-premise validity rules. Boolean canonicality is CONSTRUCTED
    from independent raw Gen4; naked Church booleans are never assumed
    canonical. Can2 is necessary for implication motives of exact rank 2. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  GuardedTables InternalComparisonFolds LowValidityRankPilot BranchingCarrier.
Import ListNotations.
Module BranchingCarrierValidity.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module GT := GuardedTables.GuardedTables.
Module F := InternalComparisonFolds.InternalComparisonFolds.
Module L := LowValidityRankPilot.LowValidityRankPilot.
Definition B := NClosed GT.boolean.
Definition Can b := GT.Can 2 b.
Definition And b c := napps(NClosed F.conjunction)[b;c].
Definition Holds b := BC.Holds b.
Definition bool_args := [(20,B);(21,Can(NVar 20));(22,B);(23,Can(NVar 22))].
Definition can_fields := [(40,nArrow B(NSort 2));
  (41,NApp(NVar 40)GT.T);(42,NApp(NVar 40)GT.F)].
Definition and_guard_type := close(npis bool_args(Can(And(NVar 20)(NVar 22))))eq_refl.
Definition and_guard := close(nlams(bool_args++can_fields)
  (GT.cases2(fun x y=>NApp(NVar 40)(And x y))
    (NVar 41)(NVar 42)(NVar 42)(NVar 42)
    (NVar 20)(NVar 21)(NVar 22)(NVar 23)))eq_refl.
Theorem and_guard_type_sorted : Typed ε and_guard_type(𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem and_guard_typed : Typed ε and_guard and_guard_type.
Proof. RkCheck.certify_with 512. Qed.

Definition intro_relation x y := nArrow(Holds x)(nArrow(Holds y)(Holds(And x y))).
Definition intro_case b c := nlams[(60,Holds(NClosed(GT.point b)));
  (61,Holds(NClosed(GT.point c)))](NVar(if b then 61 else 60)).
Definition intro_type := close(npis bool_args(intro_relation(NVar 20)(NVar 22)))eq_refl.
Definition intro := close(nlams bool_args
  (GT.cases2 intro_relation (intro_case true true)(intro_case true false)
    (intro_case false true)(intro_case false false)
    (NVar 20)(NVar 21)(NVar 22)(NVar 23)))eq_refl.
Theorem intro_type_sorted : Typed ε intro_type(𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem intro_typed : Typed ε intro intro_type.
Proof. RkCheck.certify_with 512. Qed.

Definition elim_relation (left:bool) x y := nArrow(Holds(And x y))(Holds(if left then x else y)).
Definition elim_case (left b c:bool) := NLam 60(Holds(And(NClosed(GT.point b))(NClosed(GT.point c))))
  (if (if left then b else c) then NClosed top_proof else NVar 60).
Definition elim_type left := close(npis bool_args(elim_relation left(NVar 20)(NVar 22)))
  (ltac:(destruct left;reflexivity)).
Definition elim left := close(nlams bool_args
  (GT.cases2(elim_relation left)(elim_case left true true)(elim_case left true false)
    (elim_case left false true)(elim_case left false false)
    (NVar 20)(NVar 21)(NVar 22)(NVar 23))) (ltac:(destruct left;reflexivity)).
Theorem elim_type_sorted left : Typed ε (elim_type left)(𝓤 4).
Proof. destruct left;RkCheck.certify_with 512. Qed.
Theorem elim_typed left : Typed ε (elim left)(elim_type left).
Proof. destruct left;RkCheck.certify_with 512. Qed.

(** The raw-generation motive contains only the padded low Boolean guard.
    Gen4 itself stays outside the motive, and no checker answer is supplied. *)
Definition guarded x := nArrow(NClosed L.unit3)(Can(BC.Check x)).
Definition guard_motive := NLam 201 BC.C(guarded(NVar 201)).
Definition guard_atom t := NLam 210(NClosed L.unit3)
  (NClosed(GT.canonical 2(BC.leaf_accept t))).
Definition guard_pair := nlams[(201,BC.C);(202,BC.C);
  (206,guarded(NVar 201));(207,guarded(NVar 202));(210,NClosed L.unit3)]
  (napps(NClosed and_guard)[BC.Check(NVar 201);NApp(NVar 206)(NVar 210);
    BC.Check(NVar 202);NApp(NVar 207)(NVar 210)]).
Definition checker_guard_type := close(npis[(0,BC.C);(1,BC.G(NVar 0))]
  (Can(BC.Check(NVar 0))))eq_refl.
Definition checker_guard := close(nlams[(0,BC.C);(1,BC.G(NVar 0))]
  (NApp(napps(NVar 1)([guard_motive]++
    map guard_atom InternalCarrier.InternalCarrier.tags++[guard_pair]))(NClosed L.star3)))eq_refl.
Theorem checker_guard_type_sorted : Typed ε checker_guard_type(𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem checker_guard_typed : Typed ε checker_guard checker_guard_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition raw_args := [(0,BC.C);(1,BC.C);(2,BC.G(NVar 0));(3,BC.G(NVar 1))].
Definition observed_args := [BC.Check(NVar 0);
  napps(NClosed checker_guard)[NVar 0;NVar 2];BC.Check(NVar 1);
  napps(NClosed checker_guard)[NVar 1;NVar 3]].
Definition valid_intro_type := close(npis raw_args
  (nArrow(BC.Valid(NVar 0))(nArrow(BC.Valid(NVar 1))
    (BC.Valid(BC.Node(NVar 0)(NVar 1))))))eq_refl.
Definition valid_intro := close(nlams raw_args(napps(NClosed intro)observed_args))eq_refl.
Theorem valid_intro_type_sorted : Typed ε valid_intro_type(𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem valid_intro_typed : Typed ε valid_intro valid_intro_type.
Proof. RkCheck.certify_with 1024. Qed.
Definition valid_elim_type (left:bool) := close(npis raw_args
  (nArrow(BC.Valid(BC.Node(NVar 0)(NVar 1)))(BC.Valid(NVar(if left then 0 else 1)))))
  (ltac:(destruct left;reflexivity)).
Definition valid_elim left := close(nlams raw_args(napps(NClosed(elim left))observed_args))
  (ltac:(destruct left;reflexivity)).
Theorem valid_elim_type_sorted left : Typed ε (valid_elim_type left)(𝓤 7).
Proof. destruct left;RkCheck.certify_with 1024. Qed.
Theorem valid_elim_typed left : Typed ε (valid_elim left)(valid_elim_type left).
Proof. destruct left;RkCheck.certify_with 1024. Qed.
End BranchingCarrierValidity.
Print Assumptions BranchingCarrierValidity.and_guard_typed.
Print Assumptions BranchingCarrierValidity.intro_typed.
Print Assumptions BranchingCarrierValidity.elim_typed.
Print Assumptions BranchingCarrierValidity.checker_guard_typed.
Print Assumptions BranchingCarrierValidity.valid_intro_typed.
Print Assumptions BranchingCarrierValidity.valid_elim_typed.
