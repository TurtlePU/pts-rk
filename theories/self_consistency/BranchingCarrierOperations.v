(** Fixed branching diagrams on the NEW carrier. All children are explicit;
    this does not assume a code-valued destructor or generic comparison. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import GuardedTables BranchingCarrier
  BranchingCarrierValidity.
Import ListNotations.
Module BranchingCarrierOperations.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module V := BranchingCarrierValidity.BranchingCarrierValidity.
Module GT := GuardedTables.GuardedTables.
Definition Guard a ga b gb := napps(NClosed V.and_guard)[a;ga;b;gb].
Definition Intro a ga b gb ha hb := napps(NClosed V.intro)[a;ga;b;gb;ha;hb].
Definition Elim left a ga b gb h := napps(NClosed(V.elim left))[a;ga;b;gb;h].
Definition bool3 := [(0,V.B);(1,V.B);(2,V.B);
  (3,V.Can(NVar 0));(4,V.Can(NVar 1));(5,V.Can(NVar 2))].
Definition AB := V.And(NVar 0)(NVar 1).
Definition BCdata := V.And(NVar 1)(NVar 2).
Definition guardAB := Guard(NVar 0)(NVar 3)(NVar 1)(NVar 4).
Definition guardBC := Guard(NVar 1)(NVar 4)(NVar 2)(NVar 5).
Definition left_truth := V.Holds(V.And AB(NVar 2)).
Definition right_truth := V.Holds(V.And(NVar 0)BCdata).
Definition assoc_forward_type := close(npis bool3(nArrow left_truth right_truth))eq_refl.
Definition assoc_forward := close(nlams(bool3++[(6,left_truth)])
  (NApp(NLam 7(V.Holds AB)
    (Intro(NVar 0)(NVar 3)BCdata guardBC
      (Elim true(NVar 0)(NVar 3)(NVar 1)(NVar 4)(NVar 7))
      (Intro(NVar 1)(NVar 4)(NVar 2)(NVar 5)
        (Elim false(NVar 0)(NVar 3)(NVar 1)(NVar 4)(NVar 7))
        (Elim false AB guardAB(NVar 2)(NVar 5)(NVar 6)))))
    (Elim true AB guardAB(NVar 2)(NVar 5)(NVar 6))))eq_refl.
Definition assoc_inverse_type := close(npis bool3(nArrow right_truth left_truth))eq_refl.
Definition assoc_inverse := close(nlams(bool3++[(6,right_truth)])
  (NApp(NLam 7(V.Holds BCdata)
    (Intro AB guardAB(NVar 2)(NVar 5)
      (Intro(NVar 0)(NVar 3)(NVar 1)(NVar 4)
        (Elim true(NVar 0)(NVar 3)BCdata guardBC(NVar 6))
        (Elim true(NVar 1)(NVar 4)(NVar 2)(NVar 5)(NVar 7)))
      (Elim false(NVar 1)(NVar 4)(NVar 2)(NVar 5)(NVar 7))))
    (Elim false(NVar 0)(NVar 3)BCdata guardBC(NVar 6))))eq_refl.
Theorem assoc_forward_type_sorted : Typed ε assoc_forward_type(𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Theorem assoc_forward_typed : Typed ε assoc_forward assoc_forward_type.
Proof. RkCheck.certify_with 1024. Qed.
Theorem assoc_inverse_type_sorted : Typed ε assoc_inverse_type(𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Theorem assoc_inverse_typed : Typed ε assoc_inverse assoc_inverse_type.
Proof. RkCheck.certify_with 1024. Qed.

(** Units concern literal truth observation, not eta equality of booleans. *)
Definition unit_at (left:bool) x := V.Holds(if left then V.And GT.T x else V.And x GT.T).
Definition unit_type (left inverse:bool) := close(npis[(0,V.B)]
  (if inverse then nArrow(unit_at left(NVar 0))(V.Holds(NVar 0))
    else nArrow(V.Holds(NVar 0))(unit_at left(NVar 0))))
  (ltac:(destruct left,inverse;reflexivity)).
Definition unit_map (left inverse:bool) := close(nlams[(0,V.B);
  (1,if inverse then unit_at left(NVar 0) else V.Holds(NVar 0))](NVar 1))
  (ltac:(destruct left,inverse;reflexivity)).
Theorem unit_type_sorted left inverse : Typed ε (unit_type left inverse)(𝓤 2).
Proof. destruct left,inverse;RkCheck.certify_with 512. Qed.
Theorem unit_map_typed left inverse : Typed ε (unit_map left inverse)(unit_type left inverse).
Proof. destruct left,inverse;RkCheck.certify_with 512. Qed.

Definition raw3 := [(0,BC.C);(1,BC.C);(2,BC.C);
  (3,BC.G(NVar 0));(4,BC.G(NVar 1));(5,BC.G(NVar 2))].
Definition observed3 := [BC.Check(NVar 0);BC.Check(NVar 1);BC.Check(NVar 2);
  napps(NClosed V.checker_guard)[NVar 0;NVar 3];
  napps(NClosed V.checker_guard)[NVar 1;NVar 4];
  napps(NClosed V.checker_guard)[NVar 2;NVar 5]].
Definition left_code := BC.Node(BC.Node(NVar 0)(NVar 1))(NVar 2).
Definition right_code := BC.Node(NVar 0)(BC.Node(NVar 1)(NVar 2)).
Definition reassociation_type (inverse:bool) := close(npis raw3
  (if inverse then nArrow(BC.Valid right_code)(BC.Valid left_code)
    else nArrow(BC.Valid left_code)(BC.Valid right_code)))
  (ltac:(destruct inverse;reflexivity)).
Definition reassociation (inverse:bool) := close(nlams raw3
  (napps(NClosed(if inverse then assoc_inverse else assoc_forward))observed3))
  (ltac:(destruct inverse;reflexivity)).
Theorem reassociation_type_sorted inverse : Typed ε (reassociation_type inverse)(𝓤 7).
Proof. destruct inverse;RkCheck.certify_with 1024. Qed.
Theorem reassociation_typed inverse : Typed ε (reassociation inverse)(reassociation_type inverse).
Proof. destruct inverse;RkCheck.certify_with 1024. Qed.

(** Re-entry uses an actually constructed Gen4(Node x y) as a new child
    guard of the SAME two-premise validity program. *)
Definition joined_guard := napps(NClosed BC.gen_pair)[NVar 0;NVar 1;NVar 3;NVar 4].
Definition reentry_args := raw3++[(6,BC.Valid(NVar 0));(7,BC.Valid(NVar 1));(8,BC.Valid(NVar 2))].
Definition reentry_type := close(npis reentry_args(BC.Valid left_code))eq_refl.
Definition reentry := close(nlams reentry_args
  (napps(NClosed V.valid_intro)[BC.Node(NVar 0)(NVar 1);NVar 2;joined_guard;NVar 5;
    napps(NClosed V.valid_intro)[NVar 0;NVar 1;NVar 3;NVar 4;NVar 6;NVar 7];NVar 8]))eq_refl.
Theorem reentry_type_sorted : Typed ε reentry_type(𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem reentry_typed : Typed ε reentry reentry_type.
Proof. RkCheck.certify_with 1024. Qed.
End BranchingCarrierOperations.
Print Assumptions BranchingCarrierOperations.assoc_forward_typed.
Print Assumptions BranchingCarrierOperations.assoc_inverse_typed.
Print Assumptions BranchingCarrierOperations.unit_map_typed.
Print Assumptions BranchingCarrierOperations.reassociation_typed.
Print Assumptions BranchingCarrierOperations.reentry_typed.
