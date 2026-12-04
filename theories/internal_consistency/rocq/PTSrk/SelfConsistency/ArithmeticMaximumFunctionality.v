(** Functionality of the ORIGINAL Maximum clauses inside EA, including
    their overlapping equality case. No host arithmetic fact is used as a rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticGroundHornSyntax ArithmeticHornCases ArithmeticClauseArguments ArithmeticHornProofs.
Module ArithmeticMaximumFunctionality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticHornProofs.ArithmeticHornProofs.
Definition view x y z:=And (Le x z) (And (Le y z) (Or (Eq z x) (Eq z y))).
Lemma view_rename x y z f : rename_formula f (view x y z)=
  view (rename_term f x) (rename_term f y) (rename_term f z).
Proof. reflexivity. Qed.
Definition clause (right:bool):=if right then maximum_right else maximum_left.
Definition output (right:bool):=if right then Var 1 else Var 0.
Definition arguments right:=[Var 0;Var 1;output right].
Lemma head_exact right : head (clause right)=invoke Maximum (arguments right).
Proof. destruct right;reflexivity. Qed.
Lemma local_size right : local_count (clause right)=2.
Proof. destruct right;reflexivity. Qed.
Definition branch_view G right W T n x y z :
  branch (clause right) G W T n (invoke Maximum [x;y;z]) (view x y z).
Proof.
  unfold branch;rewrite local_size;unfold raise;rewrite view_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause right) T n Maximum (arguments right) [x;y;z] 0 (head_exact right) (here _ _)) as HX;
    pose proof (argument C (clause right) T n Maximum (arguments right) [x;y;z] 1 (head_exact right) (here _ _)) as HY;
    pose proof (argument C (clause right) T n Maximum (arguments right) [x;y;z] 2 (head_exact right) (here _ _)) as HZ;
    pose proof (tests C (clause right) T n (invoke Maximum [x;y;z]) (here _ _)) as Htests;
    assert (HG:derives C (if right then Le (Var 0) (Var 1) else Le (Var 1) (Var 0)))
      by (destruct right;eapply and_left;exact Htests)
  end.
  cbn [arguments nth] in HX,HY,HZ;rewrite local_size in HX,HY,HZ.
  apply and_intro.
  - eapply right_equality;[exact HZ|eapply left_equality;[exact HX|]].
    destruct right;[exact HG|apply reflexive].
  - apply and_intro.
    + eapply right_equality;[exact HZ|eapply left_equality;[exact HY|]].
      destruct right;[apply reflexive|exact HG].
    + destruct right;[apply or_right|apply or_left];eapply transitivity;
        [apply symmetry;exact HZ|exact HY|apply symmetry;exact HZ|exact HX].
Defined.
Definition maximum_view G W T n x y z (HL:derives G (model W T n))
  (HF:derives G (fact T n Maximum [x;y;z])) : derives G (view x y z).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  split;[exact (branch_view G false W T n x y z)|].
  split;[exact (branch_view G true W T n x y z)|exact tt].
Defined.
Definition antisymmetric G x y (HX:derives G (Le x y)) (HY:derives G (Le y x)) : derives G (Eq x y).
Proof.
  eapply or_elim;[apply discrete;exact HX|apply here|].
  apply false_elim;eapply imp_elim;[apply successor_impossible|].
  eapply transitive;[apply here|apply under;exact HY].
Defined.
Definition least G x y z w (HZ:derives G (view x y z)) (HX:derives G (Le x w))
  (HY:derives G (Le y w)) : derives G (Le z w).
Proof.
  eapply or_elim;[eapply and_right;eapply and_right;exact HZ| |];
    eapply left_equality;[apply symmetry;apply here|apply under;exact HX|
                         apply symmetry;apply here|apply under;exact HY].
Defined.
Definition maximum_unique G W T n x y z w (HL:derives G (model W T n))
  (HF:derives G (fact T n Maximum [x;y;z])) (HK:derives G (fact T n Maximum [x;y;w])) :
  derives G (Eq z w).
Proof.
  pose proof (maximum_view G W T n x y z HL HF) as HZ.
  pose proof (maximum_view G W T n x y w HL HK) as HW.
  apply antisymmetric.
  - eapply least;[exact HZ|eapply and_left;exact HW|eapply and_left;eapply and_right;exact HW].
  - eapply least;[exact HW|eapply and_left;exact HZ|eapply and_left;eapply and_right;exact HZ].
Defined.
End ArithmeticMaximumFunctionality.
Print Assumptions ArithmeticMaximumFunctionality.maximum_view.
Print Assumptions ArithmeticMaximumFunctionality.maximum_unique.
