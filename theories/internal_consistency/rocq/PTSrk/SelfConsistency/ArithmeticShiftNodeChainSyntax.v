(** Bounded views of two consecutive insertions at an annotated binary node. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
  ArithmeticWitnessAssignments.
Module ArithmeticShiftNodeChainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition point q T n j k a b u x y z w:=And (Eq u (binary (tag q) z w))
  (And (fact T n Shift [j;a;x]) (And (fact T n Shift [next q j;b;y])
    (And (fact T n Shift [k;x;z]) (fact T n Shift [next q k;y;w])))).
Definition result q W T j k a b u:=exists_block 4 W
  (point q (up 4 T) (Succ (up 4 W)) (up 4 j) (up 4 k) (up 4 a) (up 4 b) (up 4 u)
    (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_rename q T n j k a b u x y z w f : rename_formula f (point q T n j k a b u x y z w)=
  point q (rename_term f T) (rename_term f n) (rename_term f j) (rename_term f k)
    (rename_term f a) (rename_term f b) (rename_term f u) (rename_term f x) (rename_term f y)
    (rename_term f z) (rename_term f w).
Proof. unfold point;cbn [rename_formula];rewrite binary_rename,!fact_rename;cbn [map];rewrite !next_rename;reflexivity. Qed.
Lemma point_subst q T n j k a b u x y z w s : subst_formula s (point q T n j k a b u x y z w)=
  point q (subst_term s T) (subst_term s n) (subst_term s j) (subst_term s k)
    (subst_term s a) (subst_term s b) (subst_term s u) (subst_term s x) (subst_term s y)
    (subst_term s z) (subst_term s w).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;destruct q;reflexivity. Qed.
Lemma result_rename q W T j k a b u f : rename_formula f (result q W T j k a b u)=
  result q (rename_term f W) (rename_term f T) (rename_term f j) (rename_term f k)
    (rename_term f a) (rename_term f b) (rename_term f u).
Proof. unfold result;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;
  cbn [lift_many lift_rename];reflexivity. Qed.
Definition introduce G q W T j k a b u x y z w (HE:derives G (Eq u (binary (tag q) z w)))
  (H1:derives G (fact T (Succ W) Shift [j;a;x])) (H2:derives G (fact T (Succ W) Shift [next q j;b;y]))
  (H3:derives G (fact T (Succ W) Shift [k;x;z])) (H4:derives G (fact T (Succ W) Shift [next q k;y;w])) :
  derives G (result q W T j k a b u).
Proof.
  unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun h=>match h with 0=>w|1=>z|2=>y|_=>x end)).
  - intros [|[|[|[|h]]]] Hh;try lia;apply reflects;
      first [exact (field_bound G T (Succ W) Shift [next q k;y;w] 2 H4)|
        exact (field_bound G T (Succ W) Shift [k;x;z] 2 H3)|
        exact (field_bound G T (Succ W) Shift [next q j;b;y] 2 H2)|
        exact (field_bound G T (Succ W) Shift [j;a;x] 2 H1)].
  - rewrite point_subst;cbn [subst_term];rewrite !assign_up.
    apply and_intro;[exact HE|apply and_intro;[exact H1|apply and_intro;[exact H2|apply and_intro;assumption]]].
Defined.
End ArithmeticShiftNodeChainSyntax.
Print Assumptions ArithmeticShiftNodeChainSyntax.introduce.
