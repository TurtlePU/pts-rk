(** Bounded variable-output view retaining the numeral code, its value
    and the literal numerical offset relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticArgumentPruning
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticIndexOffset ArithmeticWitnessAssignments.
Module ArithmeticOffsetShiftIndexSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticIndexOffset.ArithmeticIndexOffset.
Definition point T h k d i u b j:=And (Eq u (unary TVar b)) (And (fact T h Natural [b;j]) (offset k d i j)).
Definition result W T k d i u:=exists_block 2 W (point (up 2 T) (Succ (up 2 W)) (up 2 k) (up 2 d) (up 2 i) (up 2 u) (Var 1) (Var 0)).
Lemma point_rename T h k d i u b j f : rename_formula f (point T h k d i u b j)=
  point (rename_term f T) (rename_term f h) (rename_term f k) (rename_term f d) (rename_term f i) (rename_term f u)
    (rename_term f b) (rename_term f j).
Proof. unfold point;cbn [rename_formula];rewrite unary_rename,fact_rename,offset_rename;reflexivity. Qed.
Lemma point_subst T h k d i u b j s : subst_formula s (point T h k d i u b j)=
  point (subst_term s T) (subst_term s h) (subst_term s k) (subst_term s d) (subst_term s i) (subst_term s u)
    (subst_term s b) (subst_term s j).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,offset_subst;reflexivity. Qed.
Lemma result_rename W T k d i u f : rename_formula f (result W T k d i u)=
  result (rename_term f W) (rename_term f T) (rename_term f k) (rename_term f d) (rename_term f i) (rename_term f u).
Proof. unfold result;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;
  cbn [lift_many lift_rename];reflexivity. Qed.
Lemma result_subst W T k d i u s : subst_formula s (result W T k d i u)=
  result (subst_term s W) (subst_term s T) (subst_term s k) (subst_term s d) (subst_term s i) (subst_term s u).
Proof. unfold result;rewrite block_subst,point_subst;cbn [subst_term];rewrite !lifted_up;reflexivity. Qed.
Definition introduce G W T k d i u b j (HE:derives G (Eq u (unary TVar b)))
  (HN:derives G (fact T (Succ W) Natural [b;j])) (HI:derives G (offset k d i j)) : derives G (result W T k d i u).
Proof.
  unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>j|_=>b end)).
  - intros [|[|z]] Hz;try lia;apply reflects;
      first [exact (field_bound G T (Succ W) Natural [b;j] 1 HN)|
        exact (field_bound G T (Succ W) Natural [b;j] 0 HN)].
  - rewrite point_subst;cbn [subst_term];rewrite !assign_up.
    apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
End ArithmeticOffsetShiftIndexSyntax.
Print Assumptions ArithmeticOffsetShiftIndexSyntax.introduce.
