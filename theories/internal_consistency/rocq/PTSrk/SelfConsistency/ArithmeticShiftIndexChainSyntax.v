(** A two-insertion variable view shares its intermediate numerical index.
    All witnesses are bounded by the original syntax-model carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticArgumentPruning
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticIndexBump ArithmeticWitnessAssignments.
Module ArithmeticShiftIndexChainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticIndexBump.ArithmeticIndexBump.
Definition point T h j k i u a b v:=And (Eq u (unary TVar b))
  (And (fact T h Natural [b;v]) (And (bump j i a) (bump k a v))).
Definition result W T j k i u:=exists_block 3 W
  (point (up 3 T) (Succ (up 3 W)) (up 3 j) (up 3 k) (up 3 i) (up 3 u) (Var 2) (Var 1) (Var 0)).
Lemma point_rename T h j k i u a b v f : rename_formula f (point T h j k i u a b v)=
  point (rename_term f T) (rename_term f h) (rename_term f j) (rename_term f k) (rename_term f i)
    (rename_term f u) (rename_term f a) (rename_term f b) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite unary_rename,fact_rename,!bump_rename;reflexivity. Qed.
Lemma point_subst T h j k i u a b v s : subst_formula s (point T h j k i u a b v)=
  point (subst_term s T) (subst_term s h) (subst_term s j) (subst_term s k) (subst_term s i)
    (subst_term s u) (subst_term s a) (subst_term s b) (subst_term s v).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,!bump_subst;reflexivity. Qed.
Lemma result_rename W T j k i u f : rename_formula f (result W T j k i u)=
  result (rename_term f W) (rename_term f T) (rename_term f j) (rename_term f k) (rename_term f i) (rename_term f u).
Proof. unfold result;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;
  cbn [lift_many lift_rename];reflexivity. Qed.
Definition introduce G W T j k i u a b v (HA:derives G (Le a W))
  (HE:derives G (Eq u (unary TVar b))) (HN:derives G (fact T (Succ W) Natural [b;v]))
  (H1:derives G (bump j i a)) (H2:derives G (bump k a v)) : derives G (result W T j k i u).
Proof.
  unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun z=>match z with 0=>v|1=>b|_=>a end)).
  - intros [|[|[|z]]] Hz;try lia;try exact HA;apply reflects;
      first [exact (field_bound G T (Succ W) Natural [b;v] 1 HN)|
        exact (field_bound G T (Succ W) Natural [b;v] 0 HN)].
  - rewrite point_subst;cbn [subst_term];rewrite !assign_up.
    apply and_intro;[exact HE|apply and_intro;[exact HN|apply and_intro;assumption]].
Defined.
End ArithmeticShiftIndexChainSyntax.
Print Assumptions ArithmeticShiftIndexChainSyntax.introduce.
