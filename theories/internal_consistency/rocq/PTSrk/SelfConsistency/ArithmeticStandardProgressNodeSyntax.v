(** One zero-head node interface and shared child selectors for all annotated constructors. Literal Standard/normal/view certificates supply the inputs; exact count decrement and guard actions are proved. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgressBounds ArithmeticStandardProgressSyntax ArithmeticStandardViews ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticStandardCongruenceSyntax ArithmeticNormalStepProgram ArithmeticStandardExtensionBudget ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.
Module ArithmeticStandardProgressNodeSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition inputs q B N H S n t e x y a b h i j:=And (ArithmeticStandardProgram.fact B S n t e (binary (tag q) x y)) (And (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;binary (tag q) x y]) (And (ArithmeticStandardViews.point q B S B H n t e x y a b h i j) (And (Eq h Zero) (Eq t (binary (tag q) a b))))).
Definition standard G q B N H S n t e x y a b h i j (HI:derives G (inputs q B N H S n t e x y a b h i j)) : derives G (ArithmeticStandardProgram.fact B S n t e (binary (tag q) x y)).
Proof. eapply and_left;exact HI. Defined.
Definition normal_target G q B N H S n t e x y a b h i j (HI:derives G (inputs q B N H S n t e x y a b h i j)) : derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;binary (tag q) x y]).
Proof. eapply and_left;eapply and_right;exact HI. Defined.
Definition view G q B N H S n t e x y a b h i j (HI:derives G (inputs q B N H S n t e x y a b h i j)) : derives G (ArithmeticStandardViews.point q B S B H n t e x y a b h i j).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HI. Defined.
Definition zero_head G q B N H S n t e x y a b h i j (HI:derives G (inputs q B N H S n t e x y a b h i j)) : derives G (Eq h Zero).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Definition start_equal G q B N H S n t e x y a b h i j (HI:derives G (inputs q B N H S n t e x y a b h i j)) : derives G (Eq t (binary (tag q) a b)).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Lemma inputs_bounded q B N H S n t e x y a b h i j : bounded (inputs q B N H S n t e x y a b h i j).
Proof. unfold inputs;apply bounded_and;[apply ArithmeticStandardProgram.fact_bounded|];apply bounded_and;[apply ArithmeticNormalizedFacts.fact_bounded|];apply bounded_and;[apply ArithmeticStandardViews.point_bounded|];apply bounded_and;[apply bounded_eq|];apply bounded_eq. Qed.
Lemma inputs_rename q B N H S n t e x y a b h i j f : rename_formula f (inputs q B N H S n t e x y a b h i j)=inputs q (rename_term f B) (rename_term f N) (rename_term f H) (rename_term f S) (rename_term f n) (rename_term f t) (rename_term f e) (rename_term f x) (rename_term f y) (rename_term f a) (rename_term f b) (rename_term f h) (rename_term f i) (rename_term f j).
Proof. unfold inputs;cbn [rename_formula rename_term];rewrite ArithmeticStandardProgram.fact_rename,ArithmeticNormalizedFacts.fact_rename,ArithmeticStandardViews.point_rename;cbn [map rename_term];rewrite !binary_rename;reflexivity. Qed.
Lemma inputs_subst q B N H S n t e x y a b h i j f : subst_formula f (inputs q B N H S n t e x y a b h i j)=inputs q (subst_term f B) (subst_term f N) (subst_term f H) (subst_term f S) (subst_term f n) (subst_term f t) (subst_term f e) (subst_term f x) (subst_term f y) (subst_term f a) (subst_term f b) (subst_term f h) (subst_term f i) (subst_term f j).
Proof. unfold inputs;cbn [subst_formula subst_term];unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticStandardProgram.fact_subst,ArithmeticCheckerFacts.fact_subst,ArithmeticStandardViews.point_subst;cbn [map subst_term];rewrite !ArithmeticStandardViews.binary_substitution;reflexivity. Qed.
Definition count G q B N H S n t e x y a b h i j (HI:derives G (inputs q B N H S n t e x y a b h i j)) : derives G (Eq e (Add h (Add i j))).
Proof. eapply and_left;exact (view G q B N H S n t e x y a b h i j HI). Defined.
Definition first G q B N H S n t e x y a b h i j (HI:derives G (inputs q B N H S n t e x y a b h i j)) : derives G (ArithmeticStandardProgram.fact B S n a i x).
Proof. eapply and_left;eapply and_right;exact (view G q B N H S n t e x y a b h i j HI). Defined.
Definition second G q B N H S n t e x y a b h i j (HI:derives G (inputs q B N H S n t e x y a b h i j)) : derives G (ArithmeticStandardProgram.fact B S (next q n) b j y).
Proof. eapply and_left;eapply and_right;eapply and_right;exact (view G q B N H S n t e x y a b h i j HI). Defined.
Definition prefix G q B N H S n t e x y a b h i j (HI:derives G (inputs q B N H S n t e x y a b h i j)) : derives G (ArithmeticHeadPathProgram.fact B H n t h (binary (tag q) a b)).
Proof. eapply and_right;eapply and_right;eapply and_right;exact (view G q B N H S n t e x y a b h i j HI). Defined.

Definition guard q (side:bool) B N Q n a:=if side
 then ArithmeticNormalStepProgram.left_guard q (ArithmeticStandardProgressBounds.limit B) Q a
 else ArithmeticNormalizedFacts.fact N (Succ B) (ArithmeticReadbackImageSyntax.normal_op (ArithmeticReadbackNodeCases.first_normal q)) [n;a].
Lemma guard_bounded q side B N Q n a : bounded (guard q side B N Q n a).
Proof. destruct side;[apply ArithmeticNormalStepProgram.left_guard_bounded|apply ArithmeticNormalizedFacts.fact_bounded]. Qed.
Lemma guard_rename q side B N Q n a f : rename_formula f (guard q side B N Q n a)=guard q side (rename_term f B) (rename_term f N) (rename_term f Q) (rename_term f n) (rename_term f a).
Proof. destruct side;unfold guard;[rewrite ArithmeticNormalStepProgram.left_guard_rename,ArithmeticStandardProgressBounds.limit_rename|rewrite ArithmeticNormalizedFacts.fact_rename];reflexivity. Qed.
Definition decrement G side e h i j k (HE:derives G (Eq e (Add h (Add i j)))) (HH:derives G (Eq h Zero))
 (HC:derives G (Eq (ArithmeticStandardCongruenceSyntax.child_count side i j) (Succ k))) :
 derives G (Eq e (Succ (ArithmeticStandardCongruenceSyntax.count side Zero i j k))).
Proof.
 eapply transitivity;[exact HE|];destruct side.
 - eapply transitivity;[apply addition;[exact HH|apply addition;[exact HC|apply eq_reflexivity]]|apply ArithmeticStandardExtensionBudget.left_successor].
 - eapply transitivity;[apply addition;[exact HH|apply addition;[apply eq_reflexivity|exact HC]]|apply ArithmeticStandardExtensionBudget.right_successor].
Defined.
Definition recursive q side B D Q n a b i j x y:=ArithmeticStandardProgressSyntax.positive B D Q
 (ArithmeticStandardCongruenceSyntax.child_context q side n) (ArithmeticStandardCongruenceSyntax.child side a b)
 (ArithmeticStandardCongruenceSyntax.child_count side i j) (ArithmeticStandardCongruenceSyntax.child side x y).
Lemma recursive_rename q side B D Q n a b i j x y f : rename_formula f (recursive q side B D Q n a b i j x y)=
 recursive q side (rename_term f B) (rename_term f D) (rename_term f Q) (rename_term f n) (rename_term f a) (rename_term f b) (rename_term f i) (rename_term f j) (rename_term f x) (rename_term f y).
Proof. unfold recursive;rewrite ArithmeticStandardProgressSyntax.positive_rename,ArithmeticStandardCongruenceSyntax.child_context_rename,!ArithmeticStandardCongruenceSyntax.child_rename,?ArithmeticStandardCongruenceSyntax.child_count_rename;reflexivity. Qed.

End ArithmeticStandardProgressNodeSyntax.
