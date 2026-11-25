From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction StructuralCodes ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNormalInversion ArithmeticNormalReductionInvariant ArithmeticBinaryConstructors ArithmeticCheckerProgram.
Module ArithmeticReadbackParallelNormal.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Import StructuralCodes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation normal:=ArithmeticNormalReductionInvariant.normal.
Definition child G q V R m T d n a b (M:derives G (ArithmeticNormalizedFacts.model V R m T d)) (N:derives G (normal T d n (binary (tag q) a b))):derives G (ArithmeticNormalViews.children q T d n a b).
Proof.
 eapply ArithmeticNormalViews.node_children;[exact M|];eapply or_elim;[exact N| |].
 - destruct q;[eapply ArithmeticNormalAtomicView.normal_atomic|apply here|eapply ArithmeticNormalAtomicView.normal_atomic];first [discriminate|apply under;exact M|apply here].
 - destruct q;[apply here|apply false_elim;eapply ArithmeticNormalInversion.atomic_no_lambda;[apply under;exact M|apply here]|apply here].
Defined.
Definition first G q V R m T d n a b (M:derives G (ArithmeticNormalizedFacts.model V R m T d)) (N:derives G (normal T d n (binary (tag q) a b))):derives G (normal T d n a).
Proof. pose proof (and_left _ _ _ (child G q V R m T d n a b M N)) as H;destruct q;[apply or_left|apply or_left|apply or_right];exact H. Defined.
Definition second G q V R m T d n a b (M:derives G (ArithmeticNormalizedFacts.model V R m T d)) (N:derives G (normal T d n (binary (tag q) a b))):derives G (normal T d (next q n) b).
Proof. apply or_left;exact (and_right _ _ _ (child G q V R m T d n a b M N)). Defined.
End ArithmeticReadbackParallelNormal.
Print Assumptions ArithmeticReadbackParallelNormal.child.
