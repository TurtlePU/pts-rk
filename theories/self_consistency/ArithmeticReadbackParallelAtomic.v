From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion StructuralCodes ArithmeticCallBounds ArithmeticNormalHistorySyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedShiftLambda ArithmeticParallelPassNormal ArithmeticWorkerBodyParallelProgram ArithmeticReadbackParallelLeaves.
Module ArithmeticReadbackParallelAtomic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld.ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion.ArithmeticReadbackParallelCriterion.
Local Abbreviation leaf:=ArithmeticReadbackParallelLeaves.leaf.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Definition head_by_equality G t u (E:derives G (Eq t u)) (N:derives G (Not (lambda u))):derives G (Not(lambda t)).
Proof. apply imp_intro;eapply imp_elim;[apply under;exact N|eapply ArithmeticTypedShiftLambda.shape_equal;[apply under;exact E|apply here]]. Defined.
Definition leaf_head G variable a:derives G (Not (lambda (leaf variable a))).
Proof. destruct variable;[exact (ArithmeticParallelPassNormal.rigid_neutral G ArithmeticWorkerBodyParallelProgram.VariableHead a Zero)|exact (ArithmeticParallelPassNormal.rigid_neutral G ArithmeticWorkerBodyParallelProgram.SortHead a Zero)]. Defined.
Definition leaf_result G p n variable a y L (F:settings G p) (T:derives G (history p n (leaf variable a) y L)):derives G (result p false n (leaf variable a) y L).
Proof.
 apply and_intro.
 - apply imp_intro,under;eapply (ArithmeticReadbackParallelLeaves.digit _ (world p) n variable a y (p 10) L Zero y);[exact (frame _ _ F)|exact T|apply zero|eapply ArithmeticNormalHistorySyntax.initial;exact T].
 - apply head_intro;intros K f m i z I D;pose proof (m _ T) as tt0;rewrite history_rename,ArithmeticReadbackParallelLeaves.leaf_rename in tt0.
   eapply head_by_equality;[eapply (ArithmeticReadbackParallelLeaves.digit _ (world (ren f p)) _ variable _ _ _ _ i z);[exact (frame _ _ (lift _ _ _ _ m F))|exact tt0|exact I|exact D]|apply leaf_head].
Defined.
Definition leaf_row G p n variable a (F:settings G p):derives G (row p false n (leaf variable a) (leaf variable a)).
Proof. apply build;intros K f m y L T;rewrite ArithmeticReadbackParallelLeaves.leaf_rename in T|-*;exact (leaf_result _ _ _ _ _ _ _ (lift _ _ _ _ m F) T). Defined.
Definition promote G p n t u (A:derives G (row p false n t u)):derives G (row p true n t u).
Proof. apply build;intros K f m y L T;pose proof (m _ A) as aa;rewrite row_rename in aa;apply and_intro;[eapply and_left;eapply use;[exact aa|exact T]|apply eq_reflexivity]. Defined.
Definition retarget G p b n k t v u y (E:derives G (Eq n k)) (D:derives G (Eq t v)) (U:derives G (Eq u y)) (H:derives G (row p b n t u)):derives G (row p b k v y).
Proof.
 assert (N:derives G (row p b k t u)).
 { pose proof (eq_subst G n k (row (ren S p) b (Var 0) (shift_term t) (shift_term u))) as a;unfold inst in a;rewrite !row_subst,!instantiate_shift_term,(row_ext _ p _ _ _ _ (fun j=>instantiate_shift_term n (p j))),(row_ext _ p _ _ _ _ (fun j=>instantiate_shift_term k (p j))) in a;exact (a E H). }
 assert (V:derives G (row p b k v u)).
 { pose proof (eq_subst G t v (row (ren S p) b (shift_term k) (Var 0) (shift_term u))) as a;unfold inst in a;rewrite !row_subst,!instantiate_shift_term,(row_ext _ p _ _ _ _ (fun j=>instantiate_shift_term t (p j))),(row_ext _ p _ _ _ _ (fun j=>instantiate_shift_term v (p j))) in a;exact (a D N). }
 pose proof (eq_subst G u y (row (ren S p) b (shift_term k) (shift_term v) (Var 0))) as a;unfold inst in a;rewrite !row_subst,!instantiate_shift_term,(row_ext _ p _ _ _ _ (fun j=>instantiate_shift_term u (p j))),(row_ext _ p _ _ _ _ (fun j=>instantiate_shift_term y (p j))) in a;exact (a U V).
Defined.
End ArithmeticReadbackParallelAtomic.
Print Assumptions ArithmeticReadbackParallelAtomic.leaf_row.
