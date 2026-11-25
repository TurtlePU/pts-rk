(** Synchronize three actual greedy observations in independent models.
    A rigid application needs only non-lambda of the computed function.
    Products and annotated lambdas need no additional premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedShiftLambda ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeView ArithmeticParallelPassFunctionality ArithmeticParallelPassEffect.
Module ArithmeticReadbackParallelNode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Definition rigid mode t:=match mode with AppNode=>Not (ArithmeticTypedEnvironmentSyntax.lambda t)|_=>Eq Zero Zero end.
Lemma rigid_rename mode t f:rename_formula f (rigid mode t)=rigid mode (rename_term f t).
Proof. destruct mode;cbn [rigid Not rename_formula];try rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename;reflexivity. Qed.
Definition retarget G p n a b x (H:derives G (Eq a b)) (D:derives G (actual p n a x)):derives G (actual p n b x).
Proof. eapply ArithmeticFactTransport.transport;[|exact D];split;[apply eq_reflexivity|split;[exact H|split;[apply eq_reflexivity|exact tt]]]. Defined.
Definition visible G p mode x y X Y t (R:derives G (rigid mode X)) (EX:derives G (Eq x X)) (EY:derives G (Eq y Y))
 (P:derives G (match mode with AppNode=>effect p x y t|_=>Eq t (binary (tag mode) x y) end)):derives G (Eq t (binary (tag mode) X Y)).
Proof.
 destruct mode;[eapply transitivity;[exact P|apply binary_equal;assumption]|eapply transitivity;[exact P|apply binary_equal;assumption]|].
 eapply or_elim;[exact P| |].
 - eapply transitivity;[eapply and_right;apply here|apply binary_equal;apply under;assumption].
 - apply false_elim;eapply imp_elim;[apply under;exact R|eapply ArithmeticTypedShiftLambda.shape_equal;[apply under;exact EX|eapply ArithmeticParallelPassEffect.lambda_beta;apply here]].
Defined.
Theorem synchronize G p q r mode n t f u z F U (M:derives G (frame p)) (L:derives G (frame q)) (N:derives G (frame r))
 (V:derives G (Eq t (binary (tag mode) f u))) (P:derives G (actual p n t z)) (Q:derives G (actual q n f F)) (S0:derives G (actual r (next mode n) u U)) (B:derives G (rigid mode F)):derives G (Eq z (binary (tag mode) F U)).
Proof.
 pose proof (ArithmeticParallelPassNodeView.node G p mode n f u z M (or_right _ _ _ (retarget G p n t _ z V P))) as Z.
 eapply (eliminate 2 (radius p));[|exact Z];unfold raise;cbn [rename_formula];rewrite binary_rename.
 pose (h:=fun i=>2+i);pose proof (push 2 (radius p) G _ M) as m;unfold raise in m;rewrite frame_rename in m.
 pose proof (push 2 (radius p) G _ L) as l;unfold raise in l;rewrite frame_rename in l.
 pose proof (push 2 (radius p) G _ N) as k;unfold raise in k;rewrite frame_rename in k.
 pose proof (push 2 (radius p) G _ Q) as o;unfold raise in o;rewrite actual_rename in o.
 pose proof (push 2 (radius p) G _ S0) as s;unfold raise in s;rewrite actual_rename,next_rename in s.
 pose proof (push 2 (radius p) G _ B) as b;unfold raise in b;rewrite rigid_rename in b.
 match goal with |-derives (?A::?K) _=>pose proof (here K A) as H end.
 eapply (visible _ (ren h p) mode (Var 1) (Var 0));[apply under;exact b| | |exact (and_right _ _ _ (and_right _ _ _ H))].
 - eapply ArithmeticParallelPassFunctionality.observed;[apply under;exact m|apply under;exact l|exact (and_left _ _ _ H)|apply or_right,under;exact o].
 - eapply ArithmeticParallelPassFunctionality.observed;[apply under;exact m|apply under;exact k|exact (and_left _ _ _ (and_right _ _ _ H))|apply or_right,under;exact s].
Qed.
End ArithmeticReadbackParallelNode.
Print Assumptions ArithmeticReadbackParallelNode.synchronize.
