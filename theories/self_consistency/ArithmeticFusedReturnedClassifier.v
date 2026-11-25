(** Follow the classifier of an actual hereditary result through a second call
    on the source classifier.  The returning function can be the value of an
    earlier application.  Both comparisons use the same finite worker table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticOrderDeductions ArithmeticArgumentPruning
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedReplacementSyntax ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryFunctionality
 ArithmeticFusedZeroTypedApplication ArithmeticFusedBinderAssembly ArithmeticFusedCompactVariableOrigin ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedRetainedLambda.
Module ArithmeticFusedReturnedClassifier.
Import ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation sort:=(ArithmeticCheckerProgram.unary TSort).
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary TLam).
Local Abbreviation point:=ArithmeticFusedZeroTypedApplication.point.
Local Abbreviation res P N Q B:=(ArithmeticTypedReplacementSyntax.result P Q B (worker_bound N) (worker_table N)).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation exposed:=ArithmeticWorkerBodyParallelResetGrade.exposed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Ltac fields:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition exact_point G P N Q q k C n D E t A u V y Z (M:derives G (conditions N))
 (Y:derives G (point P N Q q k C n D E t A y Z)) (R:derives G (replaced N q n E t u)) (S:derives G (replaced N q n E A V)):
 derives G (typed Q n D u V).
Proof.
 pose (W:=ArithmeticFusedBinderAssembly.worker N);pose proof (ArithmeticFusedBinderAssembly.functional _ _ M) as F.
 assert (ey:derives G (Eq y u)) by (eapply (ArithmeticHereditaryFunctionality.replace_unique _ W);[exact F|get Y|exact R]).
 assert (ez:derives G (Eq Z V)) by (eapply (ArithmeticHereditaryFunctionality.replace_unique _ W);[exact F|get Y|exact S]).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (ltac:(get Y):derives G (typing Q n D y Z))]|
 eapply ArithmeticFactTransport.transport;[|exact (ltac:(get Y):derives G (ArithmeticHereditaryNormalSyntax.normal Q n y))]];fields.
Qed.
Definition exact_result G P N Q B q k C n D E t A u V (M:derives G (conditions N))
 (T:derives G (res P N Q B q k C n D E t A)) (R:derives G (replaced N q n E t u)) (S:derives G (replaced N q n E A V)):derives G (typed Q n D u V).
Proof.
 pose proof (push 2 B G _ M) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 B G _ R) as rr;unfold raise in rr;rewrite replaced_rename in rr.
 pose proof (push 2 B G _ S) as ss;unfold raise in ss;rewrite replaced_rename in ss.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 B);[|exact T];unfold raise;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 eapply (exact_point _ (up_parameters 2 P) (up_parameters 2 N) (up_parameters 2 Q));[apply under;exact mm|apply here|apply under;exact rr|apply under;exact ss].
Qed.
Definition sorted_point G P N Q q k C n D E A c V y Z (M:derives G (conditions N))
 (T:derives G (point P N Q q k C n D E A (sort c) y Z)) (R:derives G (replaced N q n E A V)):derives G (typing Q n D V (sort c)).
Proof.
 pose proof (ArithmeticFusedZeroTypedApplication.at_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ M T) as ty.
 assert (eq:derives G (Eq y V)) by (eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker N));[exact (ArithmeticFusedBinderAssembly.functional _ _ M)|get T|exact R]).
 eapply ArithmeticFactTransport.transport;[|exact ty];fields.
Qed.
Definition sorted G P N Q B q k C n D E A c V (M:derives G (conditions N))
 (T:derives G (res P N Q B q k C n D E A (sort c))) (R:derives G (replaced N q n E A V)):derives G (typing Q n D V (sort c)).
Proof.
 pose proof (push 2 B G _ M) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 B G _ R) as rr;unfold raise in rr;rewrite replaced_rename in rr.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 B);[|exact T];unfold raise;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename.
 eapply (sorted_point _ (up_parameters 2 P) (up_parameters 2 N) (up_parameters 2 Q));[apply under;exact mm|apply here|apply under;exact rr].
Qed.
Theorem returned G P N Q B q k C n D E t A c j ann body V (M:derives G (conditions N)) (MQ:derives G (conditions Q))
 (T:derives G (res P N Q B q k C n D E t A)) (S:derives G (res P N Q B q k C n D E A (sort c)))
 (R:derives G (replaced N q n E t (lam ann body))) (RV:derives G (replaced N q n E A V)) (NC:derives G (ArithmeticFusedBinderAssembly.grade Q c j)):
 derives G (exposed Q n D ann body V j).
Proof.
 pose proof (exact_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M T R RV) as ty.
 eapply ArithmeticWorkerBodyParallelResetGrade.graded;[exact MQ|eapply and_right;exact ty|eapply and_left;exact ty|].
 eapply ArithmeticTypedEnvironment.class_intro;[exact NC|apply ArithmeticOrderDeductions.reflexive|eapply sorted;[exact M|exact S|exact RV]].
Qed.
End ArithmeticFusedReturnedClassifier.
Print Assumptions ArithmeticFusedReturnedClassifier.returned.
