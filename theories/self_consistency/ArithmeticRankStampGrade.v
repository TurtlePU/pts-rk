(** Recover exactly the numerical grade observed at a normal product, using
    its original two sorted children and the literal typing rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticTreeDeductions ArithmeticNaturalFunctionality ArithmeticFactTransport ArithmeticCheckerProgram
 ArithmeticTypingLeafValues ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticTypedProductGrades
 ArithmeticTypedSourceProductTyping ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
 ArithmeticMaximumFunctionality ArithmeticOrderDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticRankStampGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation Sort:=(unary TSort).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition sort_value G P n D u z v (M:derives G (conditions P)) (S:derives G (sorted P n D (Sort u) z v)):
 derives G (Eq v Zero).
Proof.
 pose proof (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model G P M) (and_left _ _ _ S)) as T.
 pose proof (ArithmeticTreeDeductions.unary_injective _ _ _ _ T) as E.
 eapply ArithmeticNaturalFunctionality.natural_unique;[exact (original_model G P M)|exact (and_right _ _ _ S)|].
 eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceLeafPackets.zero_value G P M)].
 split;[exact E|split;[apply eq_reflexivity|exact tt]].
Qed.
Definition product_bounds G P n D A B a i b j c v (M:derives G (conditions P)) (N:derives G (normal P n A))
 (A0:derives G (sorted P n D A a i)) (B0:derives G (sorted P (Succ n) (Ext D A) B b j))
 (T:derives G (sorted P n D (Pi A B) c v)):derives G (ArithmeticTypedProductGrades.bounds i j v).
Proof. eapply ArithmeticTypedProductGrades.product_bounds;[exact (original_model G P M)|exact (normal_model G P M)|exact N|
 exact (and_left _ _ _ A0)|exact (and_left _ _ _ B0)|exact (and_right _ _ _ A0)|exact (and_right _ _ _ B0)|
 exact (and_right _ _ _ T)|exact (and_left _ _ _ T)]. Qed.
Theorem product_value G P n D A B a i b j c v (M:derives G (conditions P)) (N:derives G (normal P n (Pi A B)))
 (A0:derives G (sorted P n D A a i)) (B0:derives G (sorted P (Succ n) (Ext D A) B b j))
 (T:derives G (sorted P n D (Pi A B) c v)):derives G (ArithmeticMaximumFunctionality.view (Succ i) j v).
Proof.
 pose proof (ArithmeticTypedSourceProductTyping.expose G P n D A B c v M N (and_right _ _ _ T) (and_left _ _ _ T)) as V.
 set (W:=ArithmeticTypedSourcePackets.bound P).
 pose proof (push 4 W G _ M) as m;pose proof (push 4 W G _ A0) as l;pose proof (push 4 W G _ B0) as r.
 unfold raise in m,l,r;rewrite conditions_rename in m;rewrite sorted_rename in l,r;rewrite ArithmeticBinaryConstructors.binary_rename in r.
 eapply (eliminate 4 W);[|exact V]. unfold raise;rewrite ArithmeticMaximumFunctionality.view_rename.
 match goal with |-derives (?F::?C) _=>pose proof (here C F) as H end.
 pose (Q:=up_parameters 4 P).
 assert (M0:derives _ (conditions Q)) by (apply under;exact m).
 assert (L:derives _ (sorted Q (up 4 n) (up 4 D) (up 4 A) (Var 3) (Var 2))) by (apply and_intro;get H).
 assert (R:derives _ (sorted Q (Succ (up 4 n)) (Ext (up 4 D) (up 4 A)) (up 4 B) (Var 1) (Var 0))) by (apply and_intro;get H).
 pose proof (sorted_unique _ Q _ _ _ _ _ _ _ M0 L (under _ _ _ l)) as I.
 pose proof (sorted_unique _ Q _ _ _ _ _ _ _ M0 R (under _ _ _ r)) as J.
 eapply ArithmeticMaximumFunctionality.maximum_view;[exact (original_model _ Q M0)|].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H)))].
 split;[apply successor;exact I|split;[exact J|split;[apply eq_reflexivity|exact tt]]].
Qed.
End ArithmeticRankStampGrade.
Print Assumptions ArithmeticRankStampGrade.sort_value.
Print Assumptions ArithmeticRankStampGrade.product_value.
