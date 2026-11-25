(** Grade synthesis at the three branching original typings. The request for
    an application's function is determined by the two grades in its rule. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticNormalReadIdentity ArithmeticBinaryConstructors ArithmeticFusedZeroHead ArithmeticMaximumFunctionality
 ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticRankStampRequest ArithmeticRankStampInduction
 ArithmeticRankStampChildren ArithmeticRankStampTransport ArithmeticRankStampCombine.
Module ArithmeticRankStampTypingNodes.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankStampWitness.ArithmeticRankStampWitness ArithmeticRankStampRequest.ArithmeticRankStampRequest
 ArithmeticRankStampInduction.ArithmeticRankStampInduction ArithmeticRankStampChildren.ArithmeticRankStampChildren.
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation App:=(binary TApp).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation view:=ArithmeticMaximumFunctionality.view.
Definition asking P n D T g (s:nat->term):=request P n D T g (s 4) (s 5) (s 6) (s 7) (s 8) (s 9).
Definition product G P Z k n D x y U a b c av g s (M:derives G (conditions P)) (ZG:derives G (graph P Z))
 (IH:derives G (prior P Z k)) (SK:derives G (Eq (Pi x y) k)) (N:derives G (normal P n (Pi x y)))
 (TY:derives G (typing P n D (Pi x y) (Sort c))) (A:derives G (typing P n D x (Sort a)))
 (B:derives G (typing P (Succ n) (Ext D U) y (Sort b))) (AV:derives G (number P a av))
 (Q:derives G (asking P n D (Sort c) g s)):derives G (output P Z n (Pi x y) g).
Proof.
 eapply ArithmeticRankStampTransport.at_output;[apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply at_sort;[exact M|exact Q]|].
 eapply (ArithmeticRankStampCombine.binder _ false P Z n D x y (Sort c) Zero av Zero Zero);[exact M|exact ZG|exact TY|
 exact (num_width _ _ _ _ 1 AV)|apply zero| | |apply eq_reflexivity].
 - eapply top;[exact IH|eapply right_equality;[exact SK|apply first_bound]|exact (ArithmeticFusedZeroHead.first _ P PiNode _ _ _ M N)|exact A].
 - eapply top;[exact IH|eapply right_equality;[exact SK|apply second_bound]|exact (ArithmeticFusedZeroHead.second _ P PiNode _ _ _ M N)|exact B].
Qed.
Definition lambda G P Z k n D x y U V d a av b bv g s (M:derives G (conditions P)) (ZG:derives G (graph P Z))
 (IH:derives G (prior P Z k)) (SK:derives G (Eq (Lam x y) k)) (N:derives G (normal P n (Lam x y)))
 (TY:derives G (typing P n D (Lam x y) (Pi U V))) (A:derives G (typing P n D x (Sort a))) (RD:derives G (read P n x d U))
 (U0:derives G (sorted P n D U a av)) (V0:derives G (sorted P (Succ n) (Ext D U) V b bv))
 (Y:derives G (typing P (Succ n) (Ext D U) y V)) (BG:derives G (Le g (width P)))
 (Q:derives G (asking P n D (Pi U V) g s)):derives G (output P Z n (Lam x y) g).
Proof.
 pose proof (ArithmeticFusedZeroHead.first _ P LamNode _ _ _ M N) as NX.
 pose proof (ArithmeticNormalReadIdentity.readback_identity _ true _ _ _ _ _ _ _ _ (normal_model G P M) NX RD) as EU.
 pose proof (at_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M (normal_eq G P n x U EU NX) U0 V0 Q) as BD.
 eapply (ArithmeticRankStampCombine.binder _ true P Z n D x y (Pi U V) g av Zero bv);
 [exact M|exact ZG|exact TY|exact (num_width _ _ _ _ 1 (and_right _ _ _ U0))|exact BG| | |exact BD].
 - eapply top;[exact IH|eapply right_equality;[exact SK|apply first_bound]|exact NX|exact A].
 - eapply classified;[exact IH|eapply right_equality;[exact SK|apply second_bound]|exact (ArithmeticFusedZeroHead.second _ P LamNode _ _ _ M N)|exact Y|exact V0].
Qed.
Definition application_at G P Z k n D x y T A B a i b j v (M:derives G (conditions P)) (ZG:derives G (graph P Z)) (IH:derives G (prior P Z k))
 (SK:derives G (Eq (App x y) k)) (N:derives G (normal P n (App x y))) (TY:derives G (typing P n D (App x y) T))
 (F:derives G (typing P n D x (Pi A B))) (Y:derives G (typing P n D y A)) (L:derives G (sorted P n D A a i))
 (R:derives G (sorted P (Succ n) (Ext D A) B b j)) (V:derives G (view (Succ i) j v)):derives G (output P Z n (App x y) j).
Proof.
 eapply (ArithmeticRankStampCombine.application _ P Z n D x y T j v i);[exact ZG|exact TY|exact (num_width _ _ _ _ 1 (and_right _ _ _ R))|
 exact (and_left _ _ _ (ArithmeticFusedZeroHead.children _ P AppNode _ _ _ M N))| | |exact (and_left _ _ _ V)|exact (and_left _ _ _ (and_right _ _ _ V))].
 - eapply function;[exact IH|eapply right_equality;[exact SK|apply first_bound]|exact (ArithmeticFusedZeroHead.first _ P AppNode _ _ _ M N)|exact F|exact L|exact R|exact V].
 - eapply classified;[exact IH|eapply right_equality;[exact SK|apply second_bound]|exact (ArithmeticFusedZeroHead.second _ P AppNode _ _ _ M N)|exact Y|exact L].
Qed.
Theorem application G P Z k n D x y T A B a i b j g s (M:derives G (conditions P)) (ZG:derives G (graph P Z)) (IH:derives G (prior P Z k))
 (SK:derives G (Eq (App x y) k)) (N:derives G (normal P n (App x y))) (TY:derives G (typing P n D (App x y) T))
 (F:derives G (typing P n D x (Pi A B))) (Y:derives G (typing P n D y A)) (L:derives G (sorted P n D A a i))
 (R:derives G (sorted P (Succ n) (Ext D A) B b j)) (NT:derives G (normal P n T)) (ST:derives G (sorted P n D T b j))
 (Q:derives G (asking P n D T g s)):derives G (output P Z n (App x y) g).
Proof.
 eapply ArithmeticRankStampTransport.at_output;[apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply at_sorted;[exact M|exact NT|exact ST|exact Q]|].
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G (Succ i) j)| |].
 - eapply (application_at _ P Z k n D x y T A B a i b j j);try (apply under;assumption).
   apply and_intro;[apply here|apply and_intro;[apply reflexive|apply or_right,eq_reflexivity]].
 - eapply (application_at _ P Z k n D x y T A B a i b j (Succ i));try (apply under;assumption).
   apply and_intro;[apply reflexive|apply and_intro;[apply ArithmeticCallBounds.forget_successor,here|apply or_left,eq_reflexivity]].
Qed.
End ArithmeticRankStampTypingNodes.
Print Assumptions ArithmeticRankStampTypingNodes.product.
Print Assumptions ArithmeticRankStampTypingNodes.lambda.
Print Assumptions ArithmeticRankStampTypingNodes.application.
