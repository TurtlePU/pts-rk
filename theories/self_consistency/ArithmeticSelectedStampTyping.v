(** Use each original typing premise to initialize the common occurrence and binder witness. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticNormalReadIdentity ArithmeticBinaryConstructors ArithmeticFusedZeroHead ArithmeticMaximumFunctionality
 ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticRankStampRequest ArithmeticRankStampInduction
 ArithmeticRankStampChildren ArithmeticRankStampTransport ArithmeticRankStampCombine ArithmeticFactTransport ArithmeticSelectedStampInduction ArithmeticSelectedStampWitness ArithmeticSelectedStampJoins ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead.
Module ArithmeticSelectedStampTyping.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankStampWitness.ArithmeticRankStampWitness ArithmeticRankStampRequest.ArithmeticRankStampRequest
 ArithmeticRankStampInduction.ArithmeticRankStampInduction ArithmeticRankStampChildren.ArithmeticRankStampChildren ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticSelectedStampInduction.ArithmeticSelectedStampInduction ArithmeticSelectedStampLeaves.ArithmeticSelectedStampLeaves.
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation App:=(binary TApp).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation view:=ArithmeticMaximumFunctionality.view.
Local Abbreviation width:=ArithmeticRankStampWitness.width.
Definition top G X k n D t a (IH:derives G (prior X k)) (LT:derives G (Le (Succ t) k))
 (N:derives G (normal (obs X) n t)) (TY:derives G (typing (obs X) n D t (Sort a))):derives G (output X n D t Zero).
Proof. destruct (top_input G (obs X) n D t a N TY) as [bounds proof];exact (child _ X k t (fields n D (Sort a) Zero Zero Zero a Zero Zero Zero) IH LT bounds proof). Defined.
Definition classified G X k n D t T a i (IH:derives G (prior X k)) (LT:derives G (Le (Succ t) k))
 (N:derives G (normal (obs X) n t)) (TY:derives G (typing (obs X) n D t T)) (S:derives G (sorted (obs X) n D T a i)):derives G (output X n D t i).
Proof. destruct (classified_input G (obs X) n D t T a i N TY S) as [bounds proof];exact (child _ X k t (fields n D T i Zero Zero a Zero Zero Zero) IH LT bounds proof). Defined.
Definition function G X k n D t A B a i b j g (IH:derives G (prior X k)) (LT:derives G (Le (Succ t) k))
 (N:derives G (normal (obs X) n t)) (TY:derives G (typing (obs X) n D t (Pi A B))) (L:derives G (sorted (obs X) n D A a i))
 (R:derives G (sorted (obs X) (Succ n) (Ext D A) B b j)) (M:derives G (view (Succ i) j g)):derives G (output X n D t g).
Proof. destruct (function_input G (obs X) n D t A B a i b j g N TY L R M) as [bounds proof];exact (child _ X k t (fields n D (Pi A B) g A B a i b j) IH LT bounds proof). Defined.
Definition asking P n D T g (s:nat->term):=request P n D T g (s 4) (s 5) (s 6) (s 7) (s 8) (s 9).
Definition product G X S1 k n D x y U d a b c av g s (M:derives G (ready X)) (S0:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X)))
 (IH:derives G (prior X k)) (SK:derives G (Eq (Pi x y) k)) (N:derives G (normal (obs X) n (Pi x y)))
 (TY:derives G (typing (obs X) n D (Pi x y) (Sort c))) (A:derives G (typing (obs X) n D x (Sort a)))
 (B:derives G (typing (obs X) (Succ n) (Ext D U) y (Sort b))) (AV:derives G (number (obs X) a av))
 (RD:derives G (read (obs X) n x d U)) (Q:derives G (asking (obs X) n D (Sort c) g s)):derives G (output X n D (Pi x y) g).
Proof.
 pose proof (and_left _ _ _ M) as mm;pose proof (ArithmeticFusedZeroHead.first _ (obs X) PiNode _ _ _ mm N) as nx.
 pose proof (ArithmeticNormalReadIdentity.readback_identity _ true _ _ _ _ _ _ _ _ (normal_model _ _ mm) nx RD) as eu.
 assert (TU:derives G (typing (obs X) n D U (Sort a))) by (eapply ArithmeticFactTransport.transport;[|exact A];repeat split;first [apply eq_reflexivity|exact eu|exact tt]).
 eapply ArithmeticSelectedStampJoins.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply at_sort;[exact mm|exact Q]|].
 eapply (ArithmeticSelectedStampJoins.binder _ X S1 false n D x y U (Sort b) (Sort c) Zero av a Zero Zero);
 [exact M|exact S0|exact TY|eapply normal_eq;[exact eu|exact nx]|apply and_intro;[exact TU|exact AV]|exact B|exact (num_width _ _ _ _ 1 AV)|apply zero| | |apply eq_reflexivity].
 - eapply top;[exact IH|eapply right_equality;[exact SK|apply first_bound]|exact nx|exact A].
 - eapply top;[exact IH|eapply right_equality;[exact SK|apply second_bound]|exact (ArithmeticFusedZeroHead.second _ (obs X) PiNode _ _ _ mm N)|exact B].
Qed.
Definition lambda G X S1 k n D x y U V d a av b bv g s (M:derives G (ready X)) (S0:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X)))
 (IH:derives G (prior X k)) (SK:derives G (Eq (Lam x y) k)) (N:derives G (normal (obs X) n (Lam x y)))
 (TY:derives G (typing (obs X) n D (Lam x y) (Pi U V))) (A:derives G (typing (obs X) n D x (Sort a))) (RD:derives G (read (obs X) n x d U))
 (U0:derives G (sorted (obs X) n D U a av)) (V0:derives G (sorted (obs X) (Succ n) (Ext D U) V b bv))
 (Y:derives G (typing (obs X) (Succ n) (Ext D U) y V)) (BG:derives G (Le g (width (obs X))))
 (Q:derives G (asking (obs X) n D (Pi U V) g s)):derives G (output X n D (Lam x y) g).
Proof.
 pose proof (and_left _ _ _ M) as mm.
 pose proof (ArithmeticFusedZeroHead.first _ (obs X) LamNode _ _ _ mm N) as NX.
 pose proof (ArithmeticNormalReadIdentity.readback_identity _ true _ _ _ _ _ _ _ _ (normal_model G (obs X) mm) NX RD) as EU.
 pose proof (at_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm (normal_eq G (obs X) n x U EU NX) U0 V0 Q) as BD.
 eapply (ArithmeticSelectedStampJoins.binder _ X S1 true n D x y U V (Pi U V) g av a Zero bv);
 [exact M|exact S0|exact TY|exact (normal_eq _ _ _ _ _ EU NX)|exact U0|exact Y|exact (num_width _ _ _ _ 1 (and_right _ _ _ U0))|exact BG| | |exact BD].
 - eapply top;[exact IH|eapply right_equality;[exact SK|apply first_bound]|exact NX|exact A].
 - eapply classified;[exact IH|eapply right_equality;[exact SK|apply second_bound]|exact (ArithmeticFusedZeroHead.second _ (obs X) LamNode _ _ _ mm N)|exact Y|exact V0].
Qed.
Definition application_at G X k n D x y T A B a i b j v (M:derives G (ready X)) (IH:derives G (prior X k))
 (SK:derives G (Eq (App x y) k)) (N:derives G (normal (obs X) n (App x y))) (TY:derives G (typing (obs X) n D (App x y) T))
 (F:derives G (typing (obs X) n D x (Pi A B))) (Y:derives G (typing (obs X) n D y A)) (L:derives G (sorted (obs X) n D A a i))
 (R:derives G (sorted (obs X) (Succ n) (Ext D A) B b j)) (V:derives G (view (Succ i) j v)):derives G (output X n D (App x y) j).
Proof.
 pose proof (and_left _ _ _ M) as mm.
 eapply (ArithmeticSelectedStampJoins.application _ X n D x y T j v i);[exact M|exact TY|exact (num_width _ _ _ _ 1 (and_right _ _ _ R))|
 exact (and_left _ _ _ (ArithmeticFusedZeroHead.children _ (obs X) AppNode _ _ _ mm N))| | |exact (and_left _ _ _ V)|exact (and_left _ _ _ (and_right _ _ _ V))].
 - eapply function;[exact IH|eapply right_equality;[exact SK|apply first_bound]|exact (ArithmeticFusedZeroHead.first _ (obs X) AppNode _ _ _ mm N)|exact F|exact L|exact R|exact V].
 - eapply classified;[exact IH|eapply right_equality;[exact SK|apply second_bound]|exact (ArithmeticFusedZeroHead.second _ (obs X) AppNode _ _ _ mm N)|exact Y|exact L].
Qed.
Theorem application G X k n D x y T A B a i b j g s (M:derives G (ready X)) (IH:derives G (prior X k))
 (SK:derives G (Eq (App x y) k)) (N:derives G (normal (obs X) n (App x y))) (TY:derives G (typing (obs X) n D (App x y) T))
 (F:derives G (typing (obs X) n D x (Pi A B))) (Y:derives G (typing (obs X) n D y A)) (L:derives G (sorted (obs X) n D A a i))
 (R:derives G (sorted (obs X) (Succ n) (Ext D A) B b j)) (NT:derives G (normal (obs X) n T)) (ST:derives G (sorted (obs X) n D T b j))
 (Q:derives G (asking (obs X) n D T g s)):derives G (output X n D (App x y) g).
Proof.
 pose proof (and_left _ _ _ M) as mm.
 eapply ArithmeticSelectedStampJoins.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply at_sorted;[exact mm|exact NT|exact ST|exact Q]|].
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G (Succ i) j)| |].
 - eapply (application_at _ X k n D x y T A B a i b j j);try (apply under;assumption).
   apply and_intro;[apply here|apply and_intro;[apply reflexive|apply or_right,eq_reflexivity]].
 - eapply (application_at _ X k n D x y T A B a i b j (Succ i));try (apply under;assumption).
   apply and_intro;[apply reflexive|apply and_intro;[apply ArithmeticCallBounds.forget_successor,here|apply or_left,eq_reflexivity]].
Qed.
End ArithmeticSelectedStampTyping.
Print Assumptions ArithmeticSelectedStampTyping.product.
Print Assumptions ArithmeticSelectedStampTyping.lambda.
Print Assumptions ArithmeticSelectedStampTyping.application.
