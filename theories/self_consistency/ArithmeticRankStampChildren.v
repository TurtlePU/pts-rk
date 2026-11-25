(** Instantiate the structural induction hypothesis directly from the
    three forms of classifier evidence in an original normalized typing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticMaximumFunctionality ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticRankStampRequest ArithmeticRankStampInduction
 ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticRankStampChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampWitness.ArithmeticRankStampWitness
 ArithmeticRankStampNodes.ArithmeticRankStampNodes ArithmeticRankStampInduction.ArithmeticRankStampInduction.
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation view:=ArithmeticMaximumFunctionality.view.
Definition slot_bound G P a i j (N:derives G (number P a i)):derives G (Le (nth j [a;i] Zero) (syntax_bound P)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ Natural _ j N). Defined.
Definition num_width G P a i j (N:derives G (number P a i)):derives G (Le (nth j [a;i] Zero) (width P)).
Proof. eapply transitive;[exact (slot_bound G P a i j N)|apply ArithmeticCallBounds.forget_successor,syntax_width]. Defined.
Definition max_width G P a i b j g (A:derives G (number P a i)) (B:derives G (number P b j)) (V:derives G (view (Succ i) j g)):
 derives G (Le g (width P)).
Proof. eapply ArithmeticMaximumFunctionality.least;[exact V| |exact (num_width G P b j 1 B)].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (slot_bound G P a i 1 A)|apply syntax_width]. Defined.
Local Ltac basic TY:=first [apply zero|apply width_le;first [exact (visible _ _ _ _ _ _ 0 TY)|exact (visible _ _ _ _ _ _ 1 TY)|exact (visible _ _ _ _ _ _ 3 TY)]].
Definition top_input G P n D t a
 (N:derives G (normal P n t)) (TY:derives G (typing P n D t (Sort a))):
 ((forall q,q<10->derives G (Le (fields n D (Sort a) Zero Zero Zero a Zero Zero Zero q) (width P))) * derives G (input P t (fields n D (Sort a) Zero Zero Zero a Zero Zero Zero)))%type.
Proof.
 split.
 - intros i H;do 10 (destruct i as [|i];[cbn [fields];first [basic TY|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|
   apply width_le;exact (visible _ _ _ _ _ _ 3 TY)]]|]);lia.
 - apply and_intro;[exact N|apply and_intro;[exact TY|apply or_left,and_intro;apply eq_reflexivity]].
Defined.
Definition top G P Z k n D t a (IH:derives G (prior P Z k)) (LT:derives G (Le (Succ t) k))
 (N:derives G (normal P n t)) (TY:derives G (typing P n D t (Sort a))):derives G (output P Z n t Zero).
Proof. destruct (top_input G P n D t a N TY) as [bounds proof];exact (child _ P Z k t (fields n D (Sort a) Zero Zero Zero a Zero Zero Zero) IH LT bounds proof). Defined.
Definition classified_input G P n D t T a i
 (N:derives G (normal P n t)) (TY:derives G (typing P n D t T)) (S:derives G (sorted P n D T a i)):
 ((forall q,q<10->derives G (Le (fields n D T i Zero Zero a Zero Zero Zero q) (width P))) * derives G (input P t (fields n D T i Zero Zero a Zero Zero Zero)))%type.
Proof.
 split.
 - pose proof (and_right _ _ _ S) as A;intros z H;do 10 (destruct z as [|z];[cbn [fields];first [basic TY|exact (num_width _ _ _ _ 0 A)|exact (num_width _ _ _ _ 1 A)]|]);lia.
 - apply and_intro;[exact N|apply and_intro;[exact TY|apply or_right,or_left;exact S]].
Defined.
Definition classified G P Z k n D t T a i (IH:derives G (prior P Z k)) (LT:derives G (Le (Succ t) k))
 (N:derives G (normal P n t)) (TY:derives G (typing P n D t T)) (S:derives G (sorted P n D T a i)):derives G (output P Z n t i).
Proof. destruct (classified_input G P n D t T a i N TY S) as [bounds proof];exact (child _ P Z k t (fields n D T i Zero Zero a Zero Zero Zero) IH LT bounds proof). Defined.
Definition function_input G P n D t A B a i b j g
 (N:derives G (normal P n t)) (TY:derives G (typing P n D t (Pi A B))) (L:derives G (sorted P n D A a i))
 (R:derives G (sorted P (Succ n) (Ext D A) B b j)) (M:derives G (view (Succ i) j g)):
 ((forall q,q<10->derives G (Le (fields n D (Pi A B) g A B a i b j q) (width P))) * derives G (input P t (fields n D (Pi A B) g A B a i b j)))%type.
Proof.
 pose proof (and_right _ _ _ L) as X;pose proof (and_right _ _ _ R) as Y.
 split.
 - intros z H;do 10 (destruct z as [|z];[cbn [fields];first [basic TY|exact (max_width _ _ _ _ _ _ _ X Y M)|
   apply width_le;exact (visible _ _ _ _ _ _ 2 (and_left _ _ _ L))|apply width_le;exact (visible _ _ _ _ _ _ 2 (and_left _ _ _ R))|
   exact (num_width _ _ _ _ 0 X)|exact (num_width _ _ _ _ 1 X)|exact (num_width _ _ _ _ 0 Y)|exact (num_width _ _ _ _ 1 Y)]|]);lia.
 - apply and_intro;[exact N|apply and_intro;[exact TY|apply or_right,or_right,and_intro;[apply eq_reflexivity|
   apply and_intro;[exact L|apply and_intro;assumption]]]].
Defined.
Definition function G P Z k n D t A B a i b j g (IH:derives G (prior P Z k)) (LT:derives G (Le (Succ t) k))
 (N:derives G (normal P n t)) (TY:derives G (typing P n D t (Pi A B))) (L:derives G (sorted P n D A a i))
 (R:derives G (sorted P (Succ n) (Ext D A) B b j)) (M:derives G (view (Succ i) j g)):derives G (output P Z n t g).
Proof. destruct (function_input G P n D t A B a i b j g N TY L R M) as [bounds proof];exact (child _ P Z k t (fields n D (Pi A B) g A B a i b j) IH LT bounds proof). Defined.
End ArithmeticRankStampChildren.
Print Assumptions ArithmeticRankStampChildren.top.
Print Assumptions ArithmeticRankStampChildren.classified.
Print Assumptions ArithmeticRankStampChildren.function.
