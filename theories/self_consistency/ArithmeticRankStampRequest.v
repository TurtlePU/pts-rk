(** The three ways the typing rule supplies a child's grade. An application
    already gives the two components of its function type. This avoids
    constructing a fresh product typing in a potentially smaller table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampGrade ArithmeticMaximumFunctionality ArithmeticTreeDeductions
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticTypedProductGrades.
Module ArithmeticRankStampRequest.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation view:=ArithmeticMaximumFunctionality.view.
Local Abbreviation bounds:=ArithmeticTypedProductGrades.bounds.
Definition request P n D T g A B a i b j:=Or (And (Eq T (Sort a)) (Eq g Zero))
 (Or (sorted P n D T a g) (And (Eq T (Pi A B)) (And (sorted P n D A a i)
 (And (sorted P (Succ n) (Ext D A) B b j) (view (Succ i) j g))))).
Lemma request_rename P n D T g A B a i b j f:rename_formula f (request P n D T g A B a i b j)=
 request (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f T) (rename_term f g)
 (rename_term f A) (rename_term f B) (rename_term f a) (rename_term f i) (rename_term f b) (rename_term f j).
Proof. unfold request;cbn [rename_formula];rewrite !sorted_rename,ArithmeticMaximumFunctionality.view_rename,
 !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma request_subst P n D T g A B a i b j f:subst_formula f (request P n D T g A B a i b j)=
 request (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f T) (subst_term f g)
 (subst_term f A) (subst_term f B) (subst_term f a) (subst_term f i) (subst_term f b) (subst_term f j).
Proof. unfold request,sorted,number,view;cbn [subst_formula];rewrite !typing_subst,!ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma request_bounded P n D T g A B a i b j:bounded (request P n D T g A B a i b j).
Proof. unfold request,sorted,number,view;repeat first [apply typing_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition transport G P n D E t u a i (ED:derives G (Eq D E)) (ET:derives G (Eq t u))
 (S:derives G (sorted P n D t a i)):derives G (sorted P n E u a i).
Proof. apply and_intro;[|exact (and_right _ _ _ S)]. eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ S)].
 split;[apply eq_reflexivity|split;[exact ED|split;[exact ET|split;[apply eq_reflexivity|exact tt]]]]. Defined.
Definition normal_eq G P n t u (E:derives G (Eq t u)) (S:derives G (normal P n t)):derives G (normal P n u).
Proof. eapply ArithmeticFactTransport.transport;[|exact S];split;[apply eq_reflexivity|split;[exact E|exact tt]]. Defined.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Ltac left_case:=apply here.
Definition at_sort G P n D z g A B a i b j (M:derives G (conditions P))
 (H:derives G (request P n D (Sort z) g A B a i b j)):derives G (Eq g Zero).
Proof. eapply or_elim;[exact H|eapply and_right;apply here|].
 eapply or_elim;[apply here|eapply ArithmeticRankStampGrade.sort_value;[do 2 apply under;exact M|apply here]|].
 apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct _ TSort TPi);[discriminate|eapply and_left;apply here].
Qed.
Definition views_equal G x y v w (V:derives G (view x y v)) (W:derives G (view x y w)):derives G (Eq v w).
Proof. apply ArithmeticMaximumFunctionality.antisymmetric;eapply ArithmeticMaximumFunctionality.least;[exact V|get W|get W|exact W|get V|get V]. Defined.
Definition at_sorted G P n D T g A B a i b j c v (M:derives G (conditions P)) (N:derives G (normal P n T))
 (S:derives G (sorted P n D T c v)) (H:derives G (request P n D T g A B a i b j)):derives G (Eq g v).
Proof.
 eapply or_elim;[exact H| |].
 - match goal with |-derives (?F::?C) _=>pose proof (here C F) as E end.
   eapply ArithmeticEquality.transitivity;[get E|apply symmetry;eapply ArithmeticRankStampGrade.sort_value;[apply under;exact M|]].
   eapply transport;[apply eq_reflexivity|get E|apply under;exact S].
 - eapply or_elim;[apply here|eapply sorted_unique;[do 2 apply under;exact M|apply here|do 2 apply under;exact S]|].
   match goal with |-derives (?F::?C) _=>pose proof (here C F) as E end.
   eapply views_equal;[exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ E)))|].
   eapply ArithmeticRankStampGrade.product_value;[do 2 apply under;exact M|eapply normal_eq;[get E|do 2 apply under;exact N]|
    get E|get E|eapply transport;[apply eq_reflexivity|get E|do 2 apply under;exact S]].
Qed.
Definition at_product G P n D U V g A B a i b j d x e y (M:derives G (conditions P)) (N:derives G (normal P n U))
 (L:derives G (sorted P n D U d x)) (R:derives G (sorted P (Succ n) (Ext D U) V e y))
 (H:derives G (request P n D (Pi U V) g A B a i b j)):derives G (bounds x y g).
Proof.
 eapply or_elim;[exact H|apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct _ TPi TSort);[discriminate|eapply and_left;apply here]|].
 eapply or_elim;[apply here|eapply ArithmeticRankStampGrade.product_bounds;[do 2 apply under;exact M|do 2 apply under;exact N|
 do 2 apply under;exact L|do 2 apply under;exact R|apply here]|].
 match goal with |-derives (?F::?C) _=>pose proof (here C F) as H0 end.
 pose proof (and_left _ _ _ H0) as E.
 pose proof (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ E) as EU.
 pose proof (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ E) as EV.
 assert (L0:derives _ (sorted P n D A d x)) by (eapply transport;[apply eq_reflexivity|exact EU|do 2 apply under;exact L]).
 assert (R0:derives _ (sorted P (Succ n) (Ext D A) B e y)) by
 (eapply transport;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact EU]|exact EV|do 2 apply under;exact R]).
 assert (mm:derives _ (conditions P)) by (do 2 apply under;exact M).
 pose proof (sorted_unique _ _ _ _ _ _ _ _ _ mm (and_left _ _ _ (and_right _ _ _ H0)) L0) as EI.
 pose proof (sorted_unique _ _ _ _ _ _ _ _ _ mm (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H0))) R0) as EJ.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H0))) as Z.
 apply and_intro;[eapply left_equality;[apply successor;exact EI|get Z]|eapply left_equality;[exact EJ|get Z]].
Qed.
End ArithmeticRankStampRequest.
Print Assumptions ArithmeticRankStampRequest.at_sort.
Print Assumptions ArithmeticRankStampRequest.at_sorted.
Print Assumptions ArithmeticRankStampRequest.at_product.
