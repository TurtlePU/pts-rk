(** Arithmetic part of the sharp successor-code bound. The exceptional
    Positive code for one is explicit and is absorbed by the TVar constructor. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticPositiveCases ArithmeticPairSquaring ArithmeticNumeralDeductions
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallCongruence.
Module ArithmeticSuccessorCodeBounds.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPositiveCases.ArithmeticPositiveCases
 ArithmeticPairSquaring.ArithmeticPairSquaring.
Definition one:=Succ Zero.
Definition two_code:=constructor false one.
Definition result a b:=Or (And (Eq a one) (Eq b two_code)) (Le b (square a)).
Lemma result_bounded a b : bounded (result a b).
Proof. apply bounded_or;[apply bounded_and|];constructor. Qed.
Lemma result_rename a b f : rename_formula f (result a b)=result (rename_term f a) (rename_term f b).
Proof. reflexivity. Qed.
Lemma result_subst a b f : subst_formula f (result a b)=result (subst_term f a) (subst_term f b).
Proof. reflexivity. Qed.

(** Compile only closed +/* calculations to the existing EA numeral laws. *)
Ltac calculate :=
 first [apply eq_reflexivity|
 lazymatch goal with
 | |- derives ?G (Eq (Succ ?a) _) => apply successor;calculate
 | |- derives ?G (Eq (Add ?a ?b) _) =>
   let x:=eval vm_compute in (term_value (fun _=>0) a) in
   let y:=eval vm_compute in (term_value (fun _=>0) b) in
   eapply ArithmeticEquality.transitivity with (t:=Add (numeral x) (numeral y));
   [apply addition;calculate|apply ArithmeticNumeralDeductions.add]
 | |- derives ?G (Eq (Mul ?a ?b) _) =>
   let x:=eval vm_compute in (term_value (fun _=>0) a) in
   let y:=eval vm_compute in (term_value (fun _=>0) b) in
   eapply ArithmeticEquality.transitivity with (t:=Mul (numeral x) (numeral y));
   [apply multiplication;calculate|apply ArithmeticNumeralDeductions.multiply]
 end].
Ltac literal_bound :=
 lazymatch goal with |- derives ?G (Le ?a ?b) =>
 let x:=eval vm_compute in (term_value (fun _=>0) a) in
 let y:=eval vm_compute in (term_value (fun _=>0) b) in
 eapply left_equality with (s:=numeral x);[apply symmetry;calculate|];
 eapply right_equality with (t:=numeral y);[apply symmetry;calculate|apply ArithmeticNumeralDeductions.order;lia]
 end.
Definition even G a : derives G (Le (constructor true a) (square (constructor false a))).
Proof.
 unfold constructor,ArithmeticCheckerProgram.unary;apply changed_tag;[|apply lower].
 change (derives G (Le (numeral 3) (Mul (numeral 2) (numeral 2))));literal_bound.
Defined.
Definition carry G a b (H:derives G (Le b (square a))) :
 derives G (Le (constructor false b) (square (constructor true a))).
Proof.
 unfold constructor,ArithmeticCheckerProgram.unary;apply changed_tag;[|exact H].
 change (derives G (Le (numeral 2) (Mul (numeral 3) (numeral 3))));literal_bound.
Defined.
Definition exceptional_carry G : derives G
 (Le (constructor false two_code) (square (constructor true one))).
Proof. unfold two_code,constructor,one,ArithmeticCheckerProgram.unary,atom,tag,tag_number,square,pair_term;literal_bound. Defined.
Definition odd G a b (H:derives G (result a b)) :
 derives G (Le (constructor false b) (square (constructor true a))).
Proof.
 eapply or_elim;[exact H| |].
 - eapply left_equality;[apply symmetry;unfold constructor,ArithmeticCheckerProgram.unary;
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|eapply and_right;apply here]|].
   eapply right_equality;[apply multiplication;
   (unfold constructor,ArithmeticCheckerProgram.unary;apply ArithmeticCallCongruence.pair_equal;
   [apply eq_reflexivity|apply symmetry;eapply and_left;apply here])|apply exceptional_carry].
 - apply carry,here.
Defined.
Definition exceptional_variable G : derives G
 (Le (ArithmeticCheckerProgram.unary TVar two_code) (square (ArithmeticCheckerProgram.unary TVar one))).
Proof. unfold two_code,constructor,one,ArithmeticCheckerProgram.unary,atom,tag,tag_number,square,pair_term;literal_bound. Defined.
Definition variable G a b (H:derives G (result a b)) : derives G
 (Le (ArithmeticCheckerProgram.unary TVar b) (square (ArithmeticCheckerProgram.unary TVar a))).
Proof.
 eapply or_elim;[exact H| |].
 - eapply left_equality;[apply symmetry;unfold ArithmeticCheckerProgram.unary;
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|eapply and_right;apply here]|].
   eapply right_equality;[apply multiplication;
   (unfold ArithmeticCheckerProgram.unary;apply ArithmeticCallCongruence.pair_equal;
   [apply eq_reflexivity|apply symmetry;eapply and_left;apply here])|apply exceptional_variable].
 - apply unary_bound,here.
Defined.
Definition zero_variable G : derives G
 (Le (ArithmeticCheckerProgram.unary TVar one) (square (ArithmeticCheckerProgram.unary TVar Zero))).
Proof. unfold one,ArithmeticCheckerProgram.unary,atom,tag_number,square,pair_term;literal_bound. Defined.
End ArithmeticSuccessorCodeBounds.
Print Assumptions ArithmeticSuccessorCodeBounds.odd.
Print Assumptions ArithmeticSuccessorCodeBounds.variable.
