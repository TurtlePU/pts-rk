(** A shared bound for both normal-form query kinds. It decreases through
    either child, including the changed scope beneath a binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticStructuralCallBounds
  ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax.
Module ArithmeticNormalCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax.
Definition both_head n t:=Add (query Normal [n;t]) (query AtomicNormal [n;t]).
Lemma both_rename n t f : rename_term f (both_head n t)=both_head (rename_term f n) (rename_term f t).
Proof. unfold both_head,query;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma both_subst n t s : subst_term s (both_head n t)=both_head (subst_term s n) (subst_term s t).
Proof. unfold both_head,query;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Definition kind_bound G normal n t : derives G (Le (query (normal_op normal) [n;t]) (both_head n t)).
Proof. destruct normal;[apply extend_right|apply extend_left]. Defined.
Definition first_head G q n a b : derives G (Le (both_head n a) (both_head n (binary (tag q) a b))).
Proof. apply ArithmeticAdditionOrder.monotone;apply first_call. Defined.
Definition second_head G q n a b : derives G (Le (both_head (next q n) b) (both_head n (binary (tag q) a b))).
Proof. apply ArithmeticAdditionOrder.monotone;apply second_call. Defined.
Definition both_equal G n t u (HE:derives G (Eq t u)) : derives G (Eq (both_head n t) (both_head n u)).
Proof. apply addition;apply ArithmeticCallCongruence.ArithmeticCallCongruence.call_two_equal;[apply eq_reflexivity|exact HE|apply eq_reflexivity|exact HE]. Defined.
Definition equal_bound G V n t u (HE:derives G (Eq t u)) (HB:derives G (Le (both_head n u) V)) :
  derives G (Le (both_head n t) V).
Proof. eapply left_equality;[apply symmetry;apply both_equal;exact HE|exact HB]. Defined.
End ArithmeticNormalCallBounds.
Print Assumptions ArithmeticNormalCallBounds.first_head.
Print Assumptions ArithmeticNormalCallBounds.second_head.
Print Assumptions ArithmeticNormalCallBounds.equal_bound.
