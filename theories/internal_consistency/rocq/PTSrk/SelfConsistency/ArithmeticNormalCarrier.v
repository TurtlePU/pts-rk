(** A uniform polynomial carrier for the two normal-form output queries.
    The source fields are bounded by literal guarded readback facts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
  ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds
  ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax.
Module ArithmeticNormalCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax.
Definition limit V:=Add (query Normal [V;V]) (query AtomicNormal [V;V]).
Lemma limit_rename V f : rename_term f (limit V)=limit (rename_term f V).
Proof. unfold limit,query;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma limit_subst V s : subst_term s (limit V)=limit (subst_term s V).
Proof. unfold limit,query;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Definition field_limit G normal V k v (HK:derives G (Le k V)) (HV:derives G (Le v V)) :
  derives G (Le (query (normal_op normal) [k;v]) (limit V)).
Proof.
  eapply transitive with (t:=query (normal_op normal) [V;V]).
  - apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HK|apply pair_monotone;[exact HV|apply reflexive]]].
  - destruct normal;[apply extend_right|apply extend_left].
Defined.
Definition image_bound G normal V W T k t d v (HC:derives G (Le (limit V) W))
  (HF:derives G (fact T (Succ V) (slot (op normal)) [k;t;d;v])) :
  derives G (Le (query (normal_op normal) [k;v]) W).
Proof. eapply transitive;[apply field_limit|exact HC];apply reflects;
  first [exact (field_bound G T (Succ V) (slot (op normal)) [k;t;d;v] 0 HF)
        |exact (field_bound G T (Succ V) (slot (op normal)) [k;t;d;v] 3 HF)]. Defined.
Definition equal_bound G normal W k v n t (HK:derives G (Eq k n)) (HV:derives G (Eq v t))
  (HB:derives G (Le (query (normal_op normal) [n;t]) W)) :
  derives G (Le (query (normal_op normal) [k;v]) W).
Proof. eapply left_equality;[apply symmetry;apply call_two_equal;[exact HK|exact HV]|exact HB]. Defined.
End ArithmeticNormalCarrier.
Print Assumptions ArithmeticNormalCarrier.image_bound.
Print Assumptions ArithmeticNormalCarrier.equal_bound.
