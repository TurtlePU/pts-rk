(** Explicit query bounds and equality transport for the bounded trace graph.
    The source certificate is retained literally. No trace is assumed here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax
 ArithmeticPairEnvelope ArithmeticStructuralCallBounds ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax
 ArithmeticFactTransport ArithmeticReadbackTraceProgram.
Module ArithmeticReadbackTraceCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticReadbackTraceProgram.ArithmeticReadbackTraceProgram.
Definition limit V e:=Add (query true e V V V V) (query false e V V V V).
Lemma limit_rename V e f : rename_term f (limit V e)=limit (rename_term f V) (rename_term f e).
Proof. unfold limit,query;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma limit_subst V e f : subst_term f (limit V e)=limit (subst_term f V) (subst_term f e).
Proof. unfold limit,query;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Definition head_bound G normal V W e n t d u (HC:derives G (Le (limit V e) W))
 (HN:derives G (Le n V)) (HT:derives G (Le t V)) (HD:derives G (Le d V)) (HU:derives G (Le u V)) :
 derives G (Le (query normal e n t d u) W).
Proof.
 eapply transitive;[|exact HC]. eapply transitive with (t:=query normal e V V V V).
 - apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|]].
   apply pair_monotone;[exact HN|apply pair_monotone;[exact HT|apply pair_monotone;[exact HD|apply pair_monotone;[exact HU|apply reflexive]]]].
 - destruct normal;[apply extend_right|apply extend_left].
Defined.
Definition actual_head G normal V W T e n t d u (HC:derives G (Le (limit V e) W))
 (HF:derives G (ArithmeticCheckerFacts.fact T (Succ V)
 (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;d;u])) :
 derives G (Le (query normal e n t d u) W).
Proof.
 eapply head_bound;[exact HC| | | |];apply reflects;
 first [exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;d;u] 0 HF)|
  exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;d;u] 1 HF)|
  exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;d;u] 2 HF)|
  exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;d;u] 3 HF)].
Defined.
Definition smaller G e x y (HX:derives G (Le x y)) (HY:derives G (envelope e y)) : derives G (envelope e x).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HX|exact HY]. Defined.
Definition transport G normal V H e n t d u k s c v
 (EN:derives G (Eq n k)) (ET:derives G (Eq t s)) (ED:derives G (Eq d c)) (EU:derives G (Eq u v))
 (HF:derives G (fact V H normal e n t d u)) : derives G (fact V H normal e k s c v).
Proof.
 eapply ArithmeticFactTransport.transport;[|exact HF].
 split;[apply eq_reflexivity|split;[exact EN|split;[exact ET|split;[exact ED|split;[exact EU|exact tt]]]]].
Defined.
Definition equal_head G normal W e n t d u k s c v
 (EN:derives G (Eq n k)) (ET:derives G (Eq t s)) (ED:derives G (Eq d c)) (EU:derives G (Eq u v))
 (HB:derives G (Le (query normal e k s c v) W)) : derives G (Le (query normal e n t d u) W).
Proof.
 eapply left_equality;[apply symmetry;apply call_equal|exact HB].
 split;[apply eq_reflexivity|split;[exact EN|split;[exact ET|split;[exact ED|split;[exact EU|exact tt]]]]].
Defined.
End ArithmeticReadbackTraceCarrier.
Print Assumptions ArithmeticReadbackTraceCarrier.actual_head.
Print Assumptions ArithmeticReadbackTraceCarrier.transport.
