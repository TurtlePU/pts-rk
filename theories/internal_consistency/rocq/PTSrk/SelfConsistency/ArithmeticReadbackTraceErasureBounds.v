(** Fixed target capacity and literal equality transport for trace erasure.
    The old external normal table and the new query carrier are separate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax
 ArithmeticStructuralCallBounds ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax
 ArithmeticFactTransport ArithmeticRelativeModelCarrier ArithmeticEnvironmentInsertionBounds ArithmeticReadbackTraceProgram.
Module ArithmeticReadbackTraceErasureBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax.
Definition limit V:=Add (query ReadN [V;V;V;V]) (query ReadA [V;V;V;V]).
Lemma limit_rename V f : rename_term f (limit V)=limit (rename_term f V).
Proof. unfold limit,query;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma limit_subst V f : subst_term f (limit V)=limit (subst_term f V).
Proof. unfold limit,query;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Definition head_bound G normal V W n t d u (HC:derives G (Le (limit V) W))
 (HN:derives G (Le n V)) (HT:derives G (Le t V)) (HD:derives G (Le d V)) (HU:derives G (Le u V)) :
 derives G (Le (query (op normal) [n;t;d;u]) W).
Proof.
 eapply transitive;[|exact HC]. eapply transitive with (t:=query (op normal) [V;V;V;V]).
 - apply pair_monotone;[apply reflexive|].
   apply pair_monotone;[exact HN|apply pair_monotone;[exact HT|apply pair_monotone;[exact HD|apply pair_monotone;[exact HU|apply reflexive]]]].
 - destruct normal;[apply extend_right|apply extend_left].
Defined.
Definition actual_head G normal V W H e n t d u (HC:derives G (Le (limit V) W))
 (HF:derives G (ArithmeticReadbackTraceProgram.fact V H normal e n t d u)) :
 derives G (Le (query (op normal) [n;t;d;u]) W).
Proof.
 eapply head_bound;[exact HC| | | |];apply reflects;
 first [exact (field_bound G H (Succ V) (ArithmeticReadbackTraceProgram.slot normal) [e;n;t;d;u] 1 HF)|
  exact (field_bound G H (Succ V) (ArithmeticReadbackTraceProgram.slot normal) [e;n;t;d;u] 2 HF)|
  exact (field_bound G H (Succ V) (ArithmeticReadbackTraceProgram.slot normal) [e;n;t;d;u] 3 HF)|
  exact (field_bound G H (Succ V) (ArithmeticReadbackTraceProgram.slot normal) [e;n;t;d;u] 4 HF)].
Defined.
Definition transport G normal W U n t d u k s c v
 (EN:derives G (Eq n k)) (ET:derives G (Eq t s)) (ED:derives G (Eq d c)) (EU:derives G (Eq u v))
 (HF:derives G (fact U (Succ W) (op normal) [n;t;d;u])) : derives G (fact U (Succ W) (op normal) [k;s;c;v]).
Proof. eapply ArithmeticFactTransport.transport;[|exact HF].
 split;[exact EN|split;[exact ET|split;[exact ED|split;[exact EU|exact tt]]]]. Defined.
Definition equal_head G normal W n t d u k s c v
 (EN:derives G (Eq n k)) (ET:derives G (Eq t s)) (ED:derives G (Eq d c)) (EU:derives G (Eq u v))
 (HB:derives G (Le (query (op normal) [k;s;c;v]) W)) : derives G (Le (query (op normal) [n;t;d;u]) W).
Proof. eapply left_equality;[apply symmetry;apply call_equal|exact HB].
 split;[exact EN|split;[exact ET|split;[exact ED|split;[exact EU|exact tt]]]]. Defined.
Definition export G N W R m T U operation xs
 (MT:derives G (model N R m T (Succ N))) (MU:derives G (model W R m U (Succ W)))
 (HC:derives G (Le N W)) (HF:derives G (fact T (Succ N) operation xs)) : derives G (fact U (Succ W) operation xs).
Proof. eapply ArithmeticRelativeModelCarrier.normalized_fact;
 [exact HC|apply reflexive|apply ArithmeticEnvironmentInsertionBounds.same_external|exact MT|exact MU|exact HF]. Defined.
End ArithmeticReadbackTraceErasureBounds.
Print Assumptions ArithmeticReadbackTraceErasureBounds.actual_head.
Print Assumptions ArithmeticReadbackTraceErasureBounds.export.
