(** Fixed query bounds and literal equality transport for counted standard
    reduction. A field bound is separate from the auxiliary table carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHeadPathProgram ArithmeticStandardProgram.
Module ArithmeticStandardBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition limit N:=ArithmeticStandardProgram.query N N N N.
Lemma limit_rename N f : rename_term f (limit N)=limit (rename_term f N).
Proof. unfold limit,ArithmeticStandardProgram.query;rewrite invoke_rename;reflexivity. Qed.
Lemma limit_subst N f : subst_term f (limit N)=limit (subst_term f N).
Proof. unfold limit,ArithmeticStandardProgram.query;rewrite invoke_subst;reflexivity. Qed.
Definition source_cover G N V (HC:derives G (Le (limit N) V)) : derives G (Le N V).
Proof. eapply transitive;[exact (call_field G Context [N;N;N;N] 0)|exact HC]. Defined.
Definition head_bound G N V n t j u (HC:derives G (Le (limit N) V))
 (BN:derives G (Le n N)) (BT:derives G (Le t N)) (BJ:derives G (Le j N)) (BU:derives G (Le u N)) :
 derives G (Le (ArithmeticStandardProgram.query n t j u) V).
Proof.
 eapply transitive;[|exact HC].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact BN|apply pair_monotone;[exact BT|
 apply pair_monotone;[exact BJ|apply pair_monotone;[exact BU|apply reflexive]]]]].
Defined.
Definition transport G V S n t j u k s i v (EN:derives G (Eq n k)) (ET:derives G (Eq t s))
 (EJ:derives G (Eq j i)) (EU:derives G (Eq u v)) (HF:derives G (ArithmeticStandardProgram.fact V S n t j u)) :
 derives G (ArithmeticStandardProgram.fact V S k s i v).
Proof. eapply ArithmeticFactTransport.transport;[|exact HF].
 split;[exact EN|split;[exact ET|split;[exact EJ|split;[exact EU|exact tt]]]]. Defined.
Definition successor_count G h i k j (HJ:derives G (Eq (Add h (Add i k)) j)) :
 derives G (Eq (Add (Succ h) (Add i k)) (Succ j)).
Proof. eapply transitivity;[apply left_successor|apply successor;exact HJ]. Defined.
End ArithmeticStandardBounds.
Print Assumptions ArithmeticStandardBounds.head_bound.
Print Assumptions ArithmeticStandardBounds.transport.
