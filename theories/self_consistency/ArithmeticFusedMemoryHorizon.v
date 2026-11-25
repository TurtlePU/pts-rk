(** Two ticks pay for entering and leaving the captured call. Reserving
    them at every strict source row adds exactly one tick per row and two
    ticks at the root to the previously selected physical duration. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionOrder
 ArithmeticAdditionAssociativity ArithmeticSuccessorDeductions ArithmeticMultiplicationLaws
 ArithmeticHereditaryNormalSetup ArithmeticTypingRowDescent ArithmeticFusedFutureWindow
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice ArithmeticFusedSourceRange ArithmeticFusedApplicationRange.
Module ArithmeticFusedMemoryHorizon.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation twice t:=(Succ (Succ t)).
Local Abbreviation slots:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation reserve:=ArithmeticFusedSourceRange.reserve.
Local Abbreviation root_time:=ArithmeticFusedFutureBinderChoice.source.
Definition step O:=Succ (normal_bound O).
Definition reach S O e:=reserve (Add (twice (normal_bound O)) e) (step O) (slots S).
Definition horizon S O e:=Add (root_time S) (reach S O e).
Lemma left_two G x y:derives G (Eq (Add (twice x) y) (twice (Add x y))).
Proof. eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticEquality.successor,ArithmeticSuccessorDeductions.left_successor. Defined.
Lemma right_two G x y:derives G (Eq (Add x (twice y)) (twice (Add x y))).
Proof. eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
 apply ArithmeticEquality.successor,arithmetic,addition_successor. Defined.
Definition extra G S O e:derives G (Eq (horizon S O e)
 (twice (Add (ArithmeticFusedApplicationRange.initial_duration S O e) (slots S)))).
Proof.
 unfold horizon,reach,step,ArithmeticFusedApplicationRange.initial_duration,ArithmeticFusedApplicationRange.initial_reach,
 ArithmeticFusedSourceRange.reserve.
 eapply ArithmeticEquality.transitivity;[apply addition_right;apply addition;
   [apply left_two|apply ArithmeticMultiplicationLaws.successor_left]|].
 eapply ArithmeticEquality.transitivity;[apply addition_right,left_two|].
 eapply ArithmeticEquality.transitivity;[apply right_two|].
 apply ArithmeticEquality.successor,ArithmeticEquality.successor.
 eapply ArithmeticEquality.transitivity;[apply addition_right,symmetry,ArithmeticAdditionAssociativity.associative|].
 apply symmetry,ArithmeticAdditionAssociativity.associative.
Defined.
Definition physical G s v O e (root:passed v=Zero) (chosen:duration s=horizon (origin s) O e)
 (started:derives G (start s v)):derives G (ArithmeticFusedFutureWindow.result s v (reach (origin s) O e)).
Proof.
 eapply ArithmeticFusedFutureWindow.construct;[exact started|].
 rewrite root,chosen;eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply ArithmeticDigitBounds.extend_left].
Defined.
End ArithmeticFusedMemoryHorizon.
Print Assumptions ArithmeticFusedMemoryHorizon.extra.
Print Assumptions ArithmeticFusedMemoryHorizon.physical.
