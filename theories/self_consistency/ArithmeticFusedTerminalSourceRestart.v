(** A retained typing initializes its own original finite row pool. Compare
    the full stage demand with the charge actually prepaid for one capture. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticHereditaryNormalSetup
 ArithmeticNormalizedProgram ArithmeticTypedEnvironmentSyntax ArithmeticTypingRowDescent ArithmeticFusedCapturedMemory
 ArithmeticFusedSourceRange ArithmeticFusedMemoryActivation.
Module ArithmeticFusedTerminalSourceRestart.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ListNotations.
Local Abbreviation N:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation charge:=ArithmeticFusedMemoryActivation.charge.
Local Abbreviation reserve:=ArithmeticFusedSourceRange.reserve.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation two:=(Succ one).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition initialize G O K P Q m tick n D u V q k C E t B
 (model:derives G (ArithmeticHereditaryNormalSetup.conditions O))
 (retained:derives G (ArithmeticFusedCapturedMemory.origin_point O K P Q m tick n D u V q k C E t B)):
 derives G (ArithmeticTypingRowDescent.result false O (N O)
   (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [k;C;t;B])).
Proof. apply ArithmeticTypingRowDescent.from_typing;[exact model|field retained]. Defined.

Local Definition one_plus G n:derives G (Eq (Add one n) (Succ n)).
Proof. eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|].
 apply successor,ArithmeticAdditionOrder.left_zero. Defined.

Definition positive_grade G O g (positive:derives G (Le one g)):
 derives G (Not (Le (Add g (N O)) (N O))).
Proof.
 assert (step:derives G (Le (Succ (N O)) (Add g (N O)))).
 { eapply left_equality;[apply one_plus|apply ArithmeticAdditionOrder.left_monotone,positive]. }
 apply imp_intro;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[apply under;exact step|apply here].
Defined.

(** One unit per original row fits, including the entire public window. *)
Definition unit_credit G O e:derives G (Le (reserve e Zero (N O)) (Add (charge O) e)).
Proof.
 unfold reserve;eapply right_equality;[apply ArithmeticAdditionOrder.commutative|].
 apply ArithmeticAdditionOrder.right_monotone.
 eapply left_equality with (s:=N O).
 - apply symmetry;eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right].
 - apply successor_right,reflexive.
Defined.

Definition full_price G O M e (positive:derives G (Le one M)) (two_rows:derives G (Le two (N O))):
 derives G (Not (Le (reserve e M (N O)) (Add (charge O) e))).
Proof.
 pose (n:=N O).
 assert (paid:derives G (Le n (Mul M n))).
 { eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|].
   eapply right_equality;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationOrder.right_monotone,positive]. }
 assert (strict:derives G (Le (Succ (charge O)) (Mul (Succ M) n))).
 { eapply left_equality with (s:=Add two n).
   - eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply successor,one_plus].
   - eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.successor_left|].
     apply ArithmeticAdditionOrder.left_monotone;eapply transitive;[exact two_rows|exact paid]. }
 assert (whole:derives G (Le (Succ (Add (charge O) e)) (reserve e M n))).
 { eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|].
   unfold reserve;eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionOrder.left_monotone,strict]. }
 apply imp_intro;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[apply under;exact whole|apply here].
Defined.
End ArithmeticFusedTerminalSourceRestart.
Print Assumptions ArithmeticFusedTerminalSourceRestart.initialize.
Print Assumptions ArithmeticFusedTerminalSourceRestart.positive_grade.
Print Assumptions ArithmeticFusedTerminalSourceRestart.unit_credit.
Print Assumptions ArithmeticFusedTerminalSourceRestart.full_price.
