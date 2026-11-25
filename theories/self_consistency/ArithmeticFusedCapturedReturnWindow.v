(** Charge a shifted captured evaluation to the extra window selected for
    the application operands. Its public continuation may spend every
    advertised tick and still leave the captured observer's reserve. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow ArithmeticFusedMemoryPremise ArithmeticFusedMemoryActivation
 ArithmeticFusedCapturedIndexCall.
Module ArithmeticFusedCapturedReturnWindow.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation charge:=ArithmeticFusedMemoryActivation.charge.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].
Definition swap_inside G d a e:derives G (Eq (Add d (Add a e)) (Add a (Add d e))).
Proof. eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 eapply ArithmeticEquality.transitivity;[apply addition;[apply ArithmeticAdditionOrder.commutative|apply eq_reflexivity]|
   apply ArithmeticAdditionAssociativity.associative].
Defined.
Definition allowance O s v d e':=And
 (Le (Add (Add (passed v) d) (Add (charge O) e')) (duration s))
 (And (Le (Succ (Add (Succ (Add (tick v) d)) (normal_bound O))) (duration s))
 (Le (normal_bound O) (Add (charge O) e'))).
Definition reserve G O s v e d e' (clock:tick v=passed v)
 (span:derives G (Le (Add (passed v) (Add (charge O) e)) (duration s)))
 (paid:derives G (Le (Add d e') e)):derives G (allowance O s v d e').
Proof.
 assert (newspan:derives G (Le (Add (Add (passed v) d) (Add (charge O) e')) (duration s))).
 { eapply left_equality with (s:=Add (passed v) (Add (charge O) (Add d e'))).
   - apply symmetry;eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|].
     apply addition_right,swap_inside.
   - eapply transitive;[do 2 apply ArithmeticAdditionOrder.right_monotone;exact paid|exact span]. }
 apply and_intro;[exact newspan|apply and_intro].
 - rewrite clock;eapply left_equality with (s:=Add (Add (passed v) d) (charge O)).
   + unfold charge;eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
     apply ArithmeticEquality.successor;eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
     apply symmetry,left_successor.
   + eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionCancellation.extend_right|exact newspan].
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];do 2 apply successor_right;apply reflexive.
Defined.
(** This is the paid child witness returned by MemoryPremise.window_operands
    at p=charge O. Both operands used the same selected insertion table. *)
Definition selected G O s v e seed g f T t A I d e' (clock:tick v=passed v)
 (operands:derives G (ArithmeticFusedMemoryPremise.selected O s v (Add (charge O) e) seed g f T t A I))
 (tail:derives G (Le (Add d e') e)):derives G (allowance O s v d e').
Proof. eapply reserve;[exact clock|field (and_right _ _ _ (and_left _ _ _ operands))|exact tail]. Defined.
Definition endpoint G O s v e seed g f T t A I (clock:tick v=passed v)
 (operands:derives G (ArithmeticFusedMemoryPremise.selected O s v (Add (charge O) e) seed g f T t A I)):
 derives G (allowance O s v e Zero).
Proof. eapply selected;[exact clock|exact operands|].
 eapply left_equality;[apply symmetry,arithmetic,addition_zero|apply reflexive].
Defined.
(** A call really does require spare physical time. The contracted public
    endpoint above has this reserve even when its residual advertised reach
    is zero. *)
Definition required G O S s v q k C E t A (h:derives G
 (ArithmeticFusedCapturedIndexCall.inputs false Zero O S s v q k C E t A)):
 derives G (Le (Succ (passed v)) (duration s)).
Proof.
 assert (st:derives G (start s v)) by (field (and_right _ _ _ h)).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))) as frame0.
 assert (pt:derives G (Le (passed v) (tick v))) by (field frame0).
 assert (duration0:derives G (Le (Succ (Add (Succ (tick v)) (normal_bound O))) (duration s))) by (field (and_right _ _ _ h)).
 eapply transitive;[apply successor_monotone;exact pt|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[apply successor_right,reflexive|exact duration0].
Defined.
Definition exhausted G O S s v q k C E t A (spent:derives G (Le (duration s) (passed v)))
 (h:derives G (ArithmeticFusedCapturedIndexCall.inputs false Zero O S s v q k C E t A)):derives G Bot.
Proof. eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[exact (required _ _ _ _ _ _ _ _ _ _ _ h)|exact spent].
Defined.
End ArithmeticFusedCapturedReturnWindow.
Print Assumptions ArithmeticFusedCapturedReturnWindow.selected.
Print Assumptions ArithmeticFusedCapturedReturnWindow.exhausted.
