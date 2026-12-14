(** A common finite budget for a path containing at most H actual
    substitutions or sweeps. The action word occupies H fixed-width digits. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticMultiplicationOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticStructuralCallBounds ArithmeticOccurrenceRoutes ArithmeticTableAppend.
Module ArithmeticOccurrenceRouteBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOccurrenceRoutes.ArithmeticOccurrenceRoutes.
Definition width z:=code z z z.
Definition short z d w:=Le (Succ w)(Exp(Mul (width z) d)).
Definition cells z H:=Add z (Add (width z)(Add H (Exp(Mul (width z) H)))).
Definition whole z H:=let U:=cells z H in query U U U U U U U U U.
Definition storage z H W:=Add (whole z H) W.
Definition reserve (p:nat->term) z H:=And (Le (whole z H)(p 0))(Le (p 3)(p 0)).
Definition digit G z k x a (K:derives G (Le k z))(X:derives G (Le x z))(A:derives G (Le a z)):derives G (Le (Succ(code k x a))(Exp(width z))).
Proof. eapply (transitive G _ (Succ(width z)));[apply successor_monotone;unfold width,code;apply successor_monotone;unfold invoke;cbn [tuple_term];repeat first [exact K|exact X|exact A|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]|apply ArithmeticExponentLaws.lower]. Defined.
Definition empty G z:derives G (short z Zero Zero).
Proof. apply ArithmeticDigitBounds.positive. Defined.
Definition passed G z d w (S:derives G (short z d w)):derives G (short z (Succ d) w).
Proof. eapply transitive;[exact S|apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_right,reflexive]. Defined.
Definition substituted G z d w k x a (S:derives G (short z d w))(K:derives G (Le k z))(X:derives G (Le x z))(A:derives G (Le a z)):derives G (short z (Succ d) (append (width z) d w k x a)).
Proof. eapply ArithmeticTableAppend.append_range;[exact S|apply digit;assumption]. Defined.
Definition small G z H v (V:derives G (Le v z)):derives G (Le v (cells z H)).
Proof. eapply transitive;[exact V|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition radix G z H:derives G (Le (width z)(cells z H)).
Proof. eapply (transitive G _ (Add (width z)(Add H (Exp(Mul (width z) H)))));[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition time G z H d (V:derives G (Le d H)):derives G (Le d (cells z H)).
Proof. eapply transitive;[exact V|];eapply (transitive G _ (Add H (Exp(Mul (width z) H))));[apply ArithmeticAdditionCancellation.extend_right|];eapply (transitive G _ (Add (width z)(Add H (Exp(Mul (width z) H)))));apply ArithmeticDigitBounds.extend_left. Defined.
Definition word G z H d w (D:derives G (Le d H))(S:derives G (short z d w)):derives G (Le w (cells z H)).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact S|];eapply (transitive G _ (Exp(Mul (width z) H)));[apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone;exact D|];eapply (transitive G _ (Add H (Exp(Mul (width z) H))));[apply ArithmeticDigitBounds.extend_left|];eapply (transitive G _ (Add (width z)(Add H (Exp(Mul (width z) H)))));apply ArithmeticDigitBounds.extend_left. Defined.
Definition local G p z H x (R:derives G (reserve p z H))(X:derives G (Le x (cells z H))):derives G (Le x (p 0)).
Proof. eapply transitive;[exact X|];eapply transitive;[exact (ArithmeticCallBounds.call_field G Tree (repeat (cells z H) 9) 0)|eapply and_left;exact R]. Defined.
Definition head G p z H d w m t l n u a (R:derives G (reserve p z H))(D:derives G (Le d H))(S:derives G (short z d w))
 (F:forall i,derives G (Le (nth i [m;t;l;n;u;a] Zero) z)):derives G (Le (query (width z)d w m t l n u a)(p 0)).
Proof. eapply transitive;[|eapply and_left;exact R];unfold whole,query,invoke;cbn [tuple_term];repeat first [apply reflexive|apply radix|apply time;exact D|eapply word;[exact D|exact S]|eapply small;first [exact (F 0)|exact (F 1)|exact (F 2)|exact (F 3)|exact (F 4)|exact (F 5)]|apply ArithmeticStructuralCallBounds.pair_monotone]. Defined.
End ArithmeticOccurrenceRouteBudget.
Print Assumptions ArithmeticOccurrenceRouteBudget.head.
