(** One increase in the original proof index pays for six regenerated pairs:
    four list cells, the rule instance and the conclusion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationOrder ArithmeticNumeralDeductions
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticPairDeductions
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticRawExponentBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Local Abbreviation base e := (ArithmeticNumericEnvelopes.ambient (Add (numeral 26) e)).
Definition budget e s := ArithmeticRawExponentBudget.exponent Zero (base e) (Mul (numeral 3) s).
Lemma mono G e s t (h:derives G (Le s t)) : derives G (Le (budget e s) (budget e t)).
Proof. apply ArithmeticRawExponentBudget.monotone,ArithmeticMultiplicationOrder.right_monotone,h. Qed.
Lemma small G e s : derives G (Le (numeral 5) (budget e s)).
Proof. apply ArithmeticRawExponentBudget.small. Qed.
Lemma nil_fits G e s : derives G (envelope (budget e s) (atom GEmpty)).
Proof.
 apply ArithmeticRawExponentBudget.input. change (derives G (envelope (base e) (numeral 26))).
 eapply enlarge;[apply ArithmeticNumericSlack.ambient_monotone,ArithmeticAdditionCancellation.extend_right|].
 apply ArithmeticNumericEnvelopes.value_envelope.
Qed.
Lemma six G e s : derives G (Le (level 6 (budget e s)) (budget e (Succ s))).
Proof.
 unfold budget. set (a:=Mul (numeral 3) s).
 assert (eqs:derives G (Eq (Succ (Succ (Succ a))) (Mul (numeral 3) (Succ s)))).
 { eapply transitivity;[|apply symmetry,arithmetic,multiplication_successor].
   unfold a. apply symmetry. cbn [numeral].
   eapply transitivity;[apply arithmetic,addition_successor|].
   apply successor. eapply transitivity;[apply arithmetic,addition_successor|].
   apply successor. eapply transitivity;[apply arithmetic,addition_successor|].
   apply successor,arithmetic,addition_zero. }
 eapply transitive;[|apply ArithmeticRawExponentBudget.monotone;apply right_equality with (t:=Succ (Succ (Succ a)));[exact eqs|apply reflexive]].
 eapply transitive;[apply (level_monotone 4),ArithmeticRawExponentBudget.binary_step|].
 eapply transitive;[apply (level_monotone 2),ArithmeticRawExponentBudget.binary_step|].
 apply ArithmeticRawExponentBudget.binary_step.
Qed.
Lemma level_le k l (h:k<=l) G e:derives G(Le(level k e)(level l e)).
Proof. revert k h;induction l as [|l ih];intros k h;[replace k with 0 by lia;apply reflexive|].
 destruct (Nat.eq_dec k (S l)) as [->|ne];[apply reflexive|].
 eapply transitive;[apply ih;lia|apply next_increases]. Qed.
Lemma list_fits xs G e (z:derives G (envelope e (atom GEmpty))) (fields:field_envelopes G e xs):
 derives G (envelope (level (length xs) e) (codes xs)).
Proof. induction xs as [|x xs ih];[exact z|]. apply pair_envelope.
 - eapply enlarge;[apply level_increases|exact (fst fields)].
 - apply ih,(snd fields).
Qed.
Definition node j r cs := pair_term j (pair_term r (codes cs)).
Theorem rebuilt G e s j r cs (arity:length cs<=4)
 (hj:derives G (envelope (budget e s) j)) (hr:derives G (envelope (budget e s) r))
 (children:field_envelopes G (budget e s) cs):
 derives G (envelope (budget e (Succ s)) (node j r cs)).
Proof.
 eapply enlarge;[apply six|]. unfold node. apply pair_envelope.
 - eapply enlarge;[apply (level_increases 5)|exact hj].
 - apply pair_envelope.
   + eapply enlarge;[apply (level_increases 4)|exact hr].
   + eapply enlarge;[exact (level_le (length cs) 4 arity G (budget e s))|apply list_fits;[apply nil_fits|exact children]].
Qed.

Definition limit e h:=Exp (level 3 (budget e h)).
Definition room e W h:=Le (limit e (Succ h)) W.
Lemma raw G V h x (cap:derives G (Le x V)):derives G (envelope (budget V h) x).
Proof. apply ArithmeticRawExponentBudget.input. eapply ArithmeticRawExponentBudget.code_smaller;[exact cap|].
 eapply enlarge;[apply ArithmeticNumericSlack.ambient_monotone,ArithmeticDigitBounds.extend_left|apply ArithmeticNumericEnvelopes.value_envelope].
Qed.
Lemma paid G e h k t (levels:k<=6)(cost:derives G(envelope(level k(budget e h))t)):
 derives G(envelope(budget e (Succ h))t).
Proof. eapply enlarge;[|exact cost]. eapply transitive;[exact (level_le k 6 levels _ _)|apply six]. Qed.
Lemma head_room G V W h op x y (space:derives G(room V W h))
 (hx:derives G(envelope(budget V (Succ h))x))(hy:derives G(envelope(budget V (Succ h))y)):
 derives G(Le(invoke op [x;y]) W).
Proof. eapply transitive;[apply call_bound;[apply small|exact (hx,(hy,tt))]|exact space]. Qed.
Print Assumptions rebuilt.
