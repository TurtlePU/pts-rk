From Stdlib Require Import List Lia.
From ObserverExpansion Require Export BankSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticQuoteSlack
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticNumeralDeductions ArithmeticExponentLaws.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Lemma small_input G B i x (h:derives G(Le x B)):derives G(budget B i x).
Proof. apply ArithmeticRawExponentBudget.input. unfold envelope.
 eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact h|apply ArithmeticNumeralDeductions.order;exact (ltac:(lia):16<=64)]|
 apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. Qed.
Lemma constant G B i t:derives G(budget B i (ArithmeticCheckerProgram.atom t)).
Proof. apply ArithmeticQuoteSlack.literal;[pose proof(tag_bound t);lia|].
 eapply transitive;[apply ArithmeticQuoteSlack.base_small|apply ArithmeticRawExponentBudget.weight_lower]. Qed.
Lemma pair_step G B i x y (hx:derives G(budget B i x)) (hy:derives G(budget B i y)):
 derives G(budget B (Succ i) (pair_term x y)).
Proof. eapply enlarge;[|apply pair_envelope;[exact hx|exact hy]].
 eapply transitive;[apply next_increases|apply ArithmeticRawExponentBudget.binary_step]. Qed.
Lemma lift G B i j x (h:derives G(Le i j))(old:derives G(budget B i x)): derives G(budget B j x).
Proof. eapply enlarge;[apply ArithmeticRawExponentBudget.monotone;exact h|exact old]. Qed.
Lemma fits_limit G B i x (h:derives G(Le i(Succ B)))(old:derives G(budget B i x)):derives G(Le x (limit B)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(lift _ _ _ _ _ h old)]. Qed.
Lemma raw_fit G B x (h:derives G(Le x B)):derives G(Le x(limit B)).
Proof. eapply fits_limit;[apply reflexive|apply small_input;exact h]. Qed.
