(** Compose a real substitution on the processed operator with prices on
    the OLD application slots. The multiplier is shared across all hits. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticDigitBounds
 ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticSuccessorDeductions ArithmeticExponentLaws
 ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticPairDeductions ArithmeticNumeralDeductions ArithmeticStructuralCallBounds.
From ManuscriptArithmeticEquations Require EquationRows.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Import Physical Rewrite Double Nested Pricing Writes Hit.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation Q:=Double.ceiling. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition factor B:=Add(numeral 8)(Succ B).
Definition weight B key:=Mul(factor B)(Succ key).
Definition ticket B key t:=Le t(Q(weight B key)).
Lemma suffix_codes G pre tail:derives G(Le(codes tail)(codes(pre++tail))).
Proof. induction pre as [|x xs h];[apply reflexive|]. eapply transitive;[exact h|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Qed.
Lemma sibling_mass G a g A T f u p q:derives G(Le(Add(Succ q)(Mul(numeral 8)(Succ p)))(Succ(Hit.whole a g A T f u p q))).
Proof.
 pose(t:=codes[q]);pose(s:=Add p t).
 assert(t9:derives G(Le(numeral 9)t)).
 { eapply transitive;[|exact(ArithmeticPairDeductions.tag_bound G q (atom GEmpty))]. apply ArithmeticNumeralDeductions.order;lia. }
 assert(pos:derives G(Le(Succ Zero)t)).
 { eapply transitive;[|exact t9];change(derives G(Le(numeral 1)(numeral 9)));apply ArithmeticNumeralDeductions.order;lia. }
 assert(ps:derives G(Le(Succ p)s)).
 { eapply left_equality;[apply ArithmeticExponentLaws.addition_one|apply ArithmeticAdditionOrder.right_monotone,pos]. }
 assert(qs:derives G(Le(Succ q)s))by(eapply transitive;[exact(ArithmeticPairDeductions.left_bound G q(atom GEmpty))|apply ArithmeticDigitBounds.extend_left]).
 eapply transitive with(t:=Add s(Mul(numeral 8)s));[apply ArithmeticAdditionOrder.monotone;[exact qs|apply ArithmeticMultiplicationOrder.right_monotone,ps]|].
 eapply transitive with(t:=Mul s s).
 - eapply left_equality with(s:=Mul(numeral 9)s).
   + eapply transitivity;[exact(ArithmeticMultiplicationLaws.successor_left G(numeral 8)s)|apply ArithmeticAdditionOrder.commutative].
   + apply ArithmeticProductComparison.left_monotone;eapply transitive;[exact t9|apply ArithmeticDigitBounds.extend_left].
 - apply successor_right;eapply transitive with(t:=codes[p;q]).
   + change(derives G(Le(Mul s s)(pair_term p t)));unfold pair_term;eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
   + eapply transitive;[exact(suffix_codes G [a;g;A;T;f;u][p;q])|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Lemma combine G B a g A T f u p q:derives G(Le(Double.score(weight B q)(weight B p))(weight B(Hit.whole a g A T f u p q))).
Proof. unfold Double.score,weight.
 eapply left_equality with(s:=Mul(factor B)(Add(Succ q)(Mul(numeral 8)(Succ p)))).
 - eapply transitivity;[apply ArithmeticMultiplicationLaws.distribute_right|]. apply addition_right.
   eapply transitivity;[apply symmetry,ArithmeticMultiplicationLaws.associative|].
   eapply transitivity;[apply multiplication_left,ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.associative].
 - apply ArithmeticMultiplicationOrder.right_monotone,sibling_mass.
Qed.
Lemma raw G B q:derives G(ticket B q B).
Proof. unfold ticket;eapply transitive;[|apply(ArithmeticTermTowerBounds.increasing 2)].
 eapply transitive with(t:=factor B).
 - eapply transitive;[apply successor_right,reflexive|apply ArithmeticDigitBounds.extend_left].
 - eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|].
   apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone,zero.
Qed.
Theorem fired G X K B p q proc_op arg body w a g A T f u
 (model:derives G(Rewrite.table X K))(op_cost:derives G(ticket B p proc_op))(arg_cost:derives G(ticket B q arg))
 (physical:derives G(Le body proc_op))(trace:derives G(Rewrite.row X K B arg body w)):
 derives G(ticket B(Hit.whole a g A T f u p q)w).
Proof. eapply transitive;[exact(Nested.accepted _ _ _ _ _ _ _ _ _ model trace(raw _ _ _)arg_cost(transitive _ _ _ _ physical op_cost))|
 apply Double.mono,combine]. Qed.
Lemma width G B old W (B0:derives G(Le B W))(O:derives G(Le old W)):derives G(Le(Q(weight B old))(it 32 W)).
Proof. pose(a:=fun i=>nth i[B;old]Zero).
 pose proof(ArithmeticTermTowerBounds.expression_bound(Q(weight(Var 0)(Var 1)))G a W ltac:(intros [|[|j]];[exact B0|exact O|destruct j;apply zero]))as h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. Qed.
Theorem at_receivers G W R TV TH LV LH X K k a h l B p q proc_op arg body i j A T f u
 (M:derives G(Rewrite.table X K))(op_cost:derives G(ticket B p proc_op))(arg_cost:derives G(ticket B q arg))
 (physical:derives G(Le body proc_op))(trace:derives G(Rewrite.row X K B arg body(written k a)))
 (B0:derives G(Le B W))(old_paid:derives G(Le(Hit.whole i j A T f u p q)W))
 (six:derives G(TypingProgram.model TV R(Succ W)TH))(labels:derives G(CertificateLabels.model LV LH))
 (six_space:derives G(Le(it 256 W)TV))(label_space:derives G(Le(it 256 W)LV))
 (payloads:raw_room G W k a)(h0:derives G(Le h W))(l0:derives G(Le l W))
 (children:derives G(EquationRows.rows TH(Succ TV)(TypingProgram.recursive_rows(Pricing.rule k)a)))
 (original:derives G(EquationRows.rows R(Succ W)(TypingProgram.original(Pricing.rule k)a)))
 (marked:derives G(CertificateLabels.premises LV LH k(label_regs k a h l))):
 derives G(And(ticket B(Hit.whole i j A T f u p q)(written k a))(Hit.paired TV TH LV LH k a h l)).
Proof.
 pose(cost:=fired G X K B p q proc_op arg body(written k a)i j A T f u M op_cost arg_cost physical trace).
 apply and_intro;[exact cost|apply Hit.written_paired].
 exact(Writes.numbered G W R TV TH LV LH k a h l six labels six_space label_space payloads h0 l0
  (transitive _ _ _ _ cost(width _ _ _ _ B0 old_paid))children original marked).
Qed.
Print Assumptions sibling_mass.
Print Assumptions fired.
Print Assumptions at_receivers.
