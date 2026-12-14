(** A fixed elementary bound for writing application congruences. The
    numerical input code pays for each one- or two-pair constructor. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNumericSlack
 ArithmeticExponentialSlack ArithmeticExponentLaws ArithmeticNumeralDeductions ArithmeticTypedVariable ArithmeticContextInsertionSyntax
 ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallSyntax.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require AgreementSelectorStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation exponent:=ArithmeticShiftEnvelopes.exponent.
Local Abbreviation env:=ArithmeticPairEnvelope.envelope.
Local Abbreviation rn:=rename_term.
Definition exponent_at base e:=exponent (Add(numeral 32)base)e.
Definition funded base e x:=env(exponent_at base e)x.
Definition capacity base e:=Exp(exponent_at base e).
Lemma funded_sub base e x f:subst_formula f(funded base e x)=
 funded(subst_term f base)(subst_term f e)(subst_term f x).
Proof. unfold funded,exponent_at,ArithmeticPairEnvelope.envelope;cbn [subst_formula subst_term];rewrite ArithmeticShiftEnvelopes.exponent_subst;
 cbn [subst_term];rewrite !ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma capacity_sub base e f:subst_term f(capacity base e)=capacity(subst_term f base)(subst_term f e).
Proof. unfold capacity,exponent_at;cbn [subst_term];rewrite ArithmeticShiftEnvelopes.exponent_subst;cbn [subst_term];rewrite ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Definition base_fund G b e x (h:derives G(Le x b)):derives G(funded b e x).
Proof. apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact h|].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Definition input_fund G b e:derives G(funded b e e).
Proof. apply ArithmeticShiftEnvelopes.input_envelope,ArithmeticDigitBounds.extend_left. Qed.
Definition tag_fund G b e tag:derives G(funded b e (atom tag)).
Proof. apply ArithmeticShiftEnvelopes.input_envelope.
 eapply transitive;[apply (ArithmeticNumeralDeductions.order 32 (tag_number tag));pose proof(tag_bound tag);lia|].
 eapply transitive;apply ArithmeticAdditionCancellation.extend_right. Qed.
Definition widen G b i j x (h:derives G(Le i j))(v:derives G(funded b i x)):derives G(funded b j x).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticShiftEnvelopes.monotone;[apply reflexive|exact h]|exact v]. Qed.
Definition bound G b e x (h:derives G(funded b e x)):derives G(Le x(capacity b e)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact h]. Qed.
Definition slack G b i j (h:derives G(Le(Succ i)j)):
 derives G(Le(ArithmeticCallEnvelope.level 2(exponent_at b i))(exponent_at b j)).
Proof. eapply transitive;[apply ArithmeticExponentialSlack.binary_exponential|].
 apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_four_gap.
 eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.right_monotone,h. Qed.
Definition unary_grow G b input output i x (h:derives G(funded b i x)):
 derives G(funded b (unary input i)(unary output x)).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply slack,ArithmeticPairDeductions.right_bound|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.next_increases|].
 apply ArithmeticPairEnvelope.pair_envelope;[apply tag_fund|exact h]. Qed.
Definition binary_grow G b input output i j x y (l:derives G(funded b i x))(r:derives G(funded b j y)):
 derives G(funded b(binary input i j)(binary output x y)).
Proof. eapply (ArithmeticCallEnvelope.enlarge G (ArithmeticCallEnvelope.level 2(exponent_at b(Add i j)))).
 - apply slack,ArithmeticCallBounds.forget_successor,ArithmeticShiftNodeEnvelopes.node_sum.
 - apply ArithmeticPairEnvelope.pair_envelope.
   + eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.next_increases|apply tag_fund].
   + apply ArithmeticPairEnvelope.pair_envelope;[eapply widen;[apply ArithmeticAdditionCancellation.extend_right|exact l]|
     eapply widen;[apply ArithmeticDigitBounds.extend_left|exact r]].
Qed.
Definition receiver b:=Workspace.price(Workspace.price(Workspace.price(Workspace.price b))).
Lemma priced_sub b f:subst_term f(Workspace.price b)=Workspace.price(subst_term f b).
Proof. apply ArithmeticTermTowerBounds.iterate_subst. Qed.
Lemma receiver_sub b f:subst_term f(receiver b)=receiver(subst_term f b).
Proof. unfold receiver;rewrite !priced_sub;reflexivity. Qed.
Definition app_bound G b op t u (l:derives G(Le t b))(r:derives G(Le u b)):
 derives G(Le(AgreementSelectorStep.applied op t u)(Workspace.price b)).
Proof. pose(a:=fun i=>nth i [t;u] Zero). assert(S:Workspace.small G a b)
 by (intros [|[|[|j]]];first[exact l|exact r|apply zero]).
 destruct op;[pose (expr:=binary TApp(Var 1)(Var 0))|pose(expr:=binary TApp(Var 0)(Var 1))];
 pose proof(Workspace.pay G expr a b ltac:(vm_compute;lia) S)as h;unfold expr in h;
 rewrite ArithmeticContextInsertionSyntax.binary_subst in h;exact h.
Qed.
Print Assumptions binary_grow.
