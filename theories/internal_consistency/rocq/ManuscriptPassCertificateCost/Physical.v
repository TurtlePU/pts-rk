(** Structural charges for rewriting the literal fields of a six-rule certificate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticPairDeductions
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallBounds ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNumeralDeductions
 ArithmeticNumeralExponent ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation
 ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticDecoration Require Storage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation plus_mono:=ArithmeticAdditionOrder.monotone.
Local Abbreviation increase:=ArithmeticAdditionOrder.right_monotone.
Local Abbreviation paid:=Storage.paid.
Local Abbreviation steps:=Storage.steps.
Local Abbreviation node:=TypingProgram.node.
Fixpoint mass (xs:list term):=match xs with []=>Zero|x::tail=>Add x(mass tail) end.
Lemma mass_le G xs:derives G(Le(mass xs)(codes xs)).
Proof. induction xs as [|x xs h];[apply zero|]. cbn [mass codes]. eapply transitive;
 [apply increase,h|exact(Storage.pair_space 0 ltac:(lia) G x (codes xs))]. Qed.
Lemma field_le G xs i x (occ:nth_error xs i=Some x):derives G(Le x(mass xs)).
Proof. revert i x occ;induction xs as [|y xs ih];intros [|i] x occ;cbn in occ;try discriminate;cbn [mass].
 - injection occ as <-;apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[exact(ih i x occ)|apply ArithmeticDigitBounds.extend_left]. Qed.
Lemma steps_mono n G s t (h:derives G(Le s t)):derives G(Le(steps n s)(steps n t)).
Proof. induction n;[exact h|apply ArithmeticSuccessorDeductions.successor_monotone,IHn]. Qed.
Lemma steps_add n G b x:derives G(Eq(Add b(steps n x))(steps n(Add b x))).
Proof. induction n;[apply eq_reflexivity|]. cbn [steps]. eapply transitivity;
 [apply arithmetic,addition_successor|apply successor,IHn]. Qed.
Lemma headroom G b tag xs n (size:n<=32):derives G(Le(steps n(Add b(mass xs)))(Add b(node tag xs))).
Proof.
 eapply left_equality;[apply steps_add|]. apply increase. eapply transitive;[|exact(Storage.pair_space n size G(atom tag)(codes xs))].
 apply steps_mono. eapply transitive;[apply mass_le|apply ArithmeticDigitBounds.extend_left].
Qed.
Lemma any_tag G b tag:derives G(paid b(atom tag)).
Proof.
 unfold Storage.paid. eapply ArithmeticCallEnvelope.enlarge with(e:=numeral 6).
 - eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
   eapply transitive;[|apply ArithmeticNumericEnvelopes.ambient_lower].
   eapply transitive;[|apply ArithmeticDigitBounds.extend_left]. apply ArithmeticNumeralDeductions.order;lia.
 - unfold ArithmeticPairEnvelope.envelope,atom. eapply left_equality;[apply symmetry,ArithmeticNumeralDeductions.add|].
   eapply right_equality;[apply symmetry;exact(ArithmeticNumeralExponent.power 6 G)|].
   apply ArithmeticNumeralDeductions.order;pose proof(tag_bound tag);change(tag_number tag+16<=64);lia.
Qed.
Lemma cell G b x y (X:derives G(paid b x))(Y:derives G(paid b y)):derives G(paid(Succ b)(pair_term x y)).
Proof. eapply ArithmeticCallEnvelope.enlarge;[|exact(ArithmeticPairEnvelope.pair_envelope _ _ _ _ X Y)].
 eapply transitive;[apply ArithmeticCallEnvelope.next_increases|apply Storage.advance]. Qed.
Lemma steps_grow n G b:derives G(Le b(steps n b)).
Proof. induction n;[apply reflexive|apply successor_right,IHn]. Qed.
Lemma fields G b xs (bill:forall i x,nth_error xs i=Some x->derives G(paid b x)):derives G(paid(steps(length xs)b)(codes xs)).
Proof. induction xs as [|x xs ih];[apply any_tag|]. cbn [codes length steps];apply cell.
 - eapply Storage.grow;[apply steps_grow|exact(bill 0 x eq_refl)].
 - apply ih;intros i y member;exact(bill(S i)y member). Qed.
Definition charged G b xs t:=derives G(paid(Add b(mass xs))t).
Lemma raw_field G b xs t (h:derives G(Le t b)):charged G b xs t.
Proof. apply Storage.raw;eapply transitive;[exact h|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma child_field G b xs i t u (occ:nth_error xs i=Some t)(h:derives G(paid(Add b t)u)):charged G b xs u.
Proof. eapply Storage.grow;[apply increase;exact(field_le _ _ _ _ occ)|exact h]. Qed.
Theorem rebuild G b tag xs tag' ys (arity:length ys<32)
 (bill:forall i t,nth_error ys i=Some t->charged G b xs t):derives G(paid(Add b(node tag xs))(node tag' ys)).
Proof. eapply Storage.grow;[exact(headroom G b tag xs(S(length ys))ltac:(lia))|].
 apply cell;[apply any_tag|exact(fields _ _ _ bill)]. Qed.
Lemma suffix G x y rest:derives G(Le(Add x y)(mass(x::y::rest))).
Proof. apply increase,ArithmeticAdditionCancellation.extend_right. Qed.
Lemma append_mass G prefix rest:derives G(Le(mass rest)(mass(prefix++rest))).
Proof. induction prefix as [|x xs ih];[apply reflexive|];cbn [List.app mass].
 eapply transitive;[exact ih|apply ArithmeticDigitBounds.extend_left]. Qed.
(** The operator and operand proof numbers are the last two physical slots.
    A nested substitution may use the operand as a second induction parameter. *)
Theorem hit G b a g A B f u p q body w
 (inside:derives G(Le body p))(sub:derives G(paid(Add(Add b body)q)w)):
 derives G(paid(Add b(node CApplication[a;g;A;B;f;u;p;q]))w).
Proof.
 eapply Storage.grow;[|exact sub]. eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 apply increase. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact inside|].
 eapply transitive;[exact(suffix G p q [])|]. eapply transitive;
 [exact(append_mass G [a;g;A;B;f;u][p;q])|].
 eapply transitive;[apply mass_le|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Print Assumptions rebuild.
Print Assumptions hit.
