(** Price the processed operand from the physical pass or substitution row
    that contains it. Its six typing may live in an arbitrarily large table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNumericEnvelopes ArithmeticNaturalTotality
 ArithmeticPairDeductions ArithmeticProductComparison ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticNumeralDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptSignedSubstitution Require Frame.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptErasureLifting Require Donor Rebase.
From ManuscriptDeletionConversion Require Case OperandDonor.
From ManuscriptDeletionSeed Require SeedTyping.
From ManuscriptDeletionInitial Require Initial.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation amb:=ArithmeticNumericEnvelopes.ambient.
Local Abbreviation cap:=OperandDonor.width.
Local Abbreviation rn:=rename_term.
Local Abbreviation credit p n:=(Frame.credit(Case.machine p)n).
Local Abbreviation md W R:=(model W R(Succ W)).
Local Abbreviation joint V H W R:=(TypingProgram.model V R(Succ W)H).

Lemma field_price G W R op xs i t (at_i:nth_error xs i=Some t)
 (row:derives G(fact R(Succ W)op xs)):derives G(Le(amb t)W).
Proof.
 assert(item:derives G(Le(Succ t)(tuple_term xs))).
 { clear row;revert i at_i;induction xs as [|h tail IH];intros [|i] at_i;simpl in at_i;try discriminate.
   - inversion at_i;apply ArithmeticPairDeductions.left_bound.
   - eapply transitive;[exact(IH _ at_i)|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 assert(base:derives G(Le(numeral 16)(tuple_term xs))).
 { destruct xs;[destruct i;discriminate|].
   eapply transitive;[|apply ArithmeticPairDeductions.tag_bound];apply ArithmeticNumeralDeductions.order;lia. }
 pose(sum:=Add(numeral(opcode_number op))(tuple_term xs)).
 assert(big:derives G(Le(tuple_term xs)sum))by apply ArithmeticDigitBounds.extend_left.
 eapply transitive;[|exact(ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ row))].
 unfold amb,ArithmeticNumericEnvelopes.exponent,invoke.
 eapply transitive;[exact(ArithmeticProductComparison.monotone _ _ _ _ _ (transitive _ _ _ _ base big)(transitive _ _ _ _ item big))|].
 unfold pair_term;eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
Qed.

Lemma held G p V H W R P L n t y (raw:derives G(md W R))(old:derives G(joint V H W R))
 (dst:derives G(md(cap p)P))(recv:derives G(joint(cap p)L(cap p)P))
 (depth:derives G(Le n(Succ(p 0))))(price:derives G(Le(amb t)(Add(p 30)n)))
 (code:derives G(erases V H n t y)):derives G(OperandDonor.held p L n t y).
Proof.
 pose(fee:=Double.mono _ _ _ price).
 assert(size:derives G(Le t(credit p n)))by(exact(transitive _ _ _ _ (Rebase.input_bound _ t t(reflexive _ _))fee)).
 pose(active:=Donor.start _ _ _ _ _ _ _ _ _ _ _ _ raw old dst recv(reflexive _ _)(OperandDonor.within _ _ _ _ depth size)code).
 exact(and_intro _ _ _ active(and_intro _ _ _ size(transitive _ _ _ _
 (Rebase.paid_bound _ _ _ _ (reflexive _ _)(and_right _ _ _ active))fee))).
Qed.

Theorem from_typing G p V H W R P L n D E c t T g
 (raw:derives G(md W R))(old:derives G(joint V H W R))
 (row:derives G(typed V H n D E c t T g))
 (dst:derives G(md(cap p)P))(recv:derives G(joint(cap p)L(cap p)P))
 (depth:derives G(Le n(Succ(p 0))))(price:derives G(Le(amb t)(Add(p 30)n))):
 derives G(Initial.initialized p L n t).
Proof.
 eapply(SeedTyping.from_typing _ _ _ _ _ _ _ _ _ _ _ _ _ raw old row).
 intros J f m Q K y raw' old' _ code;rewrite Initial.initialized_ren.
 pose proof(m _ dst)as donor;rewrite model_rename in donor;cbn[rn]in donor;rewrite OperandDonor.width_ren in donor.
 pose proof(m _ recv)as six;rewrite model_ren in six;cbn[rn]in six;rewrite OperandDonor.width_ren in six.
 pose proof(m _ price)as fprice;cbn[rename_formula]in fprice;rewrite ArithmeticNaturalTotality.ambient_rename in fprice.
 apply(Initial.put _ _ _ _ _ y);exact(held _ _ _ _ _ _ _ _ _ _ _ raw' old' donor six(m _ depth)fprice code).
Qed.

(** The subject of the paired typing is exactly the replacement in the hit's
    first external Substitute row (original entry 3 of compare hit). *)
Theorem from_hit G p V H W R P L n D E c t T g M N h A X b x
 (raw:derives G(md W R))(old:derives G(joint V H W R))
 (pair:derives G(CertificateLabels.paired M N V H n D E c t h T g))
 (cut:derives G(fact X(Succ A)Substitute[Zero;t;b;x]))
 (dst:derives G(md(cap p)P))(recv:derives G(joint(cap p)L(cap p)P))
 (depth:derives G(Le n(Succ(p 0))))(room:derives G(Le A(p 30))):
 derives G(Initial.initialized p L n t).
Proof.
 eapply from_typing;[exact raw|exact old|exact(and_left _ _ _ pair)|exact dst|exact recv|exact depth|].
 exact(transitive _ _ _ _ (field_price G A X Substitute [Zero;t;b;x] 1 t eq_refl cut)
 (transitive _ _ _ _ room(ArithmeticAdditionCancellation.extend_right _ _ _))).
Qed.
Print Assumptions from_hit.
