(** The address of the source typing row pays the exponent for erasing its
    subject. The Code witness may have been constructed in unrelated tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNumericEnvelopes ArithmeticProductComparison
 ArithmeticPairDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticDiscreteOrder ArithmeticNumeralDeductions ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptSignedSubstitution Require Frame.
From ManuscriptErasureLifting Require Donor Rebase.
From ManuscriptDeletionConversion Require Case OperandDonor.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation amb:=ArithmeticNumericEnvelopes.ambient.
Local Abbreviation cap:=OperandDonor.width.
(** One tuple constructor gives a strict bound on the subject and a floor of
    32. The enclosing call contains the square of a sum including that tuple. *)
Lemma address G V H n D E c t T g (row:derives G(typed V H n D E c t T g)):
 derives G(Le(amb t)V).
Proof.
 pose(args:=[n;D;E;c;t;T;g]);pose(xs:=tuple_term args).
 assert(item:derives G(Le(Succ t)xs)).
 { unfold xs,args;cbn[tuple_term];do 4 (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
   apply ArithmeticPairDeductions.left_bound. }
 assert(base:derives G(Le(numeral 16)xs)).
 { eapply transitive;[|apply ArithmeticPairDeductions.tag_bound];apply ArithmeticNumeralDeductions.order;lia. }
 eapply transitive;[|exact(ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ row))].
 pose(sum:=Add(numeral(opcode_number Rule))xs).
 assert(big:derives G(Le xs sum))by apply ArithmeticDigitBounds.extend_left.
 unfold amb,ArithmeticNumericEnvelopes.exponent,invoke.
 eapply transitive;[exact(ArithmeticProductComparison.monotone _ _ _ _ _ (transitive _ _ _ _ base big)(transitive _ _ _ _ item big))|].
 unfold pair_term;eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Theorem from_witness G p V H n D E c t T g B K W R P L y
 (row:derives G(typed V H n D E c t T g))(small:derives G(Le V(p 30)))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model B R(Succ W)K))
 (code:derives G(erases B K n t y))
 (dst:derives G(model(cap p)P(Succ(cap p))))(recv:derives G(TypingProgram.model(cap p)P(Succ(cap p))L))
 (depth:derives G(Le n(Succ(p 0)))):derives G(OperandDonor.held p L n t y).
Proof.
 pose(a:=transitive _ _ _ _ (address _ _ _ _ _ _ _ _ _ _ row)small).
 pose(b:=transitive _ _ _ _ a(ArithmeticAdditionCancellation.extend_right _ (p 30)n)).
 assert(size:derives G(Le t(Frame.credit(Case.machine p)n))).
 { eapply transitive;[exact(Workspace.field _ _ _ _ _ 4 row)|];eapply transitive;[exact small|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply(ArithmeticTermTowerBounds.increasing 2)]. }
 pose(h:=Donor.start _ _ _ _ _ _ _ _ _ _ _ _ raw six dst recv(reflexive _ _)(OperandDonor.within _ _ _ _ depth size)code).
 apply and_intro;[exact h|apply and_intro;[exact size|]].
 eapply transitive;[exact(Rebase.paid_bound _ _ _ _ (reflexive _ _)(and_right _ _ _ h))|apply Double.mono,b].
Qed.
Print Assumptions address.
Print Assumptions from_witness.
