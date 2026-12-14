(** Initialize the deletion donor from the earlier, compact typing of the
    operand. Its typing width, subject and context appear literally below. *)
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptSignedSubstitution Require Frame.
From ManuscriptErasureLifting Require Donor.
From ManuscriptDeletionConversion Require Case OperandDonor SeedPrice.
From ManuscriptDeletionSeed Require SeedTyping.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation credit p n:=(Frame.credit(Case.machine p)n).

Definition initialized p L n t:=BEx(credit p n)(OperandDonor.held(mapped sh p)(sh L)(sh n)(sh t)(Var 0)).
Local Lemma body p L n t:OperandDonor.held(mapped sh p)(sh L)(sh n)(sh t)(Var 0)=
 And(Donor.active(sh(OperandDonor.width p))(sh L)(sh n)(sh t)(Var 0))
 (And(Le(sh t)(sh(credit p n)))(Le(Var 0)(sh(credit p n)))).
Proof. unfold OperandDonor.held,shift_term;rewrite OperandDonor.width_ren;reflexivity. Qed.
Local Lemma put G p L n t y(h:derives G(OperandDonor.held p L n t y)):derives G(initialized p L n t).
Proof. unfold initialized;rewrite body;apply(ex_intro _ _ y);unfold inst;cbn[subst_formula];rewrite Donor.paired_sub;
 cbn[subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 exact(and_intro _ _ _ (and_right _ _ _(and_right _ _ _ h))h). Qed.
Local Lemma initialized_ren p L n t f:rename_formula f(initialized p L n t)=initialized(act f p)(rn f L)(rn f n)(rn f t).
Proof. unfold initialized;rewrite !body;unfold BEx;cbn[rename_formula];rewrite Donor.paired_ren;cbn[rn lift_rename];
 rewrite !ArithmeticFormulaActions.rename_shift,OperandDonor.width_ren;reflexivity. Qed.

Theorem from_typing G p V H W R P L n D E c t T g
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (row:derives G(typed V H n D E c t T g))(small:derives G(Le V(p 30)))
 (dst:derives G(model(OperandDonor.width p)P(Succ(OperandDonor.width p))))
 (recv:derives G(TypingProgram.model(OperandDonor.width p)P(Succ(OperandDonor.width p))L))
 (depth:derives G(Le n(Succ(p 0)))):derives G(initialized p L n t).
Proof.
 eapply(SeedTyping.from_typing _ _ _ _ _ _ _ _ _ _ _ _ _ raw six row).
 intros J f m Q K y raw' six' _ code;rewrite initialized_ren.
 pose proof(m _ row)as earlier;unfold typed in earlier;rewrite fact_rename in earlier.
 pose proof(m _ dst)as donor;rewrite model_rename in donor;cbn[rn]in donor;rewrite OperandDonor.width_ren in donor.
 pose proof(m _ recv)as joint;rewrite model_ren in joint;cbn[rn]in joint;rewrite OperandDonor.width_ren in joint.
 apply(put _ _ _ _ _ y);eapply SeedPrice.from_witness;
 [exact earlier|exact(m _ small)|exact raw'|exact six'|exact code|exact donor|exact joint|exact(m _ depth)].
Qed.
Print Assumptions from_typing.
