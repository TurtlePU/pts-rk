(** Introduce the old typing scope services inside EA. Their widths depend
    on the donor models and do not occur in the exported receiver price. *)
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptSignedShift Require Allocated Schedule.
From ManuscriptErasureShift Require Carrier Resources.
From ManuscriptErasureLifting Require Donor.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticEquality ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Lemma receiver_rename z f:rn f(Carrier.receiver z)=Carrier.receiver(rn f z).
Proof. unfold Carrier.receiver,Schedule.receiver,Schedule.shifts,Schedule.middle,Carrier.start;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.

Theorem with_donor G V H W R Z
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (use:forall J f (a:nat->term),TypingViews.moves G J f->
  a 0=rn f V -> a 1=rn f H -> a 2=rn f W -> a 3=rn f R ->
  derives J(Resources.funded a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(z:=Add V W).
 eapply(Donor.aux G(Carrier.receiver z));intros I f m P L aux joint.
 rewrite receiver_rename in aux,joint.
 eapply(Allocated.scratch I(Schedule.middle(Carrier.start(rn f z)))(Schedule.shifts(Carrier.start(rn f z)))).
 intros J g l M N mid high;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(move:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m l).
 set(h:=fun i=>g(f i)). pose(sz:=rn h z).
 pose proof(l _ aux)as a0;rewrite model_rename in a0;cbn[rename_term]in a0;rewrite receiver_rename,ArithmeticEquality.rename_term_comp in a0.
 pose proof(l _ joint)as a1;rewrite TypingViews.model_ren in a1;cbn[rename_term]in a1;rewrite receiver_rename,ArithmeticEquality.rename_term_comp in a1.
 unfold Schedule.shifts,Schedule.middle,Carrier.start in mid,high;repeat rewrite ArithmeticTermTowerBounds.iterate_rename in mid;repeat rewrite ArithmeticTermTowerBounds.iterate_rename in high; repeat rewrite ArithmeticEquality.rename_term_comp in mid; repeat rewrite ArithmeticEquality.rename_term_comp in high.
 pose(a:=Carrier.params(rn h V)(rn h H)(rn h W)(rn h R)sz M N(Carrier.receiver sz)(rn g P)(Carrier.receiver sz)(rn g L)).
 apply(use J h a move eq_refl eq_refl eq_refl eq_refl).
 apply Carrier.ready;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|apply reflexive|apply reflexive|].
 pose proof(move _ raw)as src;rewrite model_rename in src.
 pose proof(move _ six)as old;rewrite TypingViews.model_ren in old.
 exact(and_intro _ _ _ old(and_intro _ _ _ src(and_intro _ _ _ mid(and_intro _ _ _ high(and_intro _ _ _ a0 a1))))).
Qed.
Print Assumptions with_donor.
