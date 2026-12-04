(** Each cut digit carries one computed offset of the original declaration
    and a conditional Shift from that type to every selected old lookup. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedLookup Require Digit Tape.
From ManuscriptCutTip Require TipState Step.
From ManuscriptPassDeleted Require SelectedLookup.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram ArithmeticCallArguments
 ArithmeticUniversalBlocks ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticDigitSubstitution
 ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftZero ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftTotality
 ArithmeticOffsetShiftCoherenceSyntax ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation raw B R:=(model B R(Succ B)). Local Abbreviation row B R:= (fact R(Succ B)).
Local Abbreviation co:=ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters.
Local Abbreviation ready:=ArithmeticOffsetShiftCoherenceSetup.conditions.
Definition machine (p:env):=co(p 0)(p 2)(p 7)(p 1)(p 3).
Definition off (p:env)i y:=ArithmeticOffsetShiftProgram.fact(p 1)(Succ(p 0))Zero i(p 6)y.
Definition inv (p:env)i D y:=SelectedLookup.invariant(p 2)(p 3)(p 4)(p 5)i D y.
Definition answer p i D y:=And(off p i y)(inv p i D y).
Definition body:=answer(tailvars 3)(Var 1)(Var 2)(Var 0).
Definition has p i D:=locals 1(p 0)body[i;D]p.
Definition test:=has(tailvars 6)(Var 5)(Var 1).
Lemma inv_sub p i D y f:subst_formula f(inv p i D y)=inv(mapped(st f)p)(st f i)(st f D)(st f y).
Proof. unfold inv,SelectedLookup.invariant;rewrite ArithmeticUniversalBlocks.block_subst,SelectedLookup.point_sub;
 cbn [ArithmeticGroundHornSyntax.lifts ArithmeticClauseFormula.up];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma answer_sub p i D y f:subst_formula f(answer p i D y)=answer(mapped(st f)p)(st f i)(st f D)(st f y).
Proof. unfold answer,off;cbn [subst_formula];rewrite ArithmeticOffsetShiftProgram.fact_subst,inv_sub;reflexivity. Qed.
Lemma literal p v i:Digit.holds test p v i=has p i(v 1).
Proof. unfold Digit.holds,test,RoundLogic.call at 1;unfold has;rewrite locals_sub;reflexivity. Qed.
Lemma unpack p i D y:RoundLogic.call body[y;i;D]p=answer p i D y.
Proof. unfold RoundLogic.call at 1;unfold body;rewrite answer_sub;reflexivity. Qed.
Lemma small:bounded test.
Proof. apply locals_bounded;unfold body,answer;apply bounded_and;[apply ArithmeticOffsetShiftProgram.fact_bounded|apply SelectedLookup.small]. Qed.
Lemma has_ren p i D f:rename_formula f(has p i D)=has(mapped(rn f)p)(rn f i)(rn f D).
Proof. unfold has;rewrite locals_ren;reflexivity. Qed.
Lemma put G p i D y(h:derives G(answer p i D y)):derives G(has p i D).
Proof. eapply(RoundLogic.introduce G 1 _ body[i;D]p(fun _=>y));[intros;exact(Workspace.field _ _ _ _ _ 3(and_left _ _ _ h))|].
 change(derives G(RoundLogic.call body[y;i;D]p));rewrite unpack;exact h. Qed.
Lemma read G p i D Z (h:derives G(has p i D))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall y,derives J(answer(mapped(rn f)p)(rn f i)(rn f D)y)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate G 1 _ body[i;D]p _ h);intros J f mv v _ data;cbn [map]in data.
 change(derives J(RoundLogic.call body[v 0;rn f i;rn f D](mapped(rn f)p)))in data;rewrite unpack in data;exact(use _ _ mv _ data). Qed.
Lemma inv_context G p i D E y (eq:derives G(Eq D E))(h:derives G(inv p i D y)):derives G(inv p i E y).
Proof.
 pose(F:=inv(mapped shift_term p)(shift_term i)(Var 0)(shift_term y)).
 assert(ins:forall t, inst t F=inv p i t y).
 { intro t;unfold F,inst;rewrite inv_sub,!ArithmeticEquality.instantiate_shift_term;unfold inv,mapped;rewrite !ArithmeticEquality.instantiate_shift_term;reflexivity. }
 pose proof(eq_subst G D E F)as move;rewrite !ins in move;exact(move eq h).
Qed.
Lemma respects:Digit.respects test.
Proof.
 intros G p v w i same old;rewrite literal in old|-*;pose(eq:=TipState.coordinate G v w 1 ltac:(lia)same).
 eapply read;[exact old|];intros J f mv y a;rewrite has_ren;apply(put _ _ _ _ y);apply and_intro;[exact(and_left _ _ _ a)|].
 eapply inv_context;[exact(mv _ eq)|exact(and_right _ _ _ a)].
Qed.
