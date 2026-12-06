(** A single receiving table for all subjects of the source typing induction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNumericEnvelopes ArithmeticNaturalTotality ArithmeticDigitSubstitution
 ArithmeticAdditionOrder ArithmeticEquality ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticModelCarrier
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticSubstitutionModelRecovery ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews GradeInduction.
From ManuscriptErasureLifting Require Donor Rebase.
From ManuscriptArithmeticDecoration Require Storage.
From AgreementIntegration Require AgreementRebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Definition base(p:env):=Add(p 0)(p 3).
Definition budget p:=Workspace.price(base p).
Definition capacity z:=Workspace.price(Workspace.price z).
Definition funded(p:env):=And(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1))(And(model(p 3)(p 2)(Succ(p 3)))
 (And(model(p 4)(p 5)(Succ(p 4)))(And(TypingProgram.model(p 4)(p 5)(Succ(p 4))(p 6))(Le(capacity(base p))(p 4))))).
Lemma funded_sub p:subst_formula p(funded Var)=funded p.
Proof. unfold funded,capacity,base,Workspace.price,TypingProgram.model,model;cbn[subst_formula];rewrite !ArithmeticTermTowerBounds.iterate_subst,
 !ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst,
 !ArithmeticHornModelSubstitution.original_operator_subst;reflexivity. Qed.
Lemma funded_ren p f:rename_formula f(funded p)=funded(mapped(rn f)p).
Proof. rewrite <-funded_sub,ArithmeticFormulaActions.rename_subst_formula,funded_sub;reflexivity. Qed.
Definition src G p (F:derives G(funded p)):=and_left _ _ _ F.
Definition raw G p (F:derives G(funded p)):=and_left _ _ _(and_right _ _ _ F).
Definition dst G p (F:derives G(funded p)):=and_left _ _ _(and_right _ _ _(and_right _ _ _ F)).
Definition six G p (F:derives G(funded p)):=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))).
Definition room G p (F:derives G(funded p)):=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))).
Lemma six_base G p:derives G(Le(p 0)(base p)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma raw_base G p:derives G(Le(p 3)(base p)).
Proof. apply ArithmeticDigitBounds.extend_left. Qed.
Lemma grow G p t(h:derives G(Le t(base p))):derives G(Le t(budget p)).
Proof. eapply transitive;[exact h|apply(ArithmeticTermTowerBounds.increasing 256)]. Qed.
Lemma available G p h (fit:h<=512)(F:derives G(funded p)):derives G(Le(it h(base p))(p 4)).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact fit|].
 change(derives G(Le(it(256+256)(base p))(p 4)));rewrite ArithmeticTermTowerBounds.iterate_add;exact(room _ _ F). Qed.
Lemma include_raw G p op xs (F:derives G(funded p))(r:derives G(fact(p 2)(Succ(p 3))op xs)):derives G(fact(p 5)(Succ(p 4))op xs).
Proof. eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[apply raw_base|exact(available _ _ 0 ltac:(lia) F)]|exact(raw _ _ F)|exact(dst _ _ F)|exact r]. Qed.
Lemma include_code G p n t y(F:derives G(funded p))(c:derives G(erases(p 0)(p 1)n t y)):derives G(erases(p 4)(p 6)n t y).
Proof. pose(b:=available _ _ 0 ltac:(lia) F).
 exact(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ (raw _ _ F)(dst _ _ F)(transitive _ _ _ _ (raw_base G p)b)
 (src _ _ F)(six _ _ F)(transitive _ _ _ _ (six_base G p)b)c). Qed.

Definition made p n t:=BEx(budget p)(erases(sh(p 4))(sh(p 6))(sh n)(sh t)(Var 0)).
Lemma made_sub p n t f:subst_formula f(made p n t)=made(mapped(subst_term f)p)(subst_term f n)(subst_term f t).
Proof. unfold made,BEx,budget,Workspace.price,base,erases;cbn[subst_formula];rewrite fact_subst;
 cbn[map subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma made_ren p n t f:rename_formula f(made p n t)=made(mapped(rn f)p)(rn f n)(rn f t).
Proof. unfold made,BEx,budget,Workspace.price,base;cbn[rename_formula];rewrite erases_ren;
 cbn[rn lift_rename];rewrite !ArithmeticFormulaActions.rename_shift,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma write G p n t y (F:derives G(funded p))(d:derives G(Le n(base p)))(s:derives G(Le t(base p)))
 (code:derives G(erases(p 4)(p 6)n t y)):derives G(made p n t).
Proof.
 pose(b:=Add(base p)(base p)).
 assert(slot:derives G(Le(Donor.width b)(p 4))).
 { eapply transitive;[apply Donor.width_height|].
   eapply transitive;[apply ArithmeticTermTowerBounds.monotone;apply ArithmeticTermTowerBounds.sum_bound;apply reflexive|].
   rewrite <-ArithmeticTermTowerBounds.iterate_add;apply available;[lia|exact F]. }
 pose(H:=Donor.start G(p 4)(p 6)(p 4)(p 5)b(p 4)(p 5)(p 6)n t y(dst _ _ F)(six _ _ F)(dst _ _ F)(six _ _ F)slot
 (ArithmeticAdditionOrder.monotone _ _ _ _ _ d s)code).
 apply(ex_intro _ _ y);unfold made,inst,erases;cbn[subst_formula];rewrite fact_subst;
 cbn[map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term;apply and_intro;[|exact code].
 eapply transitive;[exact(Rebase.paid_bound _ _ _ _ s(and_right _ _ _ H))|].
 pose proof(Workspace.pay G(Rebase.ceiling(Var 0))(fun _=>base p)(base p)ltac:(vm_compute;lia)(fun _=>reflexive _ _))as k.
 unfold Rebase.ceiling,Storage.exponent in k;cbn[subst_term]in k;rewrite ArithmeticNaturalTotality.ambient_subst in k;exact k.
Qed.
Lemma move G p n t m u (N:derives G(Eq n m))(T:derives G(Eq t u))(h:derives G(made p n t)):derives G(made p m u).
Proof. eapply ex_elim;[exact h|];unfold shift_formula;rewrite made_ren.
 match goal with |-derives (?A::?J) _=>pose(d:=here J A);pose(mv:=ArithmeticSourceModelWitnesses.under_binder G A)end.
 apply(ex_intro _ _ (Var 0));unfold made,inst,erases;cbn[subst_formula];rewrite fact_subst;
 cbn[map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[exact(and_left _ _ _ d)|exact(transport_input _ _ _ _ _ _ _ _ (mv _ N)(mv _ T)(and_right _ _ _ d))].
Qed.
