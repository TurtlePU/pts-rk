(** Compact the erased result at each site. A second fixed receiver pays
    for the product rule's two real shifts, including the shifted lambda. *)
From Stdlib Require Import List Lia.
From ManuscriptDeletionSeed Require SeedRows SeedConstructors SeedProduct.
From ManuscriptErasureLifting Require Donor.
From ManuscriptArithmeticTyping Require TypingProgram ErasureFunctionViews.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticNaturalTotality ArithmeticModelCarrier ArithmeticSourceModelWitnesses ArithmeticSubstitutionComposition ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticAdditionOrder ArithmeticDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation er:=ErasureFunctionViews.erases.
Definition seed (e:env) i:=nth i[e 3;e 4;e 5;e 3;e 6;e 7;e 8]Zero.
Definition frame(e:env):=And(raw(e 0)(e 9))(And(SubjectTags.model(e 1)(e 2))(And(SeedRows.funded(seed e))
 (And(Le(e 0)(e 3))(And(Le(e 1)(e 0))(Le(Donor.width(Add(e 0)(e 0)))(e 3)))))).
Lemma frame_sub e:subst_formula e(frame Var)=frame e.
Proof. unfold frame;cbn[subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst.
 unfold SubjectTags.model,SubjectTags.table;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst.
 unfold SeedRows.funded,TypingProgram.model;cbn[subst_formula];rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst,
 !ArithmeticHornModelSubstitution.original_model_subst,ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst.
 unfold SeedRows.capacity,SeedRows.base,Donor.width,Rebase.ceiling,Storage.exponent,Workspace.price;
 cbn[st];rewrite !ArithmeticTermTowerBounds.iterate_subst;cbn[st];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma moved e f:rename_formula f(frame e)=frame(act f e).
Proof. rewrite <-frame_sub,ArithmeticFormulaActions.rename_subst_formula,frame_sub;reflexivity. Qed.
Definition sc e n t:=fact(e 9)(Succ(e 0))Scope[n;t].
Definition result (e:env)n t:=BEx(e 3)(er (shift_term(e 3))(shift_term(e 4))(shift_term n)(shift_term t)(Var 0)).
Lemma applied e n t f:subst_formula f(result e n t)=result(fun i=>st f(e i))(st f n)(st f t).
Proof. unfold result,BEx,er;cbn[subst_formula];rewrite fact_subst;cbn[map st lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma result_ren e n t f:rename_formula f(result e n t)=result(act f e)(rn f n)(rn f t).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,applied;unfold result,act;rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma put G e n t y (code:derives G(er(e 3)(e 4)n t y)):derives G(result e n t).
Proof. apply(ex_intro _ _ y);unfold result,inst,er;cbn[subst_formula];rewrite fact_subst;cbn[map st replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 exact(and_intro _ _ _ (Payment.within _ _ _ _ _ 2 code)code). Qed.
Lemma read G e n t Z (got:derives G(result e n t))(use:forall J f,mv G J f->forall y,
 derives J(er(rn f(e 3))(rn f(e 4))(rn f n)(rn f t)y)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact got|]. eapply(use _ S (ArithmeticSourceModelWitnesses.under_binder _ _) (Var 0));eapply and_right,here. Qed.
Definition funds G e (F:derives G(frame e)):=and_left _ _ _(and_right _ _ _(and_right _ _ _ F)).
Definition small G e (F:derives G(frame e)):=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))).
Lemma field G e op xs i (F:derives G(frame e))(row:derives G(fact(e 9)(Succ(e 0))op xs)):derives G(Le(nth i xs Zero)(SeedRows.base(seed e))).
Proof. exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ i row)(transitive _ _ _ _(small _ _ F)(SeedRows.raw_base G(seed e)))). Qed.
Lemma copy G e op xs (F:derives G(frame e))(row:derives G(fact(e 9)(Succ(e 0))op xs)):derives G(fact(e 5)(Succ(e 3))op xs).
Proof. exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (small _ _ F)(and_left _ _ _ F)(SeedRows.raw _ _ (funds _ _ F))row). Qed.
Definition emit G e n t (F:derives G(frame e))(s:derives G(sc e n t))(large:derives G(SeedRows.made(seed e)n t)):derives G(result e n t).
Proof.
 eapply ex_elim;[exact large|];unfold shift_formula;rewrite result_ren.
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(h:=and_right _ _ _(here C A))end.
 pose proof(m _ F)as M;rewrite moved in M. pose proof(m _ s)as scp;unfold sc in scp;rewrite fact_rename in scp.
 pose(f:=funds _ _ M).
 apply(put _ _ _ _ (Var 0)). eapply and_left.
 apply(Donor.start _ _ _ _ _ (Add(rn S(e 0))(rn S(e 0))) _ _ _ _ _ _
 (SeedRows.dst _ _ f)(SeedRows.six _ _ f)(SeedRows.raw _ _ f)(SeedRows.src _ _ f)).
 - exact(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ M))))).
 - exact(ArithmeticAdditionOrder.monotone _ _ _ _ _ (Payment.within _ _ _ _ _ 0 scp)(Payment.within _ _ _ _ _ 1 scp)).
 - exact h.
Qed.
Lemma widen G e n t(F:derives G(frame e))(s:derives G(sc e n t))(h:derives G(result e n t)):
 derives G(SeedRows.made(seed e)n t).
Proof.
 eapply(read _ _ _ _ _ h);intros J f m y code;rewrite SeedRows.made_ren.
 pose proof(m _ F)as md;rewrite moved in md. pose(F':=funds _ _ md).
 pose(d:=m _ (field _ _ _ _ 0 F s));pose(b:=m _ (field _ _ _ _ 1 F s)).
 eapply(SeedRows.write J (seed(act f e)) _ _ y F');[exact d|exact b|apply(SeedRows.include_code _ _ _ _ _ F' code)].
Qed.
Print Assumptions emit.
