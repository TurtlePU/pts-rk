(** The six cases share one deletion request, one bank, and one operand
    service at the three sites where classifier erasure is required or priced. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Services Rules.
From ManuscriptDeletionWalk Require Walk LambdaRule ApplicationRule ApplicationWindow ApplicationOperand
 ProductRule ProductFunding FamilyCut.
From ManuscriptDeletionConversion Require Bank Case.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
Definition widths(p:env):=And(ProductFunding.funds p)(ApplicationWindow.banks p(p 30)).
Lemma widths_sub p:subst_formula p(widths Var)=widths p.
Proof. unfold widths,ProductFunding.funds,ApplicationWindow.banks,ManuscriptRoundPropagation.Room.raw,
 ManuscriptRoundPropagation.Room.six,ManuscriptRoundPropagation.Room.marks;
 cbn[subst_formula subst_term];rewrite !ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Definition setup S:=And(Bank.ready Var)(And(widths Var)S).
(** This service concerns the input of an actual deletion request. It returns
    a bounded erasure of the active operand and its two numerical credits. *)
Definition operand S:=forall G p k a w Z,In k [ax_pi;elim_app;conversion]->
 derives G(subst_formula p S)->derives G(Bank.ready p)->derives G(widths p)->
 derives G(fixed p)->derives G(inputs p(coords k a)w)->
 (forall J f,moves G J f->forall z,Bank.live J(act f p)(act f w)z->derives J(rename_formula f Z))->derives G Z.
Definition resources G p S (A:derives G(subst_formula p(setup S))):
 (derives G(Bank.ready p)*derives G(widths p)*derives G(subst_formula p S))%type.
Proof.
 change(derives G(And(subst_formula p(Bank.ready Var))(And(subst_formula p(widths Var))(subst_formula p S))))in A.
 pose proof(and_left _ _ _ A)as R;rewrite Bank.ready_sub in R.
 pose proof(and_left _ _ _(and_right _ _ _ A))as F;rewrite widths_sub in F.
 exact(R,F,and_right _ _ _(and_right _ _ _ A)).
Qed.
Lemma product S (active:operand S):branch(Walk.setup(setup S))ax_pi.
Proof.
 apply ProductFunding.deduct;intros G p a w C D head.
 destruct(resources _ _ _ C)as [[R F] A]. apply and_intro;[exact(and_left _ _ _ F)|].
 eapply(active G p ax_pi a w _ ltac:(cbn;auto) A R F (ProductRule.fixed_here _ _ _ _ D)(ProductRule.input _ _ _ _ D)).
 intros J f m z [[code size] erased].
 unfold ProductFunding.active;cbn[rename_formula];rewrite FamilyCut.has_ren.
 exact(and_intro _ _ _ (FamilyCut.put _ _ _ _ _ z code)size).
Qed.
Lemma application S (active:operand S):branch(Walk.setup(setup S))elim_app.
Proof.
 apply ApplicationRule.deduct;intros G p a w C E P head op arg.
 destruct(resources _ _ _ C)as [[R F] A].
 pose(v:=p 30);pose(old:=and_left _ _ _(and_left _ _ _ F)).
 apply(ApplicationWindow.sufficient G p a w v(and_right _ _ _ F)).
 apply(ApplicationWindow.earlier_inputs G p a w v op arg(transitive _ _ _ _ old(ArithmeticTermTowerBounds.increasing 1008 G v))).
 eapply(active G p elim_app a w _ ltac:(cbn;auto) A R F E P).
 intros J f m z [[code size] erased];cbn[rename_formula];unfold v;rewrite ArithmeticTermTowerBounds.iterate_rename.
 exact(ApplicationOperand.from_domain _ _ _ _ (m _ old)size).
Qed.
Lemma conversion_case S (active:operand S):branch(Walk.setup(setup S))conversion.
Proof.
 apply Bank.deduct;intros G p a w Z C R D use.
 change(derives G(And(subst_formula p(widths Var))(subst_formula p S)))in C.
 pose proof(and_left _ _ _ C)as F;rewrite widths_sub in F.
 destruct D as [[[E P] rows] fit].
 exact(active G p conversion a w Z ltac:(cbn;auto) (and_right _ _ _ C)R F E P use).
Qed.
Theorem run S (bind:LambdaRule.access(setup S))(active:operand S) G p x
 (six:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (E:derives G(fixed p))(fund:derives G(subst_formula p(setup S)))(old:derives G(TypingInduction.judgment p x)):
 derives G(goal p x).
Proof. exact(Walk.run(setup S)bind(product S active)(application S active)(conversion_case S active)G p x six E fund old). Qed.
Print Assumptions run.
