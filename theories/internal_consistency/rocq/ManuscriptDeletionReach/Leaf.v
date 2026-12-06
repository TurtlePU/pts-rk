(** Physical clauses with no recursive Rule child. The product consumes the
    erasure of the active operand at this particular guarded request. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallBounds.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From AgreementIntegration Require AgreementRebase.
From ManuscriptDeletionWalk Require Import Invariant Rules Services.
From ManuscriptDeletionWalk Require Product ProductRule FamilyCut Walk ProductFunding Sort VariableRule.
From ManuscriptDeletionReach Require Request Driver.
From ManuscriptDeletionConversion Require Bank.
From ManuscriptDeletionJoint Require Six.
From ManuscriptProbeTelescope Require TypingInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition no_typing_child k:=forall a j ys,
 nth_error(recursive_rows k a)j<>Some(ArithmeticCheckerProgram.Rule,ys).
Lemma adapt R C k (leaf:no_typing_child k)(old:Rules.branch C k):Driver.branch R C k.
Proof.
 intros G p a w env M head fits rows raw IH local guarded req.
 apply(old G p a w env M head fits rows raw);[|exact local|exact req].
 intros j ys hit;exact(False_rect _ (leaf a j ys hit)).
Qed.
Lemma sort R C:Driver.branch R (Walk.setup C)ax_sort.
Proof. apply adapt;[intros a [|[|j]] ys;try destruct j;discriminate|exact(Walk.with_funding C _ Sort.deduct)]. Qed.
Lemma variable R C:Driver.branch R (Walk.setup C)ax_var.
Proof. apply adapt;[intros a [|[|j]] ys;try destruct j;discriminate|exact(Walk.with_funding C _ VariableRule.deduct)]. Qed.
Definition live R C:=forall G p a w Z,derives G(subst_formula p C)->derives G(Bank.ready p)->
 derives G(Six.widths p)->derives G(Services.fixed p)->derives G(Request.test R p(Rules.coords ax_pi a)w)->
 derives G(Invariant.inputs p(Rules.coords ax_pi a)w)->
 (forall J f,moves G J f->forall z,Bank.live J(mapped(rn f)p)(mapped(rn f)w)z->
 derives J(rename_formula f Z))->derives G Z.
Theorem product R C (supply:live R C):Driver.branch R (Walk.setup(Six.setup C))ax_pi.
Proof.
 intros G p a w ambient old head registers children original I fit guarded req.
 change(derives G(And(subst_formula p(fixed Var))(subst_formula p (Six.setup C))))in ambient.
 pose proof(and_left _ _ _ ambient)as E;rewrite fixed_sub in E.
 pose(b:=raw_banks _ p E);pose(inc:=transitive _ _ _ _(sz _ _ b)(zw _ _ b)).
 pose(cp:=LookupBanks.copy _ _ b 0 10 ltac:(simpl;auto)ltac:(simpl;tauto)inc).
 pose(gr:=and_intro _ _ _ (cp _ _(original 0 _ _ eq_refl))(and_intro _ _ _ (cp _ _(original 1 _ _ eq_refl))
 (and_intro _ _ _ (cp _ _(original 2 _ _ eq_refl))(cp _ _(original 3 _ _ eq_refl))))).
 pose(D:=ProductRule.Site G p a w E req gr fit).
 destruct(Six.resources _ _ _ (and_right _ _ _ ambient))as [[ready widths] extra].
 pose(F:=and_left _ _ _ widths).
 assert(A:derives G(ProductFunding.active p w)).
 { eapply(supply G p a w _ extra ready widths E guarded req).
   intros J f m z [[code size] erased].
   unfold ProductFunding.active;cbn [rename_formula];rewrite FamilyCut.has_ren.
   exact(and_intro _ _ _ (FamilyCut.put _ _ _ _ _ z code)size). }
 pose(size:=ProductFunding.cap G p a w D old head F A).
 pose(raw:=model_at b 10 ltac:(simpl;tauto));pose(M:=receiver _ p 0 _ eq_refl E).
 pose(copy:=fun xs(d:derives G(fact(p 1)(Succ(p 0))Code xs))=>
 AgreementRebase.store G(p 3)(p 2)(p 0)(p 1)(p 12)(p 13)(p 14)(p 15)Code xs
 (model_at b 0 ltac:(simpl;auto))raw inc old M(receiver _ p 10 _ eq_refl E)d).
 assert(depth:derives G(Eq(a 0)(Succ(w 1))))by(part (and_left _ _ _ req)).
 pose(dom:=transport_input _ _ _ _ _ _ _ _ depth(eq_reflexivity _ _)(copy _ (children 1 _ _ eq_refl))).
 pose(cod:=transport_input _ _ _ _ _ _ _ _ (successor _ _ _ depth)(eq_reflexivity _ _)(copy _ (children 2 _ _ eq_refl))).
 pose(n:=ArithmeticCallBounds.forget_successor _ _ _(left_equality _ _ _ _ depth(registers 0 ltac:(cbn;lia)))).
 pose(dn:=transitive _ _ _ _ n(transitive _ _ _ _ (and_left _ _ _ F)(ArithmeticTermTowerBounds.increasing 108 G(p 30)))).
 assert(room:derives G(Le(it 512(it 108(p 30)))(p 12))).
 { rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[|exact(and_right _ _ _ F)];apply ArithmeticTermTowerBounds.height_monotone;lia. }
 change(derives G(ProductRule.result p a w)).
 eapply(FamilyCut.read G(p 14)(p 15)(w 1)(w 5)_ (and_left _ _ _ A));intros J f m z active0;rewrite ProductRule.result_ren.
 pose proof(m _ dom)as left;pose proof(m _ cod)as right;rewrite erases_ren in left,right.
 pose proof(m _ room)as fee;cbn[rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 exact(ProductRule.at_cut J _ _ _ z _ (ProductRule.move _ _ _ _ _ _ m D)(and_intro _ _ _ left right)active0(m _ dn)(m _ size)fee).
Qed.

Theorem run R C (small:bounded R)(op:live R C)
 (lam:Driver.branch R(Walk.setup(Six.setup C))intro_lam)
 (app:Driver.branch R(Walk.setup(Six.setup C))elim_app)
 (conv:Driver.branch R(Walk.setup(Six.setup C))conversion)
 G p x (model:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (fixed:derives G(Services.fixed p))(ready:derives G(Bank.ready p))
 (widths:derives G(Six.widths p))(ambient:derives G(subst_formula p C))
 (old:derives G(TypingInduction.judgment p x)):derives G(Request.goal R p x).
Proof.
 refine(Driver.run R(Walk.setup(Six.setup C))small _ G p x model _ old).
 - intros k h;destruct k;cbn in h;try solve[exfalso;intuition discriminate].
   + apply sort.
   + apply variable.
   + exact(product R C op).
   + exact lam.
   + exact app.
   + exact conv.
 - unfold Walk.setup,Six.setup;cbn [subst_formula].
   rewrite Services.fixed_sub,Bank.ready_sub,Six.widths_sub.
   exact(and_intro _ _ _ fixed(and_intro _ _ _ ready(and_intro _ _ _ widths ambient))).
Qed.
Print Assumptions sort.
Print Assumptions variable.
Print Assumptions product.
Print Assumptions run.
