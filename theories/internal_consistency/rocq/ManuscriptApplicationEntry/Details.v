(** Recover the omitted classifier square and the four visible wires from
    the reached request and the literal premises of its application rule. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticSourceStageSelection.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptDeletionWalk Require Import Invariant Services ApplicationData ApplicationPremises.
From ManuscriptDeletionWalk Require Application ApplicationWires ApplicationHidden ApplicationWindow ApplicationOperand ApplicationRule Abstraction.
From ManuscriptDeletionJoint Require Six.
From ManuscriptReachInduction Require State.
From ManuscriptReachPrice Require Geometry.
From ManuscriptErasureSubstitute Require AnswerViews.
From ManuscriptRetainedChain Require Reached.
From ManuscriptApplicationEntry Require View.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Record base G (p a w:env):Type:=Base {
 fixed0:derives G(fixed p);
 parent:derives G(Application.parent p a w);
 rank:derives G(root p a);
 scopes:derives G(all_scopes p a w);
 fee:derives G(price p a w);
 selected:derives G(ApplicationHidden.selected p a w)
}.
Lemma prepare G p a w (site:Reached.site G p(View.head a)w)(kids:View.kids G p a)(raw:View.raw G p a):base G p a w.
Proof.
 pose(env:=Reached.fixed site);pose(input:=and_left _ _ _(Reached.service site));pose(guard:=and_right _ _ _(Reached.service site)).
 destruct(Six.resources _ _ _ (Reached.ambient site))as [[ready widths] extra].
 pose(op:=kids 0 _ _ eq_refl);pose(arg:=kids 1 _ _ eq_refl);pose(old:=and_left _ _ _(and_left _ _ _ widths)).
 assert(pay:derives G(price p a w)).
 { apply(ApplicationWindow.sufficient G p a w(p 30)(and_right _ _ _ widths)).
   apply(ApplicationWindow.earlier_inputs _ _ _ _ _ op arg
    (transitive _ _ _ _ old(ArithmeticTermTowerBounds.increasing 1008 G(p 30)))).
   eapply(State.live _ elim_app _ _ _ _ _ extra ready widths env guard input).
   intros J f m z [[code size] erased];cbn[rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename.
   exact(ApplicationOperand.from_domain _ _ _ _ (m _ old)size). }
 destruct(ApplicationRule.site_data G p a w env input pay(Reached.old site)op arg raw)as [[rk sc] sel].
 exact(Base _ _ _ _ env input rk sc pay sel).
Qed.
Lemma move G J f p a w(m:moves G J f)(base0:base G p a w):base J(act f p)(act f a)(act f w).
Proof.
 destruct base0 as [env P rk sc pay sel];constructor.
 - pose proof(m _ env)as v;rewrite Abstraction.fixed_ren in v;exact v.
 - pose proof(m _ P)as v;rewrite Application.parent_ren in v;exact v.
 - pose proof(m _ rk)as v;unfold root,LookupBanks.rows in v;cbn [rename_formula]in v;
   rewrite !fact_rename,AnswerViews.sub_ren in v;exact v.
 - pose proof(m _ sc)as v;rewrite scopes_ren in v;exact v.
 - pose proof(m _ pay)as v;rewrite price_ren in v;exact v.
 - pose proof(m _ sel)as v;rewrite ApplicationHidden.selected_ren in v;exact v.
Qed.
Lemma compose p a w t f g:details(act g(act f p))(act g(act f a))(act g(act f w))t=
 details(act(fun i=>g(f i))p)(act(fun i=>g(f i))a)(act(fun i=>g(f i))w)t.
Proof. unfold details,shape,root,leaves,invisible,scoped,room,classifier,cut,LookupBanks.rows,bank,mapped;
 rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Theorem open_details G p a w Z (site:Reached.site G p(View.head a)w)(kids:View.kids G p a)(raw:View.raw G p a)
 (use:forall J f,moves G J f->forall t,derives J(details(act f p)(act f a)(act f w)t)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(b:=prepare G p a w site kids raw).
 eapply(ApplicationWires.inspect G p a w _ (Reached.fixed site)(and_left _ _ _(parent _ _ _ _ b))).
 intros J f m v visible.
 pose(b':=move _ _ _ _ _ _ m b);pose(E:=fixed0 _ _ _ _ b').
 eapply(ApplicationHidden.inspect J(act f p)(act f a)(act f w)_ (model_at(raw_banks _ _ E)10 ltac:(cbn;tauto))(selected _ _ _ _ b')).
 intros I g mv hidden found.
 destruct(move _ _ _ _ _ _ mv b')as [env P rk sc pay sel].
 pose proof(mv _ visible)as vis;rewrite ApplicationWires.visible_ren in vis.
 pose(all:=ApplicationRule.join_details _ _ _ _ _ _ P rk sc pay vis found).
 rewrite compose in all. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 exact(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv)_ all).
Qed.
Print Assumptions open_details.
