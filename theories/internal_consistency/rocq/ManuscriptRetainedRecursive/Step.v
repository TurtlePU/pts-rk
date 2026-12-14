(** A retained abstraction selects one bounded key for its actual typing
    and labels. The recursion clock on the old proof is independent of
    the large receiver's deletion credit. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFormulaActions
 ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticEquality ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram GradeInduction.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result.
From ManuscriptPassCertificateCost Require Double Nested Physical Renewal.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Child Abstraction LambdaRule.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachInduction Require State.
From ManuscriptRetainedEntry Require Entry Parent View Credit Carry.
From ManuscriptRetainedPrice Require Shell Transfer.
From ManuscriptRetainedBudget Require Budget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation coords0:= (Rules.coords intro_lam).
Definition pair(p x w:env) q:=CertificateLabels.paired(p 16)(p 17)(p 14)(p 15)
 (w 1)(w 3)(w 4)q(w 11)(w 12)(w 13)(x 6).
Definition selected(p x w:env)d h:=BEx(Q(Budget.height d h))(pair(act S p)(act S x)(act S w)(Var 0)).
Lemma selected_ren p x w d h f:
 rename_formula f(selected p x w d h)=selected(act f p)(act f x)(act f w)(rn f d)(rn f h).
Proof. unfold selected,BEx,pair,mapped;cbn [rename_formula];rewrite Result.pair_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma bounded_selected p x w d h:bounded(selected p x w d h).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma put G p x w d h q (row:derives G(pair p x w q))(price:le G q(Q(Budget.height d h))):
 derives G(selected p x w d h).
Proof.
 apply(ex_intro _ _ q);unfold inst,selected,pair,mapped,CertificateLabels.paired,CertificateLabels.row,
 GradeInduction.typed;cbn [subst_formula];rewrite !fact_subst;
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term;exact(and_intro _ _ _ price row).
Qed.

Local Abbreviation comp g f:=(fun i=>g(f i)).
Local Abbreviation twice g f a:=(act g(act f a)).
Lemma synchronize G p a w t f g i
 (site:View.data G(act(comp g f)p)(act(comp g f)a)(act(comp g f)w)(act(comp g f)t))
 (paid:Credit.funded G(twice g f p)(twice g f a)(twice g f w)(twice g f t)i):
 Credit.funded G(act(comp g f)p)(act(comp g f)a)(act(comp g f)w)(act(comp g f)t)i.
Proof.
 destruct paid as [pred z fits ins guard].
 assert(fields:forall l,Credit.state(twice g f a)(twice g f w)(twice g f t)i l=
   Credit.state(act(comp g f)a)(act(comp g f)w)(act(comp g f)t)i l).
 { intro l;unfold Credit.state,Child.priced,Abstraction.state,mapped;rewrite !rename_term_comp;reflexivity. }
 constructor.
 - unfold mapped in pred;rewrite rename_term_comp in pred;exact pred.
 - apply eq_reflexivity.
 - intros l hi;rewrite <-fields;specialize(fits l hi);unfold mapped in fits;rewrite rename_term_comp in fits;exact fits.
 - apply and_intro;[exact(View.request(View.observed site))|].
   pose proof(and_right _ _ _ ins)as c.
   unfold Invariant.credit in c|-*.
   change (derives G(And(Le(twice g f p 20)(Q(Succ(twice g f w 14))))
     (And(Le(twice g f t 8)(Q(Succ(twice g f w 14))))
      (And(Le(twice g f a 8)(Q i))(Le(Q(Double.score(Succ(twice g f w 14))i))
      (ArithmeticTermTowerBounds.iterate 32(twice g f p 21)))))))in c.
   unfold mapped in c;rewrite !rename_term_comp in c;exact c.
 - unfold Credit.state;rewrite State.stable;exact(View.reached(View.observed site)).
Qed.
Lemma read G p x w d h Z (has:derives G(selected p x w d h))
 (use:forall J f,moves G J f->forall q,derives J(pair(act f p)(act f x)(act f w)q)->
   le J q(Q(Budget.height(rn f d)(rn f h)))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact has|].
 match goal with |-derives (?A :: ?I) _=>exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G A)
 (Var 0)(and_right _ _ _(here I A))(and_left _ _ _(here I A)))end. Qed.
Record prices G(p x w:env)d h:Type:=Prices {
 caps:derives G(Shell.child_caps w(Q d)(Q d)(Q d));
 operand:le G(w 9)(Q d);
 original:le G(x 0)(Q h);
 workspace:le G(Q(Budget.height d h))(p 21);
 write_room:le G(Q(Budget.height d h))(p 22)
}.
Arguments caps {_ _ _ _ _ _}. Arguments operand {_ _ _ _ _ _}.
Arguments original {_ _ _ _ _ _}. Arguments workspace {_ _ _ _ _ _}. Arguments write_room {_ _ _ _ _ _}.
Lemma move G J f p x w d h (m:moves G J f)(src:prices G p x w d h):
 prices J(act f p)(act f x)(act f w)(rn f d)(rn f h).
Proof. destruct src as [c u k s r];exact(Prices _ _ _ _ _ _ (m _ c)(m _ u)(m _ k)(m _ s)(m _ r)). Qed.

Lemma caps_raise G w d (c:derives G(Shell.child_caps w(Q d)(Q d)(Q d))):
 derives G(Shell.child_caps w(Q(Succ d))(Q(Succ d))(Q(Succ d))).
Proof.
 pose(up:=fun x(b:le G x(Q d))=>transitive _ _ _ _ b(Double.bump 1 G d)).
 exact(and_intro _ _ _ (up _ (and_left _ _ _ c))(and_intro _ _ _
   (up _ (and_left _ _ _(and_right _ _ _ c)))(up _ (and_right _ _ _(and_right _ _ _ c))))).
Qed.
Lemma next G p a w t d h i j (site:View.data G p a w t)(pr:prices G p(coords0 a)w d h)
 (pred:derives G(Eq h(Succ j)))(old:le G(a 8)(Q j)):
 prices G p(body_row a)(Credit.state a w t i)(Succ d)j.
Proof.
 pose(view:=View.observed site).
 pose(less:=transitive _ _ _ _ (Physical.steps_grow 63 G (Budget.height(Succ d)j))(Budget.descend G d h j pred)).
 pose(fit:=Double.mono G _ _ less).
 constructor.
 - exact(caps_raise G _ _ (Shell.inherit _ _ _ _ _ _ _(View.shape view)(caps pr))).
 - exact(Nested.square _ _ _ _ (operand pr)(View.square view)).
 - exact old.
 - exact(transitive _ _ _ _ fit(workspace pr)).
 - exact(transitive _ _ _ _ fit(write_room pr)).
Qed.
Lemma charge G p a w t d h j q (site:View.data G p a w t)(pr:prices G p(coords0 a)w d h)
 (pred:derives G(Eq h(Succ j)))(small:le G q(Q(Budget.height(Succ d)j))):
 le G(Parent.key a t q)(Q(Budget.height d h)).
Proof.
 pose(z:=Budget.height(Succ d)j).
 assert(incl:le G d z)by(eapply transitive;[apply successor_right,reflexive|apply Budget.allowance]).
 pose(key:=Shell.from_caps G a w t q d z z(View.shape(View.observed site))(caps pr)small incl(reflexive _ _)).
 exact(transitive _ _ _ _ key(Double.mono _ _ _(transitive _ _ _ _
 (Renewal.step_count G 17 63 z ltac:(lia))(Budget.descend G d h j pred)))).
Qed.

Lemma parent_ren p a w d h f:
 rename_formula f(selected p(coords0 a)w d h)=selected(act f p)(coords0(act f a))(act f w)(rn f d)(rn f h).
Proof. rewrite selected_ren;reflexivity. Qed.
Lemma parent_move G J f p a w d h (m:moves G J f)(pr:prices G p(coords0 a)w d h):
 prices J(act f p)(coords0(act f a))(act f w)(rn f d)(rn f h).
Proof.
 pose(rr:=move _ _ _ _ _ _ _ _ m pr);destruct rr as [c u pr0 s r].
 unfold mapped in pr0;rewrite Abstraction.head_ren in pr0 by (cbn;auto).
 exact(Prices _ _ _ _ _ _ c u pr0 s r).
Qed.
Definition trained G p a w t d h:=forall J f,moves G J f->forall i j,
 let pp:=act f p in let aa:=act f a in let ww:=act f w in let tt:=act f t in
 View.data J pp aa ww tt->Credit.funded J pp aa ww tt i->derives J(Eq(rn f h)(Succ j))->
 prices J pp(body_row aa)(Credit.state aa ww tt i)(Succ(rn f d))j->
 derives J(selected pp(body_row aa)(Credit.state aa ww tt i)(Succ(rn f d))j).
Lemma finish G p a w t d h i j (site:View.data G p a w t)(pr:prices G p(coords0 a)w d h)
 (pred:derives G(Eq h(Succ j)))
 (body:derives G(selected p(body_row a)(Credit.state a w t i)(Succ d)j)):
 derives G(selected p(coords0 a)w d h).
Proof.
 eapply(read _ _ _ _ _ _ _ body);intros J f m q typed small.
 rewrite parent_ren.
 pose(site':=Carry.site _ _ _ _ _ _ _ m site).
 pose(pr':=parent_move _ _ _ _ _ _ _ _ m pr).
 pose(key:=charge _ _ _ _ _ _ _ _ _ site' pr' (m _ pred) small).
 assert(child:derives J(Parent.child(act f p)(act f a)(act f w)(act f t)q)).
 { unfold pair,mapped in typed;change (derives J(CertificateLabels.paired (rn f(p 16))(rn f(p 17))(rn f(p 14))(rn f(p 15))
    (Succ(rn f(w 1)))(rn f(TypingProgram.extend(w 3)(t 0)))(rn f(TypingProgram.extend(w 4)(a 9)))q
    (rn f(t 1))(rn f(t 4))(rn f(t 2))(rn f(a 10))))in typed.
   unfold TypingProgram.extend in typed;rewrite !ArithmeticBinaryConstructors.binary_rename in typed;exact typed. }
 apply(put _ _ _ _ _ _ (Parent.key(act f a)(act f t)q));[|exact key].
 exact(Parent.write _ _ _ _ _ _ site' child(transitive _ _ _ _ key(write_room pr'))).
Qed.

Theorem from_view G p a w t d h (site:View.data G p a w t)
 (pr:prices G p(coords0 a)w d h)(solve:trained G p a w t d h):
 derives G(selected p(coords0 a)w d h).
Proof.
 eapply(Budget.child G(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)h _ (original pr)).
 intros J f m j pred old.
 pose(view:=Carry.site _ _ _ _ _ _ _ m site).
 eapply(Credit.from_view _ _ _ _ _ _ view).
 intros I g mv i _ big.
 pose(mm:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv).
 pose(site':=Carry.site _ _ _ _ _ _ _ mm site).
 pose(big':=synchronize _ _ _ _ _ _ _ _ site' big).
 pose(pr':=parent_move _ _ _ _ _ _ _ _ mm pr).
 pose proof(mv _ pred)as predecessor;change(derives I(Eq(rn g(rn f h))(Succ(rn g j))))in predecessor;
 rewrite rename_term_comp in predecessor.
 pose proof(mv _ old)as child_key;change(le I(rn g(rn f(a 8)))(Q(rn g j)))in child_key;
 rewrite rename_term_comp in child_key.
 pose(prices':=next _ _ _ _ _ _ _ i _ site' pr' predecessor child_key).
 pose(row:=solve I _ mm i _ site' big' predecessor prices').
 rewrite ArithmeticDomainSyntax.rename_formula_comp,parent_ren.
 exact(finish _ _ _ _ _ _ _ i _ site' pr' predecessor row).
Qed.

Theorem from_packet G p a w d h (ambient:derives G(subst_formula p Entry.ambient))
 (old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))(data:LambdaRule.packet G p a w)
 (reached:derives G(Request.test State.formula p(coords0 a)w))(pr:prices G p(coords0 a)w d h)
 (solve:forall J f,moves G J f->forall t,View.data J(act f p)(act f a)(act f w)t->
   trained J(act f p)(act f a)(act f w)t(rn f d)(rn f h)):
 derives G(selected p(coords0 a)w d h).
Proof.
 eapply(Entry.from_packet _ _ _ _ _ ambient old data reached);intros J f m t site.
 rewrite parent_ren;exact(from_view _ _ _ _ _ _ _ site(parent_move _ _ _ _ _ _ _ _ m pr)(solve J f m t site)).
Qed.
Print Assumptions put.
Print Assumptions read.
Print Assumptions next.
Print Assumptions charge.
Print Assumptions from_view.
Print Assumptions from_packet.

