(** Dependent elimination in the deletion induction. The only extra service
    at the branch boundary is a numerical room deduction on incoming data. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticFormulaActions.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Rules Services ApplicationData ApplicationPremises.
From ManuscriptDeletionWalk Require Application ApplicationWires ApplicationHidden Abstraction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
Record call G (p a w:env):Type:=Call{
 services:derives G(fixed p); incoming:derives G(Application.parent p a w);
 rank:derives G(root p a); scope_rows:derives G(all_scopes p a w); funds:derives G(price p a w);
 selected:derives G(ApplicationHidden.selected p a w);
 earlier:forall fn,derives G(goal p(child fn a));
 visible_args:forall i,i<16->derives G(Le(w i)(p 25))}.
Lemma earlier_ren G J f p a fn(m:moves G J f)(I:derives G(goal p(child fn a))):derives J(goal(act f p)(child fn(act f a))).
Proof.
 pose proof(m _ I)as h;unfold goal in h;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in h.
 eapply(eq_rect _ (derives J)h _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
 intros i hi;destruct fn;destruct i as [|[|[|[|[|[|[|i]]]]]]];try lia;unfold child,ApplicationData.fields,TypingInduction.regs;
 cbn[nth rename_term];rewrite ?classifier_ren;reflexivity.
Qed.
Lemma move G J f p a w(m:moves G J f)(c:call G p a w):call J(act f p)(act f a)(act f w).
Proof.
 destruct c as [E P R S F H I fit];constructor.
 - pose proof(m _ E)as t;rewrite Abstraction.fixed_ren in t;exact t.
 - pose proof(m _ P)as t;rewrite Application.parent_ren in t;exact t.
 - pose proof(m _ R)as t;unfold root,LookupBanks.rows in t;cbn[rename_formula]in t;rewrite !fact_rename,ManuscriptErasureSubstitute.AnswerViews.sub_ren in t;exact t.
 - pose proof(m _ S)as t;rewrite scopes_ren in t;exact t.
 - pose proof(m _ F)as t;rewrite price_ren in t;exact t.
 - pose proof(m _ H)as t;rewrite ApplicationHidden.selected_ren in t;exact t.
 - intro fn;apply earlier_ren with (G:=G);[exact m|exact(I fn)].
 - intros i hi;apply(m _ (fit i hi)).
Qed.
Definition joined(p v h:env)i:=match i with 6|7|8=>h i|9=>p 20|_=>v i end.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Lemma join_details G p a w v h (P:derives G(Application.parent p a w))
 (R:derives G(root p a))(sc:derives G(all_scopes p a w))(cost:derives G(price p a w))
 (wires:derives G(ApplicationWires.visible p a w v))(next:derives G(ApplicationHidden.produced p a w h)):
 derives G(details p a w(joined p v h)).
Proof.
 pose(req:=and_left _ _ _ P).
 pose(sh:=and_left _ _ _ wires);pose(l:=and_right _ _ _ wires);pose(inv:=and_left _ _ _ next);pose(max:=and_right _ _ _ next).
 pose(input:=and_left _ _ _(and_right _ _ _(and_left _ _ _ req))).
 pose(width:=bin_right _ _ _ _ _(left_equality _ _ _ _(and_left _ _ _ sh)input)).
 pose(body:=bin_right _ _ _ _ _ max).
 assert(d:derives G(Eq(a 0)(Succ(w 1))))by(part req).
 pose(n:=transitive _ _ _ _(shorter _ _ _ d)(inclusion _ _ _ _ cost)).
 pose(t:=joined p v h).
 assert(site:derives G(details p a w t)).
 { unfold details;apply and_intro;[exact sh|];apply and_intro;[exact R|];apply and_intro;[exact l|];apply and_intro;[exact inv|].
   apply and_intro;[exact(and_right _ _ _ sc)|unfold room;repeat first[exact max|exact n|exact width|exact body|solve[part cost]|apply and_intro]]. }
 exact site.
Qed.
Lemma assemble G p a w v h(c:call G p a w)(wires:derives G(ApplicationWires.visible p a w v))
 (next:derives G(ApplicationHidden.produced p a w h)):derives G(Application.result p a w).
Proof.
 destruct c as [E P R sc cost chosen I fit].
 exact(Application.from_children _ _ _ _ _ E P (join_details _ _ _ _ _ _ P R sc cost wires next) fit(I true)(I false)).
Qed.
Lemma with_wires G p a w v(c:call G p a w)(wires:derives G(ApplicationWires.visible p a w v)):derives G(Application.result p a w).
Proof.
 pose(raw:=model_at(raw_banks _ p(services _ _ _ _ c))10 ltac:(simpl;tauto)).
 eapply(ApplicationHidden.inspect G p a w _ raw(selected _ _ _ _ c));intros J f m h data;rewrite Application.result_ren.
 pose proof(m _ wires)as V;rewrite ApplicationWires.visible_ren in V.
 exact(assemble J(act f p)(act f a)(act f w)(act f v)h(move _ _ _ _ _ _ m c)V data).
Qed.
Lemma site_data G p a w (env:derives G(fixed p))(incoming0:derives G(Application.parent p a w))
 (fee:derives G(price p a w))(old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (op:derives G(TypingInduction.judgment p(child true a)))(arg:derives G(TypingInduction.judgment p(child false a)))
 (original0:premises G(p 2)(Succ(p 3))(original elim_app a)):(derives G(root p a)*derives G(all_scopes p a w)*derives G(ApplicationHidden.selected p a w))%type.
Proof.
 pose(b:=raw_banks _ p env);pose(inc:=transitive _ _ _ _(sz _ _ b)(zw _ _ b)).
 pose(cp:=LookupBanks.copy _ _ b 0 10 ltac:(simpl;auto)ltac:(simpl;tauto)inc).
 pose(R:=and_intro _ _ _ (cp _ _(original0 0 _ _ eq_refl))(and_intro _ _ _ (cp _ _(original0 1 _ _ eq_refl))
 (and_intro _ _ _ (cp _ _(original0 2 _ _ eq_refl))(cp _ _(original0 3 _ _ eq_refl))))).
 pose(req:=and_left _ _ _ incoming0).
 pose(sc:=scopes _ _ _ _ env old op arg req fee).
 exact(R,sc,ApplicationHidden.choose _ _ _ _ env req sc fee).
Qed.
Theorem apply_at G p a w (env:derives G(fixed p))(incoming0:derives G(Application.parent p a w))
 (fee:derives G(price p a w))(old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (op:derives G(TypingInduction.judgment p(child true a)))(arg:derives G(TypingInduction.judgment p(child false a)))
 (original0:premises G(p 2)(Succ(p 3))(original elim_app a))(I:forall fn,derives G(goal p(child fn a)))
 (fit:forall i,i<16->derives G(Le(w i)(p 25))):derives G(Application.result p a w).
Proof.
 destruct(site_data _ _ _ _ env incoming0 fee old op arg original0)as [[R sc] H].
 pose(req:=and_left _ _ _ incoming0).
 pose(c:=Call G p a w env incoming0 R sc fee H I fit).
 eapply(ApplicationWires.inspect G p a w _ env req);intros J f m v wires;rewrite Application.result_ren.
 exact(with_wires J(act f p)(act f a)(act f w)v(move _ _ _ _ _ _ m c)wires).
Qed.
(** A caller may use its ambient arithmetic hypotheses and the current
    source certificate to pay the three numerical inequalities. *)
Definition funding C:=forall G p a w,derives G(subst_formula p C)->derives G(fixed p)->
 derives G(Application.parent p a w)->derives G(TypingInduction.judgment p(coords elim_app a))->
 derives G(TypingInduction.judgment p(child true a))->derives G(TypingInduction.judgment p(child false a))->
 derives G(price p a w).
Theorem deduct C (pay:funding C):branch(And(fixed Var)C)elim_app.
Proof.
 intros G p a w ambient old head registers children original0 IH fit req.
 change(derives G(And(subst_formula p(fixed Var))(subst_formula p C)))in ambient.
 pose proof(and_left _ _ _ ambient)as env;rewrite fixed_sub in env.
 pose(op:=children 0 _ _ eq_refl);pose(arg:=children 1 _ _ eq_refl).
 exact(apply_at G p a w env req(pay _ _ _ _ (and_right _ _ _ ambient)env req head op arg)old
  (children 0 _ _ eq_refl)(children 1 _ _ eq_refl)original0
  (fun fn=>match fn as side return derives G(goal p(child side a)) with
   |true=>IH 0 (ApplicationData.fields true a) eq_refl
   |false=>IH 1 (ApplicationData.fields false a) eq_refl end)fit).
Qed.
Print Assumptions apply_at.
Print Assumptions deduct.
