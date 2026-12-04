(** Bounded paired induction at the actual table handles. The account follows
    the target contexts under a binder. A physical child can reuse those
    handles within the same quantifier bound independently of its proof key. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From ManuscriptFinalWalk Require Telescope.
From ManuscriptWholePair Require Walk Schema Request Children.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptComparisonNodes Require SelectedNode ClauseView.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Schema.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Record guard G(e v:env):Type:=Guard {
 account:derives G(Telescope.account(t e 0)(v 6)(v 7)(v 8));
 raw_room:le G(v 22)(v 15);
 tables:forall i,15<=i<21 ->le G(v i)(e 0)
}.
Definition bounds Q (v:env):=And(Le(v 15)Q)(And(Le(v 16)Q)(And(Le(v 17)Q)
 (And(Le(v 18)Q)(And(Le(v 19)Q)(Le(v 20)Q))))).
Definition safe W Q (v:env):=And(Telescope.account W(v 6)(v 7)(v 8))(And(Le(v 22)(v 15))(bounds Q v)).
Lemma encode G e v (good:guard G e v):derives G(safe(t e 0)(e 0)v).
Proof. destruct good as [ok rw sized]. unfold safe,bounds. repeat first[exact ok|exact rw|apply and_intro|apply sized;lia]. Qed.
Lemma decode G e v (good:derives G(safe(t e 0)(e 0)v)):guard G e v.
Proof. constructor;[exact(and_left _ _ _ good)|exact(and_left _ _ _(and_right _ _ _ good))|].
 pose(rows:=and_right _ _ _(and_right _ _ _ good)). intros i inside.
 unfold bounds in rows.
 do 15 (destruct i as [|i];[lia|]).
 do 5 (destruct i as [|i];[exact(and_left _ _ _ rows)|apply and_right in rows]).
 destruct i;[exact rows|lia].
Qed.
Definition move G J f e v (m:mv G J f)(g:guard G e v):guard J(act f e)(act f v).
Proof. destruct g as [acc rw fits]. constructor;[pose proof(m _ acc)as moved;rewrite Telescope.moved in moved;exact moved|exact(m _ rw)|intros i lim;exact(m _ (fits i lim))]. Qed.
Definition children G e k a b:=forall J f,mv G J f->forall i,i<SubjectTags.kids k->forall u,
 let p:=rn f(SelectedNode.subtree k b i) in
 Schema.fit J(act f e)u->
 derives J(Eq(rn f(nth i(ClauseView.subjudgments k a)Zero))(tj(u 0)(u 1)(u 2)(u 3)))->
 derives J(SubjectTags.row(Storage.ceiling(rn f(t e 0)))(rn f(e 1))p(u 4)(u 5))->
 derives J(Walk.rest(act f e)p u)->guard J(act f e)u->derives J(Request.result u).
Definition writer k:=forall G e c v a b,Schema.world G e->derives G(Request.inputs(t e)(e 1)c v)->
 Walk.site G e c v k a b->guard G e v->children G e k a b->derives G(Request.result v).
Definition job W T Q c v:=Imp(And(Request.inputs W T c v)(safe(W 0)Q v))(Request.result v).
Definition template(_:bool):=job(fun i=>Var(26+i))(Var 25)(Var 24)(Var 23)Var.
Lemma value b e c v:instance 23 template b e c v=job(t e)(e 1)(e 0)c v.
Proof.
 unfold instance,template,job;cbn[subst_formula];rewrite Request.inputs_sub,Request.result_sub.
 unfold safe,bounds;cbn[subst_formula];rewrite Telescope.sub;reflexivity.
Qed.
Lemma small W T Q c v:bounded(job W T Q c v).
Proof.
 pose proof(Request.small W T c v)as old. inversion old;subst.
 unfold job;apply bounded_imp;[apply bounded_and;[assumption|]|assumption].
 unfold safe,bounds,Telescope.account,Storage.paid,ArithmeticPairEnvelope.envelope.
 repeat first[apply bounded_and|constructor].
Qed.
Definition prior e c:=past(both 23 template)e c.
Lemma descend G e c v k a b (site:Walk.site G e c v k a b)
 (req:derives G(Request.inputs(t e)(e 1)c v))(prev:derives G(prior e c)):children G e k a b.
Proof.
 intros J f m i inside u p fit judgment tag more good.
 pose(src:=and_left _ _ _ req). pose(old:=and_left _ _ _ src).
 pose(occ:=and_left _ _ _(and_right _ _ _ src)).
 pose(loc:=Children.at_slot G(t e 20)(t e 8)c k b i inside(SelectedNode.root site)
   (occ,Payment.within _ _ _ _ _ 0 old)).
 pose proof(m _ (SelectedNode.children site i inside))as raw;rewrite fact_rename in raw.
 pose proof(m _ (and_left _ _ _ loc))as pos;rewrite PhysicalOccurrence.occurs_ren in pos.
 pose proof(m _ prev)as h;unfold prior in h;rewrite past_ren in h.
 pose proof(child J 23 template true(act f e)(rn f c)p u h (m _ (and_right _ _ _ loc)) fit)as call;rewrite value in call.
 eapply imp_elim;[exact call|]. apply and_intro;[|exact(encode _ _ _ good)].
 apply and_intro;[|exact more];apply and_intro;[|exact(and_intro _ _ _ pos tag)].
 eapply two_equal;[apply eq_reflexivity|exact judgment|exact raw].
Qed.

Definition step:=forall G e c v,Schema.world G e->derives G(prior e c)->
 derives G(Request.inputs(t e)(e 1)c v)->guard G e v->derives G(Request.result v).
Section Fold.
Variable advance:step.
Local Lemma layer_at G e c (world:Schema.world G e)(P:derives G(prior e c)):
 derives G(at_index(layer 23 template true)e c).
Proof.
 unfold at_index,layer;rewrite ArithmeticUniversalBlocks.block_subst;apply ArithmeticBoundedQuantifierBlocks.introduce.
 pose(f:=fun i=>23+i). pose(m:=fun A (d:derives G A)=>push 23(e 0)G A d).
 pose proof(m _ P)as p;unfold ArithmeticQuantifierBlocks.raise,prior in p;rewrite past_ren in p.
 assert(F:derives (ArithmeticBoundedQuantifierBlocks.context 23(e 0)G)(instance 23 template true(act f e)(rn f c)Var)).
 { rewrite value;apply imp_intro. apply(advance _ (act f e)(rn f c)Var).
   - eapply(Schema.move G _ f e);[|exact world];intros A d;apply under;exact(m _ d).
   - apply under;exact p.
   - eapply and_left;apply here.
   - apply decode;eapply and_right;apply here. }
 unfold instance in F;refine(eq_rect _ (derives _) F _ _).
 apply subst_formula_ext;intro i;unfold join;destruct(i <? 23)eqn:E.
 - symmetry;apply ArithmeticGroundHornSyntax.lifts_before,Nat.ltb_lt,E.
 - apply Nat.ltb_ge in E;replace i with(23+(i-23))at 2 by lia.
   rewrite ArithmeticGroundHornSyntax.lifts_after;destruct(i-23);reflexivity.
Qed.
Lemma fold G e c v (world:Schema.world G e)(fits:Schema.fit G e v)
 (req:derives G(Request.inputs(t e)(e 1)c v))(g:guard G e v):derives G(Request.result v).
Proof.
 assert(all_keys:derives G(All(prop(both 23 template)e))).
 { apply ArithmeticStrongInduction.course_of_values.
   - apply ArithmeticFiniteSetActions.substitution_bounded,bounded_and;apply alls_bounded,small.
   - apply all_intro,imp_intro;apply and_intro;apply layer_at.
     all:first[apply(Schema.move G _ S e(ArithmeticSourceModelWitnesses.under_binder _ _)world)|
      unfold prior,past,ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here]. }
 pose proof(all_elim _ _ c all_keys)as point;rewrite prop_inst in point.
 pose proof(read G 23 template true e c v point fits)as call;rewrite value in call.
 exact(imp_elim _ _ _ call(and_intro _ _ _ req(encode _ _ _ g))).
Qed.
End Fold.
Theorem run (write:forall k,writer k) G e c v (world:Schema.world G e)
 (fit:Schema.fit G e v)(req:derives G(Request.inputs(t e)(e 1)c v))(good:guard G e v):derives G(Request.result v).
Proof.
 refine(fold _ G e c v world fit req good).
 intros I a key u env past query ok. pose(entry:=Agreement.entry _ _ _ env).
 pose(raw:=and_left _ _ _(and_left _ _ _ entry)). pose(src:=and_left _ _ _ query).
 eapply(SelectedNode.inspect _ _ _ _ _ _ _ _ _ _ _ _ _ raw(Agreement.tagger _ _ _ env)
  (and_left _ _ _ src)(and_right _ _ _(and_right _ _ _ src))).
 intros J f k b h m seen;rewrite Schema.result_ren.
 pose proof(m _ query)as asked;rewrite Schema.inputs_ren in asked.
 pose proof(m _ past)as prev;unfold prior in prev;rewrite past_ren in prev.
 apply(write k J(act f a)(rn f key)(act f u)b h(Schema.move _ _ _ _ m env)asked seen(move _ _ _ _ _ m ok)).
 exact(descend _ _ _ _ _ _ _ seen asked prev).
Qed.
Print Assumptions run.
