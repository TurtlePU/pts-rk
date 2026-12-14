(** Writer callbacks run after simultaneous inversion of the small original
    checker and the source tagger. Their only recursive service accepts a
    literal child slot and its actual subjudgment. Receivers and chosen
    formations may change under a binder and under an EA quantifier. *)
From Stdlib Require Import List Lia.
From ManuscriptWholePair Require Children Request Schema.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptComparisonNodes Require SelectedNode ClauseView.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Schema.trace.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Definition site G e c v:=SelectedNode.view G(t e 20)(t e 21)(Storage.ceiling(t e 0))(e 1)
 c(v 0)(v 1)(v 2)(v 3)(v 4)(v 5).
Definition rest e c v:=And(Request.choice(t e)(e 1)v)
 (And(Request.prefix(t e)(e 1)v)(And(Request.banks v)(Request.funds(t e)c v))).
Definition children G e k a b:=forall J f,mv G J f->forall i,i<SubjectTags.kids k->forall u,
 let p:=rn f(SelectedNode.subtree k b i) in
 Schema.fit J(act f e)u->
 derives J(Eq(rn f(nth i(ClauseView.subjudgments k a)Zero))(tj(u 0)(u 1)(u 2)(u 3)))->
 derives J(SubjectTags.row(Storage.ceiling(rn f(t e 0)))(rn f(e 1))p(u 4)(u 5))->
 derives J(rest(act f e)p u)->derives J(Request.result u).
Definition writer k:=forall G e c v a b,Schema.world G e->derives G(Request.inputs(t e)(e 1)c v)->
 site G e c v k a b->children G e k a b->derives G(Request.result v).
Theorem subtree G e c v k a b(site0:site G e c v k a b)(req:derives G(Request.inputs(t e)(e 1)c v))
 (past:derives G(Schema.prior e c)):children G e k a b.
Proof.
 intros J f m i inside u p fit judgment tag more.
 pose(src:=and_left _ _ _ req). pose(old:=and_left _ _ _ src).
 pose(occ:=and_left _ _ _(and_right _ _ _ src)).
 pose(loc:=Children.at_slot G(t e 20)(t e 8)c k b i inside(SelectedNode.root site0)
   (occ,Payment.within _ _ _ _ _ 0 old)).
 pose proof(m _ (SelectedNode.children site0 i inside))as raw;rewrite fact_rename in raw.
 pose proof(m _ (and_left _ _ _ loc))as pos;rewrite PhysicalOccurrence.occurs_ren in pos.
 pose proof(m _ past)as prior;unfold Schema.prior in prior;rewrite past_ren in prior.
 apply(Schema.get J(act f e)(rn f c)p u prior(m _ (and_right _ _ _ loc))fit).
 apply and_intro;[|exact more];apply and_intro;[|exact(and_intro _ _ _ pos tag)].
 eapply two_equal;[apply eq_reflexivity|exact judgment|exact raw].
Qed.

(** Direct tag-aware invocation for the seven carried typing edges. *)
Theorem at_port G e c v k a b i j x l (edge:Children.port k i j x l)
 (site0:site G e c v k a b)(calls:children G e k a b)
 J f(m:mv G J f)u
 (full:u 4=rn f(b x))(marks:u 5=rn f(b l))
 (fit:Schema.fit J(act f e)u)
 (judgment:derives J(Eq(rn f(nth i(ClauseView.subjudgments k a)Zero))(tj(u 0)(u 1)(u 2)(u 3))))
 (more:derives J(rest(act f e)(rn f(SelectedNode.subtree k b i))u)):derives J(Request.result u).
Proof.
 pose(pair:=Children.inspect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ edge site0).
 pose proof(m _ (and_right _ _ _ pair))as tag;unfold SubjectTags.row in tag;rewrite fact_rename in tag.
 cbn[rename_term map]in tag;rewrite TagPackets.ceiling_ren in tag.
 apply(calls J f m i ltac:(destruct edge;cbn;lia)u fit judgment);[rewrite full,marks;exact tag|exact more].
Qed.
Theorem run (write:forall k,writer k) G e c v (world:Schema.world G e)
 (fit:Schema.fit G e v)(req:derives G(Request.inputs(t e)(e 1)c v)):derives G(Request.result v).
Proof.
 refine(Schema.run _ G e c v world fit req).
 intros I a key u env past query. pose(entry:=Agreement.entry _ _ _ env).
 pose(raw:=and_left _ _ _(and_left _ _ _ entry)). pose(src:=and_left _ _ _ query).
 eapply(SelectedNode.inspect _ _ _ _ _ _ _ _ _ _ _ _ _ raw(Agreement.tagger _ _ _ env)
  (and_left _ _ _ src)(and_right _ _ _(and_right _ _ _ src))).
 intros J f k b h m seen;rewrite Schema.result_ren.
 pose proof(m _ query)as asked;rewrite Schema.inputs_ren in asked.
 pose proof(m _ past)as prev;unfold Schema.prior in prev;rewrite past_ren in prev.
 apply(write k J(act f a)(rn f key)(act f u)b h(Schema.move _ _ _ _ m env)asked seen).
 exact(subtree _ _ _ _ _ _ _ seen asked prev).
Qed.
Print Assumptions subtree.
Print Assumptions at_port.
Print Assumptions run.
