(** Interface to the structural writer at arbitrary physical source/result
    keys. Each recursive call uses the full field of its actual premise. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticDomainSyntax ArithmeticIndexBump.
From ManuscriptFullCutSyntax Require Observed Nodes Bank Donor.
From ManuscriptShiftNodes Require Node Space.
From ManuscriptShiftSchema Require Models.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutClause.
From ManuscriptFundedStructural Require Envelope.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFullCutObserver Require Rows Children Tables Schema.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw e i j:=(ArithmeticCheckerFacts.model(e i)(e j)(Succ(e i))).
Local Abbreviation op_of:=TaggedReplay.instruction.
Definition root_tree (e:env):=fact(e 2)(Succ(e 1))Tree[e 9;tj(e 12)(e 13)(e 16)(e 14)].
Record facts G e op a b ps qs:Type:=Facts {
 tabs:derives G(Tables.bank e);src:derives G(raw e 1 2);dst:derives G(raw e 5 6);
 inc:derives G(Le(e 1)(e 5));tree:derives G(root_tree e);
 old_guard:derives G(RuleGraph.guard(e 1)(e 2)(op_of op)a);
 new_guard:derives G(RuleGraph.guard(e 5)(e 6)(op_of op)b);
 old_count:length ps=kids op;new_count:length qs=kids op;
 rows:Rows.all_rows G e op a b ps qs
}.
Arguments tabs {_ _ _ _ _ _ _} _.
Arguments src {_ _ _ _ _ _ _} _.
Arguments dst {_ _ _ _ _ _ _} _.
Arguments inc {_ _ _ _ _ _ _} _.
Arguments tree {_ _ _ _ _ _ _} _.
Arguments old_guard {_ _ _ _ _ _ _} _.
Arguments new_guard {_ _ _ _ _ _ _} _.
Arguments rows {_ _ _ _ _ _ _} _.
Arguments old_count {_ _ _ _ _ _ _} _.
Arguments new_count {_ _ _ _ _ _ _} _.
Lemma move G J f e op a b ps qs (m:mv G J f)(D:facts G e op a b ps qs):
 facts J(act f e)op(act f a)(act f b)(map(rn f)ps)(map(rn f)qs).
Proof.
 destruct D as [tab s t inc0 root old new pc qc rr];constructor.
 - rewrite <-Tables.moved;exact(m _ tab).
 - pose proof(m _ s)as h;rewrite model_rename in h;exact h.
 - pose proof(m _ t)as h;rewrite model_rename in h;exact h.
 - exact(m _ inc0).
 - pose proof(m _ root)as h;unfold root_tree in h;rewrite fact_rename in h;cbn [map]in h;
   rewrite ArithmeticTypedSourceTreeViews.tj_rename in h;exact h.
 - pose proof(m _ old)as h;rewrite Envelope.guard_ren in h;exact h.
 - pose proof(m _ new)as h;rewrite Envelope.guard_ren in h;exact h.
 - now rewrite length_map.
 - now rewrite length_map.
 - exact(Rows.move _ _ _ _ _ _ _ _ _ m rr).
Qed.
Lemma raised_move G J f e k full u v (m:mv G J f)(r:Children.raised G e k full u v):
 Children.raised J(act f e)(rn f k)(rn f full)(rn f u)(rn f v).
Proof.
 destruct r as [[sh re]fit];repeat split.
 - pose proof(m _ sh)as h;unfold Bank.lift in h;rewrite fact_rename in h;exact h.
 - pose proof(m _ re)as h;unfold Schema.raised,Schema.offset in h;cbn[rename_formula]in h;
   rewrite ArithmeticOffsetShiftProgram.fact_rename in h;exact h.
 - pose proof(m _ fit)as h;unfold Schema.bound,Space.fields in h;cbn[rename_formula rename_term]in h;
   rewrite !TagPackets.ceiling_ren in h;exact h.
Qed.
Lemma extra_move G J f e k full u v op a b (m:mv G J f)(r:Children.extra G e k full u v op a b):
 Children.extra J(act f e)(rn f k)(rn f full)(rn f u)(rn f v)op(act f a)(act f b).
Proof. destruct op;try exact tt;try exact(raised_move _ _ _ _ _ _ _ _ m r);exact(m _ r). Qed.
Theorem write G e op a b ps qs k full marks u v n x xm y ym
 (D:facts G e op a b ps qs)(p:Children.input G e a k full marks u n)
 (left:derives G(Schema.tag e true(Node.key op a ps)x xm))(right:derives G(Schema.tag e false(Node.key op b qs)y ym))
 (ranks:Nodes.ranks G op a b)(extra:Children.extra G e k full u v op a b):
 derives G(Schema.cut e k u x y).
Proof.
 pose(M:=Tables.weak _ _(tabs D)).
 pose(bank:=Donor.frame G(e 1)(e 2)(e 21)(e 5)(e 6)(e 23)(e 24)(e 25)(e 26)
 (e 9)(e 12)(e 13)(e 16)(e 14)n full marks(a 0) k u
 (src D)(Models.original _ _ M)(dst D)(Models.graph _ _ M)(Tables.raw _ _(tabs D))(inc D)
 (Tables.room _ _(tabs D))(tree D)(Children.base p)(Children.donor p)(Children.level p)(Children.lifted p)(Children.small p)).
 eapply(Observed.run _ _ _ _ _ _ _ _ _ _ _ v op a b ps qs _ _ _ _ bank(src D)(dst D)(inc D)
 (old_guard D)(new_guard D)(Models.original _ _ M)(Models.fresh _ _ M)left right(old_count D)(new_count D)ranks).
 intros J f m l r first second;rewrite !TagPackets.ceiling_ren in first,second.
 pose(dd:=move _ _ _ _ _ _ _ _ _ m D).
 exact(Children.run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inc dd)(src dd)(old_guard dd)
 (Children.input_move _ _ _ _ _ _ _ _ _ _ m p)
 (extra_move _ _ _ _ _ _ _ _ _ _ _ m extra)(rows dd)first second).
Qed.
Print Assumptions write.
