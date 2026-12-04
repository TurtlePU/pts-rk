From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticNaturalFunctionality
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticOperationLeaves ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceOperations.
From ManuscriptFundedStructural Require Envelope.
From ManuscriptFundedApplication Require Payment Site.
From ManuscriptFundedSource Require Fees Bill.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFormationGraph Require CutFrames CutSpine CutPlan CutBranches CutClause CutAppTips CutAppBase RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Record data G k mode (e v:env)s(a:env) ps n g tape(w:env)m:Type:=Data{
 setup:derives G(CutBranches.setup e);geometry:derives G(CutFrames.geometry e); ready:derives G(CutState.ready Frame.rel mode e v s);
 roots:derives G(Original.data e n g); fees:derives G(Fees.conditions e);
 fields:forall i,i<19->derives G(Le(w i)(e 0));
 history:derives G(CutFrames.traces mode e w tape(v 6));syntax:derives G(CutFrames.syntax mode e w(RuleGraph.label k a)(v 3));
 num:derives G(fact(e 6)(Succ(e 5))Natural[w 2;m]);context_row:derives G(fact(e 6)(Succ(e 5))Context[m;w 3]);
 guard:derives G(RuleGraph.guard(e 1)(e 2)k a);children:CutPlan.source_children G e v ps(RuleGraph.kids k a)
}.
Local Set Implicit Arguments.
Arguments setup {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments geometry {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments ready {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments roots {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments fees {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments fields {_ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _.
Arguments history {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments syntax {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments num {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments context_row {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments guard {_ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments children {_ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _.
Unset Implicit Arguments.
Lemma move G J f k mode e v s a ps n g tape w m (mv0:mv G J f)(D:data G k mode e v s a ps n g tape w m):
 data J k mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)(rn f n)(rn f g)(rn f tape)(act f w)(rn f m).
Proof.
 pose(valid:=Frame.validate G e(w 2)(w 3)m(num D)(context_row D)).
 pose(layout:=and_intro _ _ _ (and_intro _ _ _ (history D)(syntax D))valid).
 clearbody layout;change(derives G(Frame.layout mode e w tape(RuleGraph.label k a)(v 3)(v 6)))in layout.
 pose proof(mv0 _ layout)as l;rewrite Site.layout_ren,CutClause.label_ren in l.
 constructor.
 - rewrite <-CutBranches.setup_ren;exact(mv0 _ (setup D)).
 - rewrite <-ManuscriptFundedReplay.Inputs.geom_ren;exact(mv0 _ (geometry D)).
 - exact(CutBranches.moved _ _ _ _ _ _ _ _ mv0(ready D)).
 - rewrite <-ManuscriptFundedSource.Site.original_ren;exact(mv0 _ (roots D)).
 - rewrite <-Fees.moved;exact(mv0 _ (fees D)).
 - intros i hi;exact(mv0 _ (fields D i hi)).
 - exact(and_left _ _ _(and_left _ _ _ l)).
 - exact(and_right _ _ _(and_left _ _ _ l)).
 - pose proof(mv0 _ (num D))as h;rewrite fact_rename in h;exact h.
 - pose proof(mv0 _ (context_row D))as h;rewrite fact_rename in h;exact h.
 - pose proof(mv0 _ (guard D))as h;rewrite Envelope.guard_ren in h;exact h.
 - rewrite <-CutClause.kids_ren;exact(CutPlan.children_move _ _ _ _ _ _ _ mv0(children D)).
Qed.
Definition local k:=forall G mode e v s a ps n g tape w m Z h,data G k mode e v s a ps n g tape w m->
 derives G(Eq(Succ h)s)->Envelope.consume G k mode e v s a ps Z->derives G Z.
Theorem positive k (nonempty:forall a,0<length(RuleGraph.kids k a))(site:local k):Envelope.layout k.
Proof.
 intros G mode e v s a ps n g tape w m Z setup0 geo req root fees0 fit tr syn number ctx gd tests kids use.
 pose(D:=Data _ _ _ _ _ _ _ _ _ _ _ _ _ setup0 geo req root fees0 fit tr syn number ctx gd kids).
 eapply(Payment.open_clock G s Z(Payment.clock _ _ _ _ _ _ _ req(snd(kids 0(nonempty a))))).
 intros J f h m0 pred;exact(site _ _ _ _ _ _ _ _ _ _ _ _ _ h(move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m0 D)pred(Envelope.next _ _ _ _ _ _ _ _ _ _ _ m0 use)).
Qed.
Lemma sort_value G mode e k z c x (raw:derives G(model(e 5)(e 6)(Succ(e 5))))
 (offset:derives G(ArithmeticOffsetShiftProgram.model(e 19)(e 6)(Succ(e 5))(e 20)(Succ(e 19))))
 (im:derives G(CutSpine.act_term mode e k z(unary TSort c)x)):derives G(Eq x(unary TSort c)).
Proof. destruct mode;[eapply ArithmeticOperationLeaves.substitution_sort_value|eapply ArithmeticOffsetShiftCoherenceOperations.sort_value];eassumption. Qed.
Section Live.
Context {G k mode e v s a ps n g tape w m}(D:data G k mode e v s a ps n g tape w m).
Definition old:=and_left _ _ _(and_right _ _ _(setup D)).
Definition dest:=and_left _ _ _(and_left _ _ _(setup D)).
Definition wb:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(geometry D))))).
Definition same:=ArithmeticEquality.symmetry _ _ _ (and_left _ _ _(and_right _ _ _(geometry D))).
Definition price:=right_equality _ _ _ _ same(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _(setup D))))).
Definition less:=transitive _ _ _ _ wb(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7))price).
Definition wq:=right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ same)less.
Definition copy op xs(F:derives G(fact(e 2)(Succ(e 1))op xs)):=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wq old dest F.
Definition tip:=CutAppTips.certified _ _ _ _ _ _ (geometry D)(setup D)(history D).
Definition tip_bound i (hi:i<5):=CutAppBase.field _ _ _ i hi tip.
Definition decoded old_n (number:derives G(fact(e 2)(Succ(e 1))Natural[w 0;old_n])):=
 Depth.from_frame G mode e w tape(v 6)n old_n(setup D)(geometry D)(history D)(and_left _ _ _(roots D))
 (and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(roots D)))))number.
Definition tape_paid old_n(number:derives G(fact(e 2)(Succ(e 1))Natural[w 0;old_n])):=
 Payment.tape _ _ _ _ _ _ (history D)(Depth.crossings(decoded _ number))wb(and_left _ _ _(Bill.paid _ _ (geometry D)(fees D))).
Lemma fixed_sort c x(im:derives G(CutSpine.act_term mode e(w 5)(w 4)(unary TSort c)x)):
 derives G(Eq x(unary TSort c)).
Proof. exact(sort_value G mode e _ _ _ _ dest (and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(geometry D))))))im). Qed.
End Live.
Print Assumptions positive.
