(** Open both paid recursive calls at the physical rule-6 child slots.
    The two chosen classifier formations are retained for the final alignment. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalApplication Require AtSite.
From ManuscriptFinalBinder Require Write.
From ManuscriptFinalChildStrong Require Run Read Carry.
From ManuscriptFinalWalk Require Main.
From ManuscriptWholePair Require Walk Schema Children Request.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptSourceWrites Require FormationWrite ApplicationWrite.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptTaggedProduct Require Rule6.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds
 ArithmeticBinaryConstructors ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Schema.trace.
Local Abbreviation app:=SubjectTags.application_case.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Definition ty(fn:bool)(a:env):=if fn then pi(a 4)(a 5) else a 4.
Definition subject(fn:bool)(a:env):=a(if fn then 6 else 7).
Definition child(fn:bool)(b:env):=b(if fn then 7 else 8).
Definition full(fn:bool)(b:env):=b(if fn then 9 else 11).
Definition marks(fn:bool)(b:env):=b(if fn then 10 else 12).
Record port G e v a b fn key T g:Type:=Port {
 selection:FormationChoice.selected G(t e)(e 1)(a 0)(a 1)(ty fn a)T g;
 key_price:le G(it 256 key)(v 22);
 writing:derives G(CertificateLabels.paired(v 19)(v 20)(v 17)(v 18)(a 2)(v 7)(v 8)key(full fn b)(marks fn b)T g)
}.
Lemma ty_ren fn a f:rn f(ty fn a)=ty fn(act f a).
Proof. destruct fn;[apply ArithmeticBinaryConstructors.binary_rename|reflexivity]. Qed.
Lemma move G J f e v a b fn key T g (m:mv G J f)(p:port G e v a b fn key T g):
 port J(act f e)(act f v)(act f a)(act f b)fn(rn f key)(rn f T)(rn f g).
Proof.
 destruct p as [sel price pair].
 constructor.
 - pose(h:=Grade.selection_move _ _ _ _ _ _ _ _ _ _ m sel);rewrite ty_ren in h;exact h.
 - pose proof(m _ price)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(m _ pair)as h;rewrite ApplicationWrite.paired_ren in h;exact h.
Qed.
Section App.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v app a b)(guard:Main.guard G e v)(calls:Main.children G e app a b).
Let rawsite:=AtSite.large world site.
Let source:=and_left _ _ _ asked.
Local Lemma inside(fn:bool):le G(child fn b)(t e 8).
Proof.
 pose(root:=and_left _ _ _(and_right _ _ _(and_left _ _ _(Agreement.entry _ _ _ world)))).
 pose(top:=PhysicalOccurrence.below_root _ _ _ _(Payment.within _ _ _ _ _ 0(and_right _ _ _ root))
  (Payment.within _ _ _ _ _ 0(and_left _ _ _ source))(and_left _ _ _(and_right _ _ _ source))).
 destruct fn.
 all:eapply transitive;[apply ArithmeticCallBounds.forget_successor|exact top].
 all:eapply and_right;eapply(Children.at_slot G(t e 20)(t e 8)c app b);[cbn;lia|
  exact(SelectedNode.root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)|
  exact(and_left _ _ _(and_right _ _ _ source),Payment.within _ _ _ _ _ 0(and_left _ _ _ source))].
Qed.
Definition use fn Z:=forall J f,mv G J f->forall key T g,
 port J(act f e)(act f v)(act f a)(act f b)fn key T g->derives J(rename_formula f Z).
Theorem one(fn:bool) Z (go:use fn Z):derives G Z.
Proof.
 pose(fields:=CaseContext.fields rawsite).
 pose(type_label:=fun s T=>ArithmeticTypedSourceApplicationRules.tj_equal G _ _ _ _ _ _ _ _
   (fst fields)(fst(snd fields))(eq_reflexivity _ s)(eq_reflexivity _ T)).
 pose(op:=if fn as k return Children.port app (if k then 0 else 1)(if k then 0 else 1)
   (if k then 9 else 11)(if k then 10 else 12) then Children.application_function else Children.application_operand).
 eapply(Run.same_depth G e c v app a b _ _ _ _ (subject fn a)(ty fn a)Z op world asked site guard calls).
 { destruct fn;apply type_label. }
 intros J f m z u q stage high measured paid pair.
 pose(ch:=and_left _ _ _ measured). pose(rest:=and_right _ _ _ measured).
 assert(cap:le J(u 5)(rn f(t e 8))).
 { eapply transitive;[exact(and_right _ _ _ rest)|]. destruct fn;[exact(m _ (inside true))|exact(m _ (inside false))]. }
 pose(selected:=FormationChoice.Select J(t(act f e))(rn f(e 1))(rn f(v 0))(rn f(v 1))(rn f(ty fn a))
  (u 2)(u 4)(u 1)(u 0)(u 3)(u 5)ch(and_left _ _ _ rest)cap).
 apply(go J f m q(u 2)(u 4));constructor.
 - rewrite <-ty_ren;apply(Rule6.select_at _ _ _ _ _ _ _ _ _ _ _ _ selected).
   + exact(ArithmeticEquality.symmetry _ _ _ (m _ (fst fields))).
   + exact(ArithmeticEquality.symmetry _ _ _ (m _ (fst(snd fields)))).
   + apply eq_reflexivity.
   + apply eq_reflexivity.
 - eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact paid|].
   eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone with(j:=512);lia|exact high].
 - pose(depth:=ArithmeticEquality.symmetry _ _ _ (m _ (Write.decoded world asked site))).
   apply and_intro;[|exact(and_right _ _ _ pair)].
   eapply(ArithmeticFactTransport.transport _ _ _ Rule [rn f(v 6);rn f(v 7);rn f(v 8);q;rn f(full fn b);u 2;u 4] _).
   + repeat split;first[exact depth|apply eq_reflexivity|exact tt].
   + exact(and_left _ _ _ pair).
Qed.
End App.
Print Assumptions one.
