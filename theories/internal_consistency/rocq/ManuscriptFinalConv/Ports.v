(** Align the literal children of rule seven with the caller's depth,
    context and chosen raw target. Both saved endpoint judgements keep the
    equality child's physical height allowance. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalConv Require Source.
From ManuscriptWholePair Require Walk Schema Request Children.
From ManuscriptComparisonNodes Require SelectedNode ClauseView.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Side.
From ManuscriptHeightEquality Require Formation Resources.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticModelCarrier ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules
 ArithmeticSourceJudgmentFields ArithmeticNaturalFunctionality ArithmeticArgumentPruning ArithmeticCallSyntax
 ArithmeticHornInstanceSyntax ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation k:=SubjectTags.conversion_case.
Local Abbreviation rr t op xs:=(fact(t 1)(Succ(t 0))op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation rn:=rename_term.
Local Arguments SelectedNode.original_judgment {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Definition carrier (b:env):=SelectedNode.subtree k b 0.
Record facts G (t v a b:env):Type:=Facts {
 tree:derives G(fact(t 21)(Succ(t 20))Tree[Source.key b;ej(v 0)(v 1)(a 5)(v 3)(U(a 7))]);
 number:derives G(rr t Natural[v 0;v 6]);
 grade:derives G(rr t Natural[a 7;a 8]);
 left_scope:derives G(rr t Scope[v 6;a 5]); right_scope:derives G(rr t Scope[v 6;v 3]);
 equality_cap:derives G(Le(Source.key b)(t 8));typing_cap:derives G(Le(carrier b)(t 8));
 left:derives G(Side.saved(t 0)(tj(v 0)(v 1)(a 5)(U(a 7)))(Source.key b));
 right:derives G(Side.saved(t 0)(tj(v 0)(v 1)(v 3)(U(a 7)))(Source.key b));
 full:derives G(Eq(b 9)(v 4)); marks:derives G(Eq(b 10)(v 5))
}.
Lemma move G J f t v a b (m:mv G J f)(data:facts G t v a b):facts J(act f t)(act f v)(act f a)(act f b).
Proof.
 destruct data as [tr dep gr sc0 sc1 cap0 cap1 L R F M];constructor;
 first[exact(m _ cap0)|exact(m _ cap1)|exact(m _ F)|exact(m _ M)|
  match goal with |-derives _ (Side.saved _ _ _) => first[
   pose proof(m _ L)as r;rewrite Side.moved,ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in r;exact r|
   pose proof(m _ R)as r;rewrite Side.moved,ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in r;exact r]end|
  match goal with h:derives _ (fact _ _ _ _) |- _ =>pose proof(m _ h)as r;rewrite fact_rename in r;
   cbn[map]in r;rewrite ?ArithmeticTypedSourceApplicationRules.ej_rename,?ArithmeticArgumentPruning.unary_rename in r;exact r end].
Qed.
Section Site.
Variables (G:list formula)(e:env)(c:term)(v a b:env).
Context(world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))(site:Walk.site G e c v k a b).
Let fields:=ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _
 (eq_rect _ (fun j=>derives G(Eq j(tj(v 0)(v 1)(v 2)(v 3))))(SelectedNode.original_judgment site)_
  (SelectedNode.judgment k a)).
Lemma judgment:derives G(Eq(nth 0(ClauseView.subjudgments k a)Zero)(tj(v 0)(v 1)(v 2)(a 5))).
Proof. destruct fields as [ed [ec [es et]]]. apply ArithmeticTypedSourceApplicationRules.tj_equal;try assumption;apply eq_reflexivity. Qed.
Theorem physical:facts G(t e)v a b.
Proof.
 destruct fields as [ed [ec [es et]]].
 pose(entry:=Agreement.entry _ _ _ world). pose(frame:=and_left _ _ _ entry).
 pose(width:=Formation.original_width _ _ _ frame(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G(t e 20)(t e 0)(t e 21)(t e 1)op xs width
  (and_left _ _ _ frame)(Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry)))).
 pose(prefix:=and_left _ _ _(and_right _ _ _(and_right _ _ _ asked))).
 pose(nd:=and_left _ _ _ prefix).
 pose proof(SelectedNode.premises site)as guard;unfold FormationSites.premises in guard.
 cbv beta iota zeta delta [ClauseView.clause ArithmeticCheckerRules.rule_conversion ArithmeticHornProofs.premises
  ArithmeticCheckerProgram.make ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map]in guard.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in guard.
 pose(same:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ (and_left _ _ _ frame)
  (two_equal _ _ _ _ _ _ _ _ ed(eq_reflexivity _ _)(and_left _ _ _ guard))nd).
 pose(guards:=and_right _ _ _(and_right _ _ _(and_right _ _ _ guard))).
 pose(sides:=Source.sides _ _ _ _ _ _ world asked site).
 pose(src:=and_left _ _ _ asked). pose(occ:=and_left _ _ _(and_right _ _ _ src)).
 pose(loc:=Children.at_slot G(t e 20)(t e 8)c k b 0 ltac:(cbn;lia)(SelectedNode.root site)
    (occ,Payment.within _ _ _ _ _ 0(and_left _ _ _ src))).
 pose(original:=Source.child G e c v a b site).
 constructor.
 - eapply two_equal;[apply eq_reflexivity| |exact original].
   apply ArithmeticTypedSourceApplicationRules.ej_equal;first[exact ed|exact ec|exact et|apply eq_reflexivity].
 - exact(copy _ _ nd).
 - exact(copy _ _ (and_left _ _ _(and_right _ _ _(and_right _ _ _ guards)))).
 - apply(copy _ _);exact(two_equal _ _ _ _ _ _ _ _ same(eq_reflexivity _ _)(and_left _ _ _ guards)).
 - apply(copy _ _);exact(two_equal _ _ _ _ _ _ _ _ same et(and_left _ _ _(and_right _ _ _ guards))).
 - exact(Source.cap _ _ _ _ _ _ world asked site).
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(and_right _ _ _ loc)|].
   exact(PhysicalOccurrence.below_root _ _ _ _ (Payment.within _ _ _ _ _ 0(and_left _ _ _(and_left _ _ _(and_right _ _ _ frame))))
       (Payment.within _ _ _ _ _ 0(and_left _ _ _ src))occ).
 - eapply Joint.wire;[|exact(and_left _ _ _ sides)].
   apply ArithmeticTypedSourceApplicationRules.tj_equal;first[exact ed|exact ec|apply eq_reflexivity].
 - eapply Joint.wire;[|exact(and_right _ _ _ sides)].
   apply ArithmeticTypedSourceApplicationRules.tj_equal;first[exact ed|exact ec|exact et|apply eq_reflexivity].
 - exact(SelectedNode.full site).
 - exact(SelectedNode.labels site).
Qed.
End Site.
Print Assumptions physical.
