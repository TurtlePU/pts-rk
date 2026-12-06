(** Keep one physical declaration throughout the extension. The two
    transformed contexts carry its chosen full annotation and decoded grade. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews.
From ManuscriptFaithfulExtension Require Site.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFaithfulWrites Require Write.
From ManuscriptFaithfulPrefix Require Funds.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptShiftOlder Require Evidence.
From ManuscriptShiftFunding Require Price.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Record data G (t:env) tags (a:env) c W P V K D E A g b:Type:=Data {
 original:Site.original G t tags a c; receiver:Site.receiver G t W P V K D E A g b;
 prefix:derives G(Contract.context t tags(t 20)(t 21)W P V K(a 0)(a 1)D E);
 entering:FormationChoice.selected G t tags(a 0)(a 1)(a 4) A g
}.
#[global] Arguments original {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
#[global] Arguments receiver {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
#[global] Arguments prefix {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
#[global] Arguments entering {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Lemma move G J f t tags a c W P V K D E A g b (m:mv G J f)(s:data G t tags a c W P V K D E A g b):
 data J(act f t)(rn f tags)(act f a)(rn f c)(rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)(rn f A)(rn f g)(rn f b).
Proof.
 constructor;[exact(Site.under_source _ _ _ _ _ _ _ m(original s))|exact(Site.under_receiver _ _ _ _ _ _ _ _ _ _ _ _ _ m(receiver s))| |].
 - pose proof(m _ (prefix s))as pr;rewrite Contract.context_ren in pr;exact pr.
 - exact(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m(entering s)).
Qed.
Definition offered G t tags a Y y h:=
 FormationChoice.selected G t tags(a 3)(ext(a 1)(a 4))Y y h.
Lemma next G J f t tags a Y y h (m:mv G J f)(s:offered G t tags a Y y h):
 offered J(act f t)(rn f tags)(act f a)(rn f Y)(rn f y)(rn f h).
Proof. pose proof(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m s)as r;rewrite ArithmeticBinaryConstructors.binary_rename in r;exact r. Qed.
Definition result W P V K D E A g i y h:=Faithful.output W P V K(ext D A)(ext E g)i y h.
Lemma result_ren W P V K D E A g i y h f:rename_formula f(result W P V K D E A g i y h)=
 result(rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)(rn f A)(rn f g)(rn f i)(rn f y)(rn f h).
Proof. unfold result,Faithful.output,ManuscriptArithmeticTyping.HeadFacts.lookup;cbn [rename_formula];rewrite !fact_rename;cbn [map];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Section Writes.
Context G t tags a c W P V K D E A g b (s:data G t tags a c W P V K D E A g b)
 (i Y y h:term) (chosen:offered G t tags a Y y h).
Let dst:=receiver s.
Let form:=FormationChoice.formed _ _ _ _ _ _ _ _ chosen.
Local Lemma fits:le G y b.
Proof. exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _(and_right _ _ _ form))))(Site.tag_room dst)). Qed.
Local Lemma grade_fits:le G h b.
Proof. exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ form)))(Site.raw_room dst)). Qed.
Local Lemma copy X (edge:derives G(row(t 0)(t 1)Shift[Zero;X;y])):derives G(row W P Shift[Zero;X;y]).
Proof. exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (Site.included dst)(Site.trace_raw _ _ _ _ _ (original s))(Site.destination dst)edge). Qed.
Theorem zero (ix:derives G(Eq i Zero))(agreement:derives G(Evidence.result(t 0)(t 1)A g y h)):
 derives G(result W P V K D E A g i y h).
Proof. exact(Write.newest _ _ _ _ _ _ _ _ _ _ _ _ _ (Site.destination dst)(Site.grades dst)(Site.payment dst)(Site.prefix_code dst)
 ix(copy _ (and_left _ _ _ agreement))(and_right _ _ _ agreement)fits). Qed.
Theorem successor k X x l (ix:derives G(Eq i(Succ k)))
 (hit:derives G(row(t 20)(t 21)Lookup[ext(a 1)(a 4);i;Y]))(tail:derives G(row(t 20)(t 21)Lookup[a 1;k;X]))
 (before:FormationChoice.selected G t tags(a 0)(a 1)X x l)(agreement:derives G(Evidence.result(t 0)(t 1)x l y h)):
 derives G(result W P V K D E A g i y h).
Proof.
 pose(prev:=Contract.read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (prefix s)tail before).
 pose(old:=original s).
 pose(fee:=Funds.root _ _ _ _ (Site.entry _ _ _ _ _ old)(Site.parent old)(Site.occurrence old)).
 pose(grow:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing Price.levels G(t 20))fee).
 exact(Write.older _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Site.destination dst)(Site.grades dst)(Site.payment dst)(Site.domain dst)
 ix(and_left _ _ _ prev)(and_right _ _ _ prev)(copy _ (and_left _ _ _ agreement))(and_right _ _ _ agreement)
 (transitive _ _ _ _(Payment.within _ _ _ _ _ 1 hit)(transitive _ _ _ _ grow(Site.raw_room dst)))fits grade_fits).
Qed.
End Writes.
Print Assumptions zero.
Print Assumptions successor.
