(** Lookup publication under a product, lambda or context-extension binder. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticBinaryConstructors.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptFaithfulExtension Require Site.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFaithfulWrites Require Write Payment Grades.
From ManuscriptFaithfulBinderWrites Require Trace.
From ManuscriptShiftChoice Require Grade.
From ManuscriptShiftOlder Require Evidence.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rn:=rename_term.

Record inputs G t tags q R W P V K d C T D E A g b : Type := Inputs {
 world:Agreement.trace G t tags;
 receiver:Site.receiver G t W P V K D E A g b;
 prefix:derives G(Contract.context t tags q R W P V K d C D E);
 entering:FormationChoice.selected G t tags d C T A g
}.
Arguments world {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments receiver {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments prefix {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments entering {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
Theorem move G J f t tags q R W P V K d C T D E A g b
 (m:mv G J f)(s:inputs G t tags q R W P V K d C T D E A g b):
 inputs J(act f t)(rn f tags)(rn f q)(rn f R)(rn f W)(rn f P)(rn f V)(rn f K)
 (rn f d)(rn f C)(rn f T)(rn f D)(rn f E)(rn f A)(rn f g)(rn f b).
Proof.
 constructor;[exact(Grade.trace_move _ _ _ _ _ m(world s))|
 exact(Site.under_receiver _ _ _ _ _ _ _ _ _ _ _ _ _ m(receiver s))| |].
 - pose proof(m _ (prefix s))as row0;rewrite Contract.context_ren in row0;exact row0.
 - exact(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m(entering s)).
Qed.
Section Writes.
Context G t tags q R W P V K d C T D E A g b
 (s:inputs G t tags q R W P V K d C T D E A g b)
 (d' i Y y h:term)(offered:FormationChoice.selected G t tags d'(ext C T)Y y h).
Let dst:=receiver s.
Let formation:=FormationChoice.formed _ _ _ _ _ _ _ _ offered.
Local Definition full_size:le G y b:=transitive _ _ _ _
 (Workspace.field _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _(and_right _ _ _ formation))))(Site.tag_room dst).
Local Definition grade_size:le G h b:=transitive _ _ _ _
 (Workspace.field _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _ formation)))(Site.raw_room dst).
Local Definition shifted X (row0:derives G(row(t 0)(t 1)Shift[Zero;X;y])):derives G(row W P Shift[Zero;X;y]):=
 ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (Site.included dst)(Trace.raw _ _ _(world s))(Site.destination dst)row0.

Theorem zero (index:derives G(Eq i Zero))(agreement:derives G(Evidence.result(t 0)(t 1) A g y h)):
 derives G(Faithful.output W P V K(ext D A)(ext E g)i y h).
Proof.
 exact(ManuscriptFaithfulWrites.Write.newest _ _ _ _ _ _ _ _ _ _ _ _ _ (Site.destination dst)(Site.grades dst)
  (Site.payment dst)(Site.prefix_code dst)index(shifted _ (and_left _ _ _ agreement))(and_right _ _ _ agreement)full_size).
Qed.

Theorem successor k X x l (index:derives G(Eq i(Succ k)))(tail:derives G(row q R Lookup[C;k;X]))
 (before:FormationChoice.selected G t tags d C X x l)(agreement:derives G(Evidence.result(t 0)(t 1)x l y h)):
 derives G(Faithful.output W P V K(ext D A)(ext E g)i y h).
Proof.
 pose(prev:=Contract.read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (prefix s)tail before).
 pose(grade:=and_right _ _ _ prev).
 pose(limits:=Grades.from_row G V K P(Succ W) E k l(Site.grades dst)grade).
 pose(grade_ctx:=fst(Payment.grade_fields _ _ _ _ _ _ _ _(Site.payment dst))).
 pose(bound:=left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ index)
  (transitive _ _ _ _(and_left _ _ _ limits)grade_ctx)).
 exact(ManuscriptFaithfulWrites.Write.older _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Site.destination dst)(Site.grades dst)
  (Site.payment dst)(Site.domain dst)index(and_left _ _ _ prev)grade(shifted _ (and_left _ _ _ agreement))
  (and_right _ _ _ agreement)bound full_size grade_size).
Qed.
End Writes.
Print Assumptions move.
Print Assumptions zero.
Print Assumptions successor.
