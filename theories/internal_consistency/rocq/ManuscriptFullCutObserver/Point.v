(** Decode one bounded observation query at the actual written head. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews
 ArithmeticFormulaActions ArithmeticOffsetShiftProgram ArithmeticCallArguments.
From ManuscriptFullCutWalk Require Site.
From ManuscriptShiftNodes Require Node.
From ManuscriptShiftInduction Require Emit.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutClause.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFullCutObserver Require Schema Children.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation op_of:=TaggedReplay.instruction.
Definition query e op a b ps qs w:=ManuscriptFullCutObserver.Schema.inputs e(Node.key op a ps)(RuleGraph.label(op_of op)a)
 (Node.key op b qs)(RuleGraph.label(op_of op)b)w.
Lemma decode G e op a b ps qs w (fit:ManuscriptFullCutObserver.Schema.fits G e w)(ask:derives G(query e op a b ps qs w)):
 Children.input G e a(w 8)(w 9)(w 14)(w 15)(w 16).
Proof.
 pose(q:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ask)))).
 pose(r:=and_right _ _ _(and_right _ _ _ q)).
 assert(depth:derives G(Eq(a 0)(w 0))).
 { destruct op;exact(fst(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ (and_left _ _ _ ask))). }
 constructor.
 - exact(and_left _ _ _(and_right _ _ _ q)).
 - exact(two_equal _ _ _ _ _ _ _ _ (ArithmeticEquality.symmetry _ _ _ depth)(eq_reflexivity _ _)(and_left _ _ _ r)).
 - exact(and_left _ _ _ q).
 - exact(and_right _ _ _ r).
 - apply fit;lia.
Qed.
Definition old_tag G e op a b ps qs w (ask:derives G(query e op a b ps qs w)):=
 and_left _ _ _(and_right _ _ _(and_right _ _ _ ask)).
Definition new_tag G e op a b ps qs w (ask:derives G(query e op a b ps qs w)):=
 and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ask))).
Print Assumptions decode.
