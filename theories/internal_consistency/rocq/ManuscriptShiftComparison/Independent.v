(** The coherent pair can live in two private source checkers; comparison
    retargets the two ends of its physical offset to independent formations. *)
From Stdlib Require Import List.
From ManuscriptShiftComparison Require RankValue Offset.
From ManuscriptShiftChoice Require Grade.
From ManuscriptLookupFull Require Rows.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptArithmeticElaboration Require Classifier.
From ManuscriptArithmeticDecoration Require TagPackets TagInductionRules.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticModelCarrier
 ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticCallArguments ArithmeticNaturalFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation sort := (unary TSort).
Local Abbreviation graph X W R K := (ArithmeticOffsetShiftProgram.model X R(Succ W)K(Succ X)).
Local Abbreviation edge X K := (ArithmeticOffsetShiftProgram.fact K(Succ X)).
Record local G (e:env) W R V H cap := LocalBank {
 original:derives G(raw W R); measured:derives G(Depth.model V H);
 original_room:le G W(e 0); measured_room:le G V(e 18); height_room:le G cap(e 8)
}.
Arguments original {_ _ _ _ _ _ _} _.
Arguments measured {_ _ _ _ _ _ _} _.
Arguments original_room {_ _ _ _ _ _ _} _.
Arguments measured_room {_ _ _ _ _ _ _} _.
Arguments height_room {_ _ _ _ _ _ _} _.

Lemma identify G e tags W R V H d D s a cap p h K x l n y j
 (tr:Agreement.trace G e tags)(M:local G e W R V H cap)
 (recorded:derives G(Rows.rows W R V H(tj d D s(sort a))cap p h K x l))
 (num:derives G(row(e 0)(e 1)Natural[d;n]))
 (choice:FormationChoice.selected G e tags d D s y j):
 derives G(And(Eq x y)(row(e 0)(e 1)Natural[a;j])).
Proof.
 pose(root:=and_left _ _ _(and_left _ _ _ recorded)).
 pose(values:=RankValue.from_tree _ _ _ _ _ _ _ _ (original M)root).
 eapply(Classifier.with_value _ _ _ _ _ values);intros J f m g rank.
 pose proof(m _ (original M))as src;rewrite model_rename in src.
 pose proof(m _ (measured M))as dim;rewrite Depth.model_ren in dim.
 pose proof(m _ num)as dn;rewrite fact_rename in dn.
 pose proof(m _ recorded)as r;unfold Rows.rows,Rows.tags,MeasuredRow.body,Depth.tree in r;cbn [rename_formula]in r;
 rewrite fact_rename,DepthView.row_ren,TagInductionRules.model_ren,TagPackets.formula_ren in r;
 cbn [map]in r;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in r.
 pose(world:=Grade.trace_move _ _ _ _ _ m tr).
 pose(dst:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 pose(ng:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ (original_room M))src dst rank).
 pose(eq:=Grade.at_rows J (act f e)(rn f tags)(rn f W)(rn f R)(rn f V)(rn f H)
  (rn f d)(rn f D)(rn f s)(rn f a)g(rn f cap)(rn f p)(rn f h)(rn f K)(rn f x)(rn f l)(rn f y)(rn f j)(rn f n)
  world src dim(m _ (original_room M))(m _ (measured_room M))(m _ (height_room M))ng dn r
  (Grade.selection_move _ _ _ _ _ _ _ _ _ _ m choice)).
 cbn [rename_formula];rewrite fact_rename.
 exact(and_intro _ _ _ (and_left _ _ _ eq)
  (two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(and_right _ _ _ eq)ng)).
Qed.

Theorem from_rows G e tags
 W R V H d D s a cap p h K x l
 W' R' V' H' d' D' s' cap' p' h' K' y l'
 n m left g right j P O I L U S
 (tr:Agreement.trace G e tags)(old:local G e W R V H cap)(new:local G e W' R' V' H' cap')
 (before:derives G(Rows.rows W R V H(tj d D s(sort a))cap p h K x l))
 (after:derives G(Rows.rows W' R' V' H'(tj d' D' s'(sort a))cap' p' h' K' y l'))
 (depth:derives G(row W R Natural[d;n]))(extended:derives G(row W' R' Natural[d';m]))
 (old_choice:FormationChoice.selected G e tags d D s left g)
 (new_choice:FormationChoice.selected G e tags d' D' s' right j)
 (physical:derives G(raw P O))(offset:derives G(graph I P O L))
 (coherent:derives G(edge I L Zero(Succ Zero)x y))
 (dst:derives G(raw U S))(space:le G(Offset.bill W)U):
 derives G(And(row U S Shift[Zero;left;right])(Eq g j)).
Proof.
 pose(src:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ tr)))).
 pose(dn:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (original_room old)(original old)src depth).
 pose(dm:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (original_room new)(original new)src extended).
 pose(left_eq:=identify _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr old before dn old_choice).
 pose(right_eq:=identify _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr new after dm new_choice).
 pose(decoration:=and_right _ _ _ before).
 pose(shift:=Offset.write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (original old)(and_left _ _ _ decoration)
   physical offset dst space(and_left _ _ _(and_left _ _ _ before))depth(and_right _ _ _ decoration)coherent).
 exact(and_intro _ _ _
   (ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
      (and_left _ _ _ left_eq)(and_left _ _ _ right_eq)shift)
   (ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ src(and_right _ _ _ left_eq)(and_right _ _ _ right_eq))).
Qed.
Print Assumptions identify.
Print Assumptions from_rows.
