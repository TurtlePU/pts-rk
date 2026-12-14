(** Regular slots commute their two real shifts; the distinguished argument
    and its numerical variable advance together through a binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticShiftConstructors ArithmeticIndexBump
 ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax ArithmeticShiftFunctionality ArithmeticInterchangeCarrier
 ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentMapLift ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedIndexedNestedRelation ArithmeticFusedIndexedNestedSetup ArithmeticFusedIndexedNestedView.
Module ArithmeticFusedIndexedNestedLifts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module A:=ArithmeticFusedIndexedNestedSetup.ArithmeticFusedIndexedNestedSetup.
Module R:=ArithmeticFusedIndexedNestedRelation.ArithmeticFusedIndexedNestedRelation.
Module M:=ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Module V:=ArithmeticFusedIndexedNestedView.ArithmeticFusedIndexedNestedView.
Local Abbreviation rel:=A.related.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation var:=(unary TVar).
Local Abbreviation small P op xs:=(ArithmeticCheckerFacts.fact (M.syntax_table (A.core P)) (Succ (M.syntax_bound (A.core P))) op xs).
Local Abbreviation target P op xs:=(ArithmeticCheckerFacts.fact (M.completion_table (A.core P)) (Succ (M.completion_bound (A.core P))) op xs).
Definition small_field G P E x (fit:derives G (Le (ext E x) (A.width P))):derives G (Le x (A.width P)).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact fit]. Defined.
Definition regular G P k w a b E F x h (m:derives G (A.conditions P)) (cut:derives G (Le (Succ k) (A.width P)))
 (bw:derives G (Le w (A.box P))) (left:derives G (Le (ext E x) (A.width P))) (right:derives G (Le (ext F h) (A.width P)))
 (tail:derives G (rel P (Succ k) w E F)) (prior:derives G (M.shifted (A.core P) k a b))
 (sx:derives G (small P Shift [Zero;a;x])) (sh:derives G (small P Shift [Zero;b;h])):
 derives G (rel P (Succ k) w (ext E x) (ext F h)).
Proof.
 eapply R.regular;[eapply and_left;eapply and_right;exact m|exact tail| |eapply A.head_bound;eassumption].
 eapply (ArithmeticEnvironmentMapOperations.square G (A.core P) k a b x h);[eapply and_left;exact m|exact cut|
  exact (small_field G P E x left)|exact (small_field G P F h right)|exact prior|exact sx|exact sh].
Defined.
Definition selected G P k w w' a E F x h (m:derives G (A.conditions P)) (cut:derives G (Le (Succ k) (A.width P)))
 (bw:derives G (Le w' (A.box P))) (left:derives G (Le (ext E x) (A.width P))) (right:derives G (Le (ext F h) (A.width P)))
 (tail:derives G (rel P (Succ k) w' E F)) (prior:derives G (V.number P a k))
 (arg:derives G (M.shifted (A.core P) Zero w w')) (sx:derives G (small P Shift [Zero;w;x]))
 (sh:derives G (small P Shift [Zero;var a;h])):
 derives G (rel P (Succ k) w' (ext E x) (ext F h)).
Proof.
 pose (md:=and_left _ _ _ m). pose (c:=M.completion_bound (A.core P)).
 pose (mc:=M.completion_model G (A.core P) md).
 pose (xx:=ArithmeticShiftFunctionality.shift_unique G _ _ Zero w w' x mc arg (ArithmeticEnvironmentMapOperations.export G _ _ _ md sx)).
 pose (yy:=ArithmeticShiftIndexView.variable_view G _ _ Zero a k h mc prior (ArithmeticEnvironmentMapOperations.export G _ _ _ md sh)).
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 c G _ m) as mm;unfold raise in mm;rewrite A.cond_ren in mm.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 c G _ tail) as retained;unfold raise in retained;rewrite A.rel_ren in retained.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 c G _ cut) as jj.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 c G _ bw) as ww.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 c G _ xx) as eqx.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 c G _ left) as ll.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 c G _ right) as rr.
 unfold ArithmeticShiftIndexViewSyntax.result in yy;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact yy].
 unfold raise;rewrite A.rel_ren,!ArithmeticBinaryConstructors.binary_rename.
 match goal with |-derives (?B::?J) _=>pose (h0:=here J B) end.
 pose (eqh:=and_left _ _ _ h0).
 pose (eqj:=ArithmeticIndexBump.above_value _ Zero (up 2 k) (Var 0) (zero _ _) (and_right _ _ _ (and_right _ _ _ h0))).
 eapply ArithmeticFactTransport.transport;[|eapply R.selected;[apply under;eapply and_left;eapply and_right;exact mm|apply under;exact retained| |]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|apply under;exact eqx]|split;
     [apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|apply symmetry;exact eqh]|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ h0))].
   split;[apply eq_reflexivity|split;[exact eqj|exact tt]].
 - eapply (A.head_bound _ (A.up_parameters 2 P));[apply under;exact jj|apply under;exact ww| |].
   + eapply left_equality;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|apply symmetry,under;exact eqx]|].
     apply under;unfold raise in ll;cbn [rename_formula] in ll;rewrite ArithmeticBinaryConstructors.binary_rename in ll;exact ll.
   + eapply left_equality;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact eqh]|].
     apply under;unfold raise in rr;cbn [rename_formula] in rr;rewrite ArithmeticBinaryConstructors.binary_rename in rr;exact rr.
Defined.
Definition fresh G P k w E F (m:derives G (A.conditions P)) (cut:derives G (Le (Succ k) (A.width P)))
 (bw:derives G (Le w (A.box P))) (left:derives G (Le (ext E (var Zero)) (A.width P))) (right:derives G (Le (ext F (var Zero)) (A.width P)))
 (tail:derives G (rel P (Succ k) w E F)) (zero_row:derives G (V.number P Zero Zero)):
 derives G (rel P (Succ k) w (ext E (var Zero)) (ext F (var Zero))).
Proof.
 pose (md:=and_left _ _ _ m). eapply R.regular;[eapply and_left;eapply and_right;exact m|exact tail| |eapply A.head_bound;eassumption].
 eapply (ArithmeticShiftConstructors.copy _ true _ _ _ _ Zero);[exact (M.completion_model _ _ md)|exact zero_row|
 apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
 eapply ArithmeticInterchangeCarrier.head_bound;[exact (M.completion_capacity _ _ md)|exact cut|exact (small_field G P E _ left)|exact (small_field G P F _ right)].
Defined.
End ArithmeticFusedIndexedNestedLifts.
Print Assumptions ArithmeticFusedIndexedNestedLifts.regular.
Print Assumptions ArithmeticFusedIndexedNestedLifts.selected.
Print Assumptions ArithmeticFusedIndexedNestedLifts.fresh.
