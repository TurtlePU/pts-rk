(** Sort and variable outputs follow their actual original Shift shapes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOperationLeaves ArithmeticShiftVariableShape
 ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardConstructors ArithmeticStandardBounds
 ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax ArithmeticStandardShiftCarrier.
Module ArithmeticStandardShiftLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticStandardShiftSetup.ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax.ArithmeticStandardShiftSyntax
 ArithmeticStandardShiftCarrier.ArithmeticStandardShiftCarrier.
Definition value G (variable:bool) P n a j b c (HM:derives G (conditions P))
 (HP:derives G (ArithmeticHeadPathProgram.fact (new_path_bound P) (new_path_table P) (Succ n) a j b))
 (HE:derives G (Eq b (unary (if variable then TVar else TSort) c)))
 (HB:derives G (Le (ArithmeticStandardProgram.query (Succ n) a j b) (new_standard_bound P))) : derives G (output P n a j b).
Proof.
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;exact HE|].
 destruct variable.
 - eapply ArithmeticStandardConstructors.variable;[exact (target_standard G P HM)| |].
   + eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact HE|exact HP].
   + eapply left_equality;[apply ArithmeticFactTransport.call_equal|exact HB].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]]].
 - eapply ArithmeticStandardConstructors.sort;[exact (target_standard G P HM)| |].
   + eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact HE|exact HP].
   + eapply left_equality;[apply ArithmeticFactTransport.call_equal|exact HB].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]]].
Defined.
Definition leaf G (variable:bool) P n k t j idx a b (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) n t j (unary (if variable then TVar else TSort) idx)))
 (HI:derives G (shifted P k t a)) (HO:derives G (shifted P k (unary (if variable then TVar else TSort) idx) b))
 (HB:derives G (Le (ArithmeticStandardProgram.query (Succ n) a j b) (new_standard_bound P))) : derives G (output P n a j b).
Proof.
 pose proof (head_transport G P n k t j _ a b HM HK HP HI HO) as H.
 destruct variable.
 - pose proof (ArithmeticShiftVariableShape.variable_view G (shift_bound P) (shift_table P) k idx b (shift_model G P HM) HO) as V.
   pose proof (push 1 (shift_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
   pose proof (push 1 (shift_bound P) G _ H) as PH;unfold raise in PH;rewrite ArithmeticHeadPathProgram.fact_rename in PH;cbn [rename_term] in PH.
   pose proof (push 1 (shift_bound P) G _ HB) as PB;unfold raise,ArithmeticStandardProgram.query in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map rename_term] in PB.
   unfold ArithmeticShiftVariableShape.result in V;eapply eliminate;[|exact V].
   unfold raise;rewrite output_rename.
   eapply (value _ true (up_parameters 1 P));[apply under;exact PM|apply under;exact PH|apply here|apply under;exact PB].
 - eapply (value _ false);[exact HM|exact H| |exact HB].
   exact (ArithmeticOperationLeaves.shift_sort_value G (shift_bound P) (shift_table P) (Succ (shift_bound P)) k idx b (shift_model G P HM) HO).
Defined.
End ArithmeticStandardShiftLeaves.
Print Assumptions ArithmeticStandardShiftLeaves.leaf.
