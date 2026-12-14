(** Literal identity and successor cases for exact counted-head prefix composition. The successor reuses the accepted one-weak-step Standard prepend theorem and the smaller head count in the same tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardHeadPrependSyntax ArithmeticStandardPrepend ArithmeticStandardBounds ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticStandardHeadPrependCore.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardHeadPrependSyntax.ArithmeticStandardHeadPrependSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.

Definition identity_branch G N T V H W S h n t z j u
 (HS:derives G (ArithmeticStandardProgram.fact W S n z j u)) :
 branch ArithmeticHeadPathProgram.identity_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t h z) (ArithmeticStandardProgram.fact W S n t (Add h j) u).
Proof.
 pose proof (push 2 V G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula] in PHS;rewrite ArithmeticStandardProgram.fact_rename in PHS;cbn [rename_term] in PHS.

 unfold branch,raise;rewrite ArithmeticStandardProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;h;z] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;h;z] 2 eq_refl (here _ _)) as EH;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;h;z] 3 eq_refl (here _ _)) as EZ
 end.

 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity| | |apply eq_reflexivity|apply under;exact PHS].
 - eapply transitivity;[apply symmetry;exact EZ|exact ET].
 - eapply transitivity;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply addition;[exact EH|apply eq_reflexivity]].
Defined.
Definition step_branch G N T V H W S h n t z j u
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (HP:derives G (before (property N V H W S) h))
 (BC:derives G (Le (Add h j) N)) (BU:derives G (Le u N))
 (HS:derives G (ArithmeticStandardProgram.fact W S n z j u)) :
 branch ArithmeticHeadPathProgram.step_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t h z) (ArithmeticStandardProgram.fact W S n t (Add h j) u).
Proof.
 pose proof (push 6 V G _ MH) as PMH;unfold raise in PMH;cbn [rename_formula] in PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH;cbn [rename_term] in PMH.
 pose proof (push 6 V G _ MS) as PMS;unfold raise in PMS;cbn [rename_formula] in PMS;rewrite ArithmeticStandardProgram.model_rename in PMS;cbn [rename_term] in PMS.
 pose proof (push 6 V G _ CV) as PCV;unfold raise in PCV;cbn [rename_formula] in PCV;rewrite ArithmeticStandardBounds.limit_rename in PCV;cbn [rename_term] in PCV.
 pose proof (push 6 V G _ CW) as PCW;unfold raise in PCW;cbn [rename_formula] in PCW;rewrite ArithmeticStandardBounds.limit_rename in PCW;cbn [rename_term] in PCW.
 pose proof (push 6 V G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite before_rename,property_rename in PHP;cbn [rename_term] in PHP.
 pose proof (push 6 V G _ BC) as PBC;unfold raise in PBC;cbn [rename_formula] in PBC;cbn [rename_term] in PBC.
 pose proof (push 6 V G _ BU) as PBU;unfold raise in PBU;cbn [rename_formula] in PBU;cbn [rename_term] in PBU.
 pose proof (push 6 V G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula] in PHS;rewrite ArithmeticStandardProgram.fact_rename in PHS;cbn [rename_term] in PHS.

 unfold branch,raise;rewrite ArithmeticStandardProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;h;z] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;h;z] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;h;z] 2 eq_refl (here _ _)) as EH;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;h;z] 3 eq_refl (here _ _)) as EZ
 end.

 match goal with |-derives ?C _=>
 pose proof (recursive_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t h z) 0 Context [Var 0;Var 5;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as PATH;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t h z) 0 Context [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK;
 assert (EC:derives C (Eq (Succ (Add (Var 2) (up 6 j))) (Add (up 6 h) (up 6 j))))
 end.
 { eapply transitivity;[apply symmetry,left_successor|apply addition;[exact EH|apply eq_reflexivity]]. }
 match goal with |-derives ?C _=>assert (BS:derives C (Le (Succ (Add (Var 2) (up 6 j))) (up 6 N))) end.
 { eapply left_equality;[apply symmetry;exact EC|apply under;exact PBC]. }
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|exact EC|apply eq_reflexivity|].
 eapply ArithmeticStandardPrepend.one_step;
 [apply under;exact PMH|apply under;exact PMS|apply under;exact PCV|apply under;exact PCW| |exact BS|apply under;exact PBU|].
 - eapply ArithmeticFactTransport.transport;[|exact WEAK];
   split;[exact EN|split;[exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply use_at;[eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact EH|apply reflexive]]|
   apply forget_successor;exact BS|apply under;exact PBU| |apply under;exact PHS].
   eapply ArithmeticFactTransport.transport;[|exact PATH];
   split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EZ|exact tt]]]].
Defined.

End ArithmeticStandardHeadPrependCore.
