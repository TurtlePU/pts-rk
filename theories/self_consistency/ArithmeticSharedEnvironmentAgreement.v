(** One bounded source-code induction proves both directions of environment agreement. Every accepted lookup or shift is preserved between the literal raw and hereditary models on a common carrier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticSharedEnvironmentModels ArithmeticSharedEnvironmentSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticSharedEnvironmentAgreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram ArithmeticSharedEnvironmentModels.ArithmeticSharedEnvironmentModels ArithmeticSharedEnvironmentSyntax.ArithmeticSharedEnvironmentSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition get_zero_case G dst W R d T U E i v
 (HM:derives G (model dst W R d U))
 (HP:derives G (before (property W T U) E))
 (HW:derives G (Le (query Get [E;i;v]) W)) :
 branch ArithmeticRawReplacementProgram.get_zero G W R d T (Succ W) (query Get [E;i;v]) (fact U (Succ W) Get [E;i;v]).
Proof.
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 W G _ HW) as PW;unfold raise in PW;cbn [rename_formula] in PW;rewrite query_rename in PW;cbn [map] in PW.
 unfold branch,raise;rewrite fact_rename;cbn [map].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticRawReplacementProgram.get_zero R d T (Succ W) (slot Get) [binary GExtend (Var 0) (Var 1);Zero;Var 1] [E;i;v] 0 eq_refl (here _ _)) as HE0;
 pose proof (argument C ArithmeticRawReplacementProgram.get_zero R d T (Succ W) (slot Get) [binary GExtend (Var 0) (Var 1);Zero;Var 1] [E;i;v] 1 eq_refl (here _ _)) as HE1;
 pose proof (argument C ArithmeticRawReplacementProgram.get_zero R d T (Succ W) (slot Get) [binary GExtend (Var 0) (Var 1);Zero;Var 1] [E;i;v] 2 eq_refl (here _ _)) as HE2;
 assert (HB:derives C (Le (query Get [binary GExtend (Var 0) (Var 1);Zero;Var 1]) (up 2 W)))
 end.
 { eapply left_equality;[apply symmetry;eapply and_left;apply here|apply under;exact PW]. }
 eapply (ArithmeticFactTransport.transport _ _ _ (slot Get) [binary GExtend (Var 0) (Var 1);Zero;Var 1] [up 2 E;up 2 i;up 2 v]);
 [split;[exact HE0|split;[exact HE1|split;[exact HE2|exact tt]]]|].
 eapply ArithmeticSharedEnvironmentModels.get_zero;[apply under;exact PM|exact HB].
Defined.
Definition get_successor_case G dst W R d T U E i v
 (HM:derives G (model dst W R d U))
 (HP:derives G (before (property W T U) E))
 (HW:derives G (Le (query Get [E;i;v]) W)) :
 branch ArithmeticRawReplacementProgram.get_successor G W R d T (Succ W) (query Get [E;i;v]) (fact U (Succ W) Get [E;i;v]).
Proof.
 pose proof (push 4 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 W G _ HW) as PW;unfold raise in PW;cbn [rename_formula] in PW;rewrite query_rename in PW;cbn [map] in PW.
 unfold branch,raise;rewrite fact_rename;cbn [map].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticRawReplacementProgram.get_successor R d T (Succ W) (slot Get) [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3] [E;i;v] 0 eq_refl (here _ _)) as HE0;
 pose proof (argument C ArithmeticRawReplacementProgram.get_successor R d T (Succ W) (slot Get) [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3] [E;i;v] 1 eq_refl (here _ _)) as HE1;
 pose proof (argument C ArithmeticRawReplacementProgram.get_successor R d T (Succ W) (slot Get) [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3] [E;i;v] 2 eq_refl (here _ _)) as HE2;
 pose proof (recursive_premise C ArithmeticRawReplacementProgram.get_successor R d T (Succ W) (query Get [E;i;v]) 0 (slot Get) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
 assert (HB:derives C (Le (query Get [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3]) (up 4 W)))
 end.
 { eapply left_equality;[apply symmetry;eapply and_left;apply here|apply under;exact PW]. }
 eapply (ArithmeticFactTransport.transport _ _ _ (slot Get) [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3] [up 4 E;up 4 i;up 4 v]);
 [split;[exact HE0|split;[exact HE1|split;[exact HE2|exact tt]]]|].
 eapply ArithmeticSharedEnvironmentModels.get_successor;[apply under;exact PM| | exact HB].
 eapply use_get;[|exact HC].
 eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE0|apply first_bound]].
Defined.
Definition shift_empty_case G dst W R d T U E F
 (HM:derives G (model dst W R d U))
 (HP:derives G (before (property W T U) E))
 (HW:derives G (Le (query Map [E;F]) W)) :
 branch ArithmeticRawReplacementProgram.shift_empty G W R d T (Succ W) (query Map [E;F]) (fact U (Succ W) Map [E;F]).
Proof.
 pose proof (push 0 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 0 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 0 W G _ HW) as PW;unfold raise in PW;cbn [rename_formula] in PW;rewrite query_rename in PW;cbn [map] in PW.
 unfold branch,raise;rewrite fact_rename;cbn [map].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticRawReplacementProgram.shift_empty R d T (Succ W) (slot Map) [atom GEmpty;atom GEmpty] [E;F] 0 eq_refl (here _ _)) as HE0;
 pose proof (argument C ArithmeticRawReplacementProgram.shift_empty R d T (Succ W) (slot Map) [atom GEmpty;atom GEmpty] [E;F] 1 eq_refl (here _ _)) as HE1;
 assert (HB:derives C (Le (query Map [atom GEmpty;atom GEmpty]) (up 0 W)))
 end.
 { eapply left_equality;[apply symmetry;eapply and_left;apply here|apply under;exact PW]. }
 eapply (ArithmeticFactTransport.transport _ _ _ (slot Map) [atom GEmpty;atom GEmpty] [up 0 E;up 0 F]);
 [split;[exact HE0|split;[exact HE1|exact tt]]|].
 eapply ArithmeticSharedEnvironmentModels.shift_empty;[apply under;exact PM|exact HB].
Defined.
Definition shift_extension_case G dst W R d T U E F
 (HM:derives G (model dst W R d U))
 (HP:derives G (before (property W T U) E))
 (HW:derives G (Le (query Map [E;F]) W)) :
 branch ArithmeticRawReplacementProgram.shift_extension G W R d T (Succ W) (query Map [E;F]) (fact U (Succ W) Map [E;F]).
Proof.
 pose proof (push 4 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 W G _ HW) as PW;unfold raise in PW;cbn [rename_formula] in PW;rewrite query_rename in PW;cbn [map] in PW.
 unfold branch,raise;rewrite fact_rename;cbn [map].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticRawReplacementProgram.shift_extension R d T (Succ W) (slot Map) [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 0 eq_refl (here _ _)) as HE0;
 pose proof (argument C ArithmeticRawReplacementProgram.shift_extension R d T (Succ W) (slot Map) [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 1 eq_refl (here _ _)) as HE1;
 pose proof (recursive_premise C ArithmeticRawReplacementProgram.shift_extension R d T (Succ W) (query Map [E;F]) 0 (slot Map) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
 pose proof (external_premise C ArithmeticRawReplacementProgram.shift_extension R d T (Succ W) (query Map [E;F]) 0 Shift [Zero;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
 assert (HB:derives C (Le (query Map [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)]) (up 4 W)))
 end.
 { eapply left_equality;[apply symmetry;eapply and_left;apply here|apply under;exact PW]. }
 eapply (ArithmeticFactTransport.transport _ _ _ (slot Map) [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [up 4 E;up 4 F]);
 [split;[exact HE0|split;[exact HE1|exact tt]]|].
 eapply ArithmeticSharedEnvironmentModels.shift_extension;[apply under;exact PM| | exact HX|exact HB].
 eapply use_map;[|exact HC].
 eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE0|apply first_bound]].
Defined.
Definition get_step G src dst W R d T U E i v
 (HS:derives G (model src W R d T)) (HT:derives G (model dst W R d U))
 (HP:derives G (before (property W T U) E))
 (HF:derives G (fact T (Succ W) Get [E;i;v])) : derives G (fact U (Succ W) Get [E;i;v]).
Proof.
 assert (HW:derives G (Le (query Get [E;i;v]) W)) by (apply reflects;eapply and_left;exact HF).
 eapply get_cases;[|exact HS|exact HF].
 split;[eapply get_zero_case;[exact HT|exact HP|exact HW]|].
 split;[eapply get_successor_case;[exact HT|exact HP|exact HW]|exact tt].
Defined.
Definition map_step G src dst W R d T U E F
 (HS:derives G (model src W R d T)) (HT:derives G (model dst W R d U))
 (HP:derives G (before (property W T U) E))
 (HF:derives G (fact T (Succ W) Map [E;F])) : derives G (fact U (Succ W) Map [E;F]).
Proof.
 assert (HW:derives G (Le (query Map [E;F]) W)) by (apply reflects;eapply and_left;exact HF).
 eapply map_cases;[|exact HS|exact HF].
 split;[eapply shift_empty_case;[exact HT|exact HP|exact HW]|].
 split;[eapply shift_extension_case;[exact HT|exact HP|exact HW]|exact tt].
Defined.
Definition at_step G src dst W R d T U E
 (HS:derives G (model src W R d T)) (HT:derives G (model dst W R d U))
 (HP:derives G (before (property W T U) E)) : derives G (at_code W T U E).
Proof.
 apply and_intro.
 - pose proof (push 2 W G _ HS) as PS;unfold raise in PS;rewrite model_rename in PS.
   pose proof (push 2 W G _ HT) as PT;unfold raise in PT;rewrite model_rename in PT.
   pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
   apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
   eapply get_step;[relax PS|relax PT|relax PP|apply here].
 - pose proof (push 1 W G _ HS) as PS;unfold raise in PS;rewrite model_rename in PS.
   pose proof (push 1 W G _ HT) as PT;unfold raise in PT;rewrite model_rename in PT.
   pose proof (push 1 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
   apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
   eapply map_step;[relax PS|relax PT|relax PP|apply here].
Defined.
Definition all_preserved G src dst W R d T U
 (HS:derives G (model src W R d T)) (HT:derives G (model dst W R d U)) :
 derives G (All (property W T U)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite model_rename in PS.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite model_rename in PT.
 apply all_intro,imp_intro;eapply at_step;[relax PS|relax PT|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T U)) end.
 apply here.
Defined.
Definition get_preserved G src dst W R d T U E i v
 (HS:derives G (model src W R d T)) (HT:derives G (model dst W R d U))
 (HF:derives G (fact T (Succ W) Get [E;i;v])) : derives G (fact U (Succ W) Get [E;i;v]).
Proof.
 pose proof (all_elim G _ E (all_preserved G src dst W R d T U HS HT)) as D;rewrite property_inst in D.
 exact (use_get G W T U E i v D HF).
Defined.
Definition map_preserved G src dst W R d T U E F
 (HS:derives G (model src W R d T)) (HT:derives G (model dst W R d U))
 (HF:derives G (fact T (Succ W) Map [E;F])) : derives G (fact U (Succ W) Map [E;F]).
Proof.
 pose proof (all_elim G _ E (all_preserved G src dst W R d T U HS HT)) as D;rewrite property_inst in D.
 exact (use_map G W T U E F D HF).
Defined.

End ArithmeticSharedEnvironmentAgreement.
