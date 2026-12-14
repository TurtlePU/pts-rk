(** Internal EA count-preserving original substitution through counted head paths. Every intermediate substitution is constructed inside the fixed models; no head-path totality or normalization premise is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadSubstitutionSetup ArithmeticHeadSubstitutionOperations ArithmeticHeadSubstitutionSyntax ArithmeticHeadSubstitutionBounds ArithmeticHeadSubstitutionCore ArithmeticHeadPathProgram ArithmeticStandardBounds ArithmeticSubstitutionFunctionality ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticHeadSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHeadSubstitutionSetup.ArithmeticHeadSubstitutionSetup ArithmeticHeadSubstitutionOperations.ArithmeticHeadSubstitutionOperations ArithmeticHeadSubstitutionSyntax.ArithmeticHeadSubstitutionSyntax ArithmeticHeadSubstitutionBounds.ArithmeticHeadSubstitutionBounds ArithmeticHeadSubstitutionCore.ArithmeticHeadSubstitutionCore ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition identity_branch G P V H W K n k v t j u a b
 (HM:derives G (conditions P))
 (MT:derives G (ArithmeticHeadPathProgram.model W (out_aux P) (Succ (out_aux_bound P)) K))
 (HI:derives G (fact (sub_table P) (Succ (sub_bound P)) Substitute [k;v;t;a]))
 (HO:derives G (fact (sub_table P) (Succ (sub_bound P)) Substitute [k;v;u;b]))
 (HB:derives G (Le (ArithmeticHeadPathProgram.query n a j b) W)) :
 branch ArithmeticHeadPathProgram.identity_rule G V (source_aux P) (Succ (source_bound P)) H (Succ V)
 (ArithmeticHeadPathProgram.query (Succ n) t j u) (ArithmeticHeadPathProgram.fact W K n a j b).
Proof.
 pose proof (push 2 V G _ HM) as PM;unfold raise in PM;cbn [rename_formula] in PM;rewrite conditions_rename in PM;cbn [map rename_term] in PM.
 pose proof (push 2 V G _ MT) as PT;unfold raise in PT;cbn [rename_formula] in PT;rewrite ArithmeticHeadPathProgram.model_rename in PT;cbn [map rename_term] in PT.
 pose proof (push 2 V G _ HI) as PI;unfold raise in PI;cbn [rename_formula] in PI;rewrite fact_rename in PI;cbn [map rename_term] in PI.
 pose proof (push 2 V G _ HO) as PO;unfold raise in PO;cbn [rename_formula] in PO;rewrite fact_rename in PO;cbn [map rename_term] in PO.
 pose proof (push 2 V G _ HB) as PB;unfold raise,ArithmeticHeadPathProgram.query in PB;cbn [rename_formula] in PB;
 rewrite invoke_rename in PB;cbn [map rename_term] in PB.
 unfold branch,raise;rewrite ArithmeticHeadPathProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (source_aux P) (Succ (source_bound P)) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [Succ n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (source_aux P) (Succ (source_bound P)) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [Succ n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (source_aux P) (Succ (source_bound P)) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [Succ n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (source_aux P) (Succ (source_bound P)) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [Succ n;t;j;u] 3 eq_refl (here _ _)) as EU
 end.
 match goal with |-derives ?C _=>assert (AB:derives C (Eq (up 2 a) (up 2 b))) end.
 { eapply ArithmeticSubstitutionFunctionality.substitution_unique;[apply substitution_model;apply under;exact PM| |apply under;exact PO].
   eapply ArithmeticFactTransport.transport;[|apply under;exact PI].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply transitivity;[apply symmetry;exact ET|exact EU]|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|exact EJ|exact AB|].
 eapply ArithmeticHeadPathProgram.identity;[apply under;exact PT|].
 eapply left_equality;[apply symmetry;apply ArithmeticFactTransport.call_equal|apply under;exact PB].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EJ|split;[exact AB|exact tt]]]].
Defined.
Definition step_branch G P V H W K n k v t j u a b
 (HM:derives G (conditions P))
 (MT:derives G (ArithmeticHeadPathProgram.model W (out_aux P) (Succ (out_aux_bound P)) K))
 (HC:derives G (Le (limit P V) W)) (HP:derives G (before (property P V H W K) j))
 (HK:derives G (Le k n)) (HV:derives G (scoped P n v))
 (HI:derives G (fact (sub_table P) (Succ (sub_bound P)) Substitute [k;v;t;a]))
 (HO:derives G (fact (sub_table P) (Succ (sub_bound P)) Substitute [k;v;u;b]))
 (HB:derives G (Le (ArithmeticHeadPathProgram.query n a j b) W)) :
 branch ArithmeticHeadPathProgram.step_rule G V (source_aux P) (Succ (source_bound P)) H (Succ V)
 (ArithmeticHeadPathProgram.query (Succ n) t j u) (ArithmeticHeadPathProgram.fact W K n a j b).
Proof.
 pose proof (push 6 V G _ HM) as PM;unfold raise in PM;cbn [rename_formula] in PM;rewrite conditions_rename in PM;cbn [map rename_term] in PM.
 pose proof (push 6 V G _ MT) as PT;unfold raise in PT;cbn [rename_formula] in PT;rewrite ArithmeticHeadPathProgram.model_rename in PT;cbn [map rename_term] in PT.
 pose proof (push 6 V G _ HI) as PI;unfold raise in PI;cbn [rename_formula] in PI;rewrite fact_rename in PI;cbn [map rename_term] in PI.
 pose proof (push 6 V G _ HO) as PO;unfold raise in PO;cbn [rename_formula] in PO;rewrite fact_rename in PO;cbn [map rename_term] in PO.
 pose proof (push 6 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC;cbn [map rename_term] in PC.
 pose proof (push 6 V G _ HP) as PP;unfold raise in PP;cbn [rename_formula] in PP;rewrite before_rename,property_rename in PP;cbn [map rename_term] in PP.
 pose proof (push 6 V G _ HK) as PK;unfold raise in PK;cbn [rename_formula] in PK;cbn [map rename_term] in PK.
 pose proof (push 6 V G _ HV) as PV;unfold raise in PV;rewrite scoped_rename in PV.
 pose proof (push 6 V G _ HB) as PB;unfold raise,ArithmeticHeadPathProgram.query in PB;cbn [rename_formula] in PB;
 rewrite invoke_rename in PB;cbn [map rename_term] in PB.
 unfold branch,raise;rewrite ArithmeticHeadPathProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (source_aux P) (Succ (source_bound P)) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [Succ n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (source_aux P) (Succ (source_bound P)) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [Succ n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (source_aux P) (Succ (source_bound P)) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [Succ n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (source_aux P) (Succ (source_bound P)) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [Succ n;t;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C ArithmeticHeadPathProgram.step_rule (source_aux P) (Succ (source_bound P)) H (Succ V)
 (ArithmeticHeadPathProgram.query (Succ n) t j u) 0 Context [Var 0;Var 5;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as PATH;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule (source_aux P) (Succ (source_bound P)) H (Succ V)
 (ArithmeticHeadPathProgram.query (Succ n) t j u) 0 Context [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK
 end.
 match goal with |-derives ?C _=>assert (WK:derives C (weak_source (up_parameters 6 P) (up 6 n) (up 6 t) (Var 4) (Var 5))) end.
 { eapply ArithmeticFactTransport.transport;[|exact WEAK].
   split;[exact EN|split;[exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|exact EJ|apply eq_reflexivity|].
 eapply (advance _ (up_parameters 6 P));[apply under;exact PM|apply under;exact PT|apply under;exact PC| |exact WK| |apply under;exact PK|apply under;exact PV|apply under;exact PI|apply under;exact PO|].
 - eapply prior_value;[apply under;exact PP|eapply right_equality;[exact EJ|apply reflexive]].
 - eapply ArithmeticFactTransport.transport;[|exact PATH].
   split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]].
 - eapply left_equality;[apply symmetry;apply ArithmeticFactTransport.call_equal|apply under;exact PB].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EJ|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition point_step G P V H W K j n k v t u a b
 (HM:derives G (conditions P))
 (MH:derives G (ArithmeticHeadPathProgram.model V (source_aux P) (Succ (source_bound P)) H))
 (MT:derives G (ArithmeticHeadPathProgram.model W (out_aux P) (Succ (out_aux_bound P)) K))
 (HC:derives G (Le (limit P V) W))
 (HP:derives G (before (property P V H W K) j)) (HK:derives G (Le k n)) (HV:derives G (scoped P n v))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H (Succ n) t j u))
 (HI:derives G (fact (sub_table P) (Succ (sub_bound P)) Substitute [k;v;t;a]))
 (HO:derives G (fact (sub_table P) (Succ (sub_bound P)) Substitute [k;v;u;b])) : derives G (ArithmeticHeadPathProgram.fact W K n a j b).
Proof.
 pose proof (root_bound G P V H W n k v t j u a b HC HF HI HO) as HB.
 eapply ArithmeticHeadPathProgram.cases;[|exact MH|exact HF].
 split;[exact (identity_branch G P V H W K n k v t j u a b HM MT HI HO HB)|].
 split;[exact (step_branch G P V H W K n k v t j u a b HM MT HC HP HK HV HI HO HB)|exact tt].
Defined.
Definition at_step G P V H W K j
 (HM:derives G (conditions P))
 (MH:derives G (ArithmeticHeadPathProgram.model V (source_aux P) (Succ (source_bound P)) H))
 (MT:derives G (ArithmeticHeadPathProgram.model W (out_aux P) (Succ (out_aux_bound P)) K))
 (HC:derives G (Le (limit P V) W))
 (HP:derives G (before (property P V H W K) j)) : derives G (at_code P V H W K j).
Proof.
 pose proof (push 7 (Add V (sub_bound P)) G _ HM) as PM;unfold raise in PM;cbn [rename_formula] in PM;rewrite conditions_rename in PM;cbn [rename_term] in PM.
 pose proof (push 7 (Add V (sub_bound P)) G _ MH) as PH;unfold raise in PH;cbn [rename_formula] in PH;rewrite ArithmeticHeadPathProgram.model_rename in PH;cbn [rename_term] in PH.
 pose proof (push 7 (Add V (sub_bound P)) G _ MT) as PT;unfold raise in PT;cbn [rename_formula] in PT;rewrite ArithmeticHeadPathProgram.model_rename in PT;cbn [rename_term] in PT.
 pose proof (push 7 (Add V (sub_bound P)) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC;cbn [rename_term] in PC.
 pose proof (push 7 (Add V (sub_bound P)) G _ HP) as PP;unfold raise in PP;cbn [rename_formula] in PP;rewrite before_rename,property_rename in PP;cbn [rename_term] in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro.
 eapply point_step;[relax PM|relax PH|relax PT|relax PC|relax PP|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_substituted G P V H W K
 (HM:derives G (conditions P))
 (MH:derives G (ArithmeticHeadPathProgram.model V (source_aux P) (Succ (source_bound P)) H))
 (MT:derives G (ArithmeticHeadPathProgram.model W (out_aux P) (Succ (out_aux_bound P)) K))
 (HC:derives G (Le (limit P V) W)) : derives G (All (property P V H W K)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;cbn [rename_formula] in PM;rewrite conditions_rename in PM;cbn [rename_term] in PM.
 pose proof (renaming _ _ Datatypes.S MH) as PH;cbn [rename_formula] in PH;rewrite ArithmeticHeadPathProgram.model_rename in PH;cbn [rename_term] in PH.
 pose proof (renaming _ _ Datatypes.S MT) as PT;cbn [rename_formula] in PT;rewrite ArithmeticHeadPathProgram.model_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC;cbn [rename_term] in PC.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|apply under;exact PH|apply under;exact PT|apply under;exact PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P V H W K)) end;apply here.
Defined.
Definition transport G P V H W K j n k v t u a b
 (HM:derives G (conditions P))
 (MH:derives G (ArithmeticHeadPathProgram.model V (source_aux P) (Succ (source_bound P)) H))
 (MT:derives G (ArithmeticHeadPathProgram.model W (out_aux P) (Succ (out_aux_bound P)) K))
 (HC:derives G (Le (limit P V) W))
 (HK:derives G (Le k n)) (HV:derives G (scoped P n v)) (HF:derives G (ArithmeticHeadPathProgram.fact V H (Succ n) t j u))
 (HI:derives G (fact (sub_table P) (Succ (sub_bound P)) Substitute [k;v;t;a]))
 (HO:derives G (fact (sub_table P) (Succ (sub_bound P)) Substitute [k;v;u;b])) : derives G (ArithmeticHeadPathProgram.fact W K n a j b).
Proof.
 pose proof (all_elim G _ j (all_substituted G P V H W K HM MH MT HC)) as D;rewrite property_inst in D.
 exact (use_at G P V H W K j n k v t u a b D HK HV HF HI HO).
Defined.
Definition original_transport G P V H W K j n k v t u a b
 (HM:derives G (conditions P))
 (MH:derives G (ArithmeticHeadPathProgram.model V (source_aux P) (Succ (source_bound P)) H))
 (MT:derives G (ArithmeticHeadPathProgram.model W (out_aux P) (Succ (out_aux_bound P)) K))
 (HC:derives G (Le (limit P V) W)) (HK:derives G (Le k n))
 (HV:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;v]))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H (Succ n) t j u))
 (HI:derives G (substituted P k v t a)) (HO:derives G (substituted P k v u b)) : derives G (ArithmeticHeadPathProgram.fact W K n a j b).
Proof. exact (transport G P V H W K j n k v t u a b HM MH MT HC HK (original_valid G P n v HM HV) HF HI HO). Defined.

End ArithmeticHeadSubstitution.
