(** Complete bounded source-code induction for both mapped and aligned raw renaming. Genuine raw replacement facts and existing map/alignment certificates construct the original output Shift; no raw totality or hereditary replacement law is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenamingMode StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementFunctionNodes ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode ArithmeticRawReplacementRenamingSyntax ArithmeticRawReplacementRenamingLeaves ArithmeticRawReplacementRenamingNodeInputs ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticRawReplacementRenaming.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode ArithmeticRawReplacementFunctionNodes.ArithmeticRawReplacementFunctionNodes ArithmeticRawReplacementRenamingSyntax.ArithmeticRawReplacementRenamingSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Section Cutoff.
Variable same : bool.
Local Abbreviation environment := (ArithmeticRawReplacementRenamingMode.environment same).
Local Abbreviation input := (ArithmeticRawReplacementRenamingMode.input same).
Local Abbreviation environment_rename := (ArithmeticRawReplacementRenamingMode.environment_rename same).
Local Abbreviation environment_subst := (ArithmeticRawReplacementRenamingMode.environment_subst same).
Local Abbreviation input_rename := (ArithmeticRawReplacementRenamingMode.input_rename same).
Local Abbreviation input_subst := (ArithmeticRawReplacementRenamingMode.input_subst same).
Local Abbreviation environment_bounded := (ArithmeticRawReplacementRenamingSyntax.environment_bounded same).
Local Abbreviation input_bounded := (ArithmeticRawReplacementRenamingSyntax.input_bounded same).
Local Abbreviation point := (ArithmeticRawReplacementRenamingSyntax.point same).
Local Abbreviation one_at := (ArithmeticRawReplacementRenamingSyntax.one_at same).
Local Abbreviation at_code := (ArithmeticRawReplacementRenamingSyntax.at_code same).
Local Abbreviation property := (ArithmeticRawReplacementRenamingSyntax.property same).
Local Abbreviation point_bounded := (ArithmeticRawReplacementRenamingSyntax.point_bounded same).
Local Abbreviation point_rename := (ArithmeticRawReplacementRenamingSyntax.point_rename same).
Local Abbreviation point_subst := (ArithmeticRawReplacementRenamingSyntax.point_subst same).
Local Abbreviation one_bounded := (ArithmeticRawReplacementRenamingSyntax.one_bounded same).
Local Abbreviation one_rename := (ArithmeticRawReplacementRenamingSyntax.one_rename same).
Local Abbreviation one_subst := (ArithmeticRawReplacementRenamingSyntax.one_subst same).
Local Abbreviation at_bounded := (ArithmeticRawReplacementRenamingSyntax.at_bounded same).
Local Abbreviation at_rename := (ArithmeticRawReplacementRenamingSyntax.at_rename same).
Local Abbreviation at_subst := (ArithmeticRawReplacementRenamingSyntax.at_subst same).
Local Abbreviation property_inst := (ArithmeticRawReplacementRenamingSyntax.property_inst same).
Local Abbreviation property_rename := (ArithmeticRawReplacementRenamingSyntax.property_rename same).
Local Abbreviation past_property := (ArithmeticRawReplacementRenamingSyntax.past_property same).
Local Abbreviation one_use := (ArithmeticRawReplacementRenamingSyntax.one_use same).
Local Abbreviation use_at := (ArithmeticRawReplacementRenamingSyntax.use_at same).
Local Abbreviation prior_value := (ArithmeticRawReplacementRenamingSyntax.prior_value same).
Local Abbreviation sort_value := (ArithmeticRawReplacementRenamingLeaves.sort_value same).
Local Abbreviation aligned_variable := (ArithmeticRawReplacementRenamingLeaves.aligned_variable same).
Local Abbreviation variable_value := (ArithmeticRawReplacementRenamingLeaves.variable_value same).
Local Abbreviation binder_result := (ArithmeticRawReplacementRenamingNodeInputs.binder_result same).
Local Abbreviation application_result := (ArithmeticRawReplacementRenamingNodeInputs.application_result same).

Definition environment_source_equal G mode P k E F U (HQ:derives G (Eq E F))
 (HE:derives G (environment mode P k E U)) : derives G (environment mode P k F U).
Proof.
 pose proof (eq_subst G E F (environment mode (rename_parameters Datatypes.S P) (shift_term k) (Var 0) (shift_term U))) as D.
 unfold inst in D;rewrite !environment_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
 exact (D HQ HE).
Defined.
Definition input_source_equal G mode P k t s u (HQ:derives G (Eq t s))
 (HI:derives G (input mode P k t u)) : derives G (input mode P k s u).
Proof.
 pose proof (eq_subst G t s (input mode (rename_parameters Datatypes.S P) (shift_term k) (Var 0) (shift_term u))) as D.
 unfold inst in D;rewrite !input_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
 exact (D HQ HI).
Defined.
Definition sort_case G mode P T  n E t u k F s w
 (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HP:derives G (before (property P T) t)) (HK:derives G (Le k n))
 (HE:derives G (environment mode P k E F)) (HI:derives G (input mode P k t s))
 (HT:derives G (replaced P T (Succ n) F s w)) (BU:derives G (Le u (worker_bound P))) :
 branch (ArithmeticRawReplacementProgram.sort_rule) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (shifted P k u w).
Proof.
 pose proof (push 3 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 3 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 3 (worker_bound P) G _ HE) as PE;unfold raise in PE;rewrite environment_rename in PE.
 pose proof (push 3 (worker_bound P) G _ HI) as PI;unfold raise in PI;rewrite input_rename in PI.
 pose proof (push 3 (worker_bound P) G _ HT) as PT;unfold raise in PT;rewrite replaced_rename in PT;cbn [rename_term] in PT.
 pose proof (push 3 (worker_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
 pose proof (push 3 (worker_bound P) G _ BU) as PU;unfold raise in PU;cbn [rename_formula] in PU.
 unfold branch;unfold raise;rewrite shifted_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticRawReplacementProgram.sort_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticRawReplacementProgram.sort_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C (ArithmeticRawReplacementProgram.sort_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticRawReplacementProgram.sort_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 3 eq_refl (here _ _)) as EU;
 pose proof (external_premise C (ArithmeticRawReplacementProgram.sort_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 0 Scope [Var 0;unary TSort (Var 2)] ltac:(cbn;lia) eq_refl (here _ _)) as X0 end.
 match goal with |-derives ?C _=>
 assert (KN:derives C (Le (up 3 k) (Var 0))) by (eapply right_equality;[apply symmetry;exact EN|apply under;exact PK]);
 assert (ER:derives C (environment mode (up_parameters 3 P) (up 3 k) (Var 1) (up 3 F))) by
 (eapply environment_source_equal;[apply symmetry;exact EE|apply under;exact PE]);
 assert (IR:derives C (input mode (up_parameters 3 P) (up 3 k) (unary TSort (Var 2)) (up 3 s))) by
 (eapply input_source_equal;[apply symmetry;exact ET|apply under;exact PI]);
 assert (TR:derives C (replaced (up_parameters 3 P) (up 3 T) (Succ (Var 0)) (up 3 F) (up 3 s) (up 3 w))) by
 (eapply (ArithmeticFactTransport.transport _ _ _ (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ (up 3 n);up 3 F;up 3 s;up 3 w]);[|apply under;exact PT];split;[apply successor,symmetry;exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]);
 assert (BS:derives C (Le (unary TSort (Var 2)) (up 3 (worker_bound P)))) by
 (eapply left_equality;[apply symmetry;exact EU|apply under;exact PU]) end.
 eapply (ArithmeticFactTransport.transport _ _ _ Shift [up 3 k;unary TSort (Var 2);up 3 w]);
 [split;[apply eq_reflexivity|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]|].
 eapply ((ArithmeticRawReplacementRenamingLeaves.sort_value same) _ mode (up_parameters 3 P) (up 3 T) (Var 0) (Var 2) (up 3 k) (up 3 F) (up 3 s) (up 3 w));
 [apply under;exact PM|apply under;exact PR|exact KN|exact BS|exact X0|exact IR|exact TR].
Defined.
Definition variable_case G mode P T  n E t u k F s w
 (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HP:derives G (before (property P T) t)) (HK:derives G (Le k n))
 (HE:derives G (environment mode P k E F)) (HI:derives G (input mode P k t s))
 (HT:derives G (replaced P T (Succ n) F s w)) (BU:derives G (Le u (worker_bound P))) :
 branch (ArithmeticRawReplacementProgram.variable_rule) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (shifted P k u w).
Proof.
 pose proof (push 5 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 5 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 5 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 (worker_bound P) G _ HE) as PE;unfold raise in PE;rewrite environment_rename in PE.
 pose proof (push 5 (worker_bound P) G _ HI) as PI;unfold raise in PI;rewrite input_rename in PI.
 pose proof (push 5 (worker_bound P) G _ HT) as PT;unfold raise in PT;rewrite replaced_rename in PT;cbn [rename_term] in PT.
 pose proof (push 5 (worker_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
 pose proof (push 5 (worker_bound P) G _ BU) as PU;unfold raise in PU;cbn [rename_formula] in PU.
 unfold branch;unfold raise;rewrite shifted_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticRawReplacementProgram.variable_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticRawReplacementProgram.variable_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C (ArithmeticRawReplacementProgram.variable_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticRawReplacementProgram.variable_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C (ArithmeticRawReplacementProgram.variable_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get) [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as H0;
 pose proof (external_premise C (ArithmeticRawReplacementProgram.variable_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as X0 end.
 match goal with |-derives ?C _=>
 assert (KN:derives C (Le (up 5 k) (Var 0))) by (eapply right_equality;[apply symmetry;exact EN|apply under;exact PK]);
 assert (ER:derives C (environment mode (up_parameters 5 P) (up 5 k) (Var 1) (up 5 F))) by
 (eapply environment_source_equal;[apply symmetry;exact EE|apply under;exact PE]);
 assert (IR:derives C (input mode (up_parameters 5 P) (up 5 k) (unary TVar (Var 2)) (up 5 s))) by
 (eapply input_source_equal;[apply symmetry;exact ET|apply under;exact PI]);
 assert (TR:derives C (replaced (up_parameters 5 P) (up 5 T) (Succ (Var 0)) (up 5 F) (up 5 s) (up 5 w))) by
 (eapply (ArithmeticFactTransport.transport _ _ _ (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ (up 5 n);up 5 F;up 5 s;up 5 w]);[|apply under;exact PT];split;[apply successor,symmetry;exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]);
 assert (BS:derives C (Le (Var 4) (up 5 (worker_bound P)))) by
 (eapply left_equality;[apply symmetry;exact EU|apply under;exact PU]) end.
 eapply (ArithmeticFactTransport.transport _ _ _ Shift [up 5 k;Var 4;up 5 w]);
 [split;[apply eq_reflexivity|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]|].
 eapply ((ArithmeticRawReplacementRenamingLeaves.variable_value same) _ mode (up_parameters 5 P) (up 5 T) (Var 0) (Var 1) (up 5 F) (Var 2) (Var 3) (Var 4) (up 5 k) (up 5 s) (up 5 w));
 [apply under;exact PM|apply under;exact PR|exact X0|exact H0|exact KN|exact ER|exact IR|exact TR].
Defined.
Definition binder_case G mode P T lam n E t u k F s w
 (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HP:derives G (before (property P T) t)) (HK:derives G (Le k n))
 (HE:derives G (environment mode P k E F)) (HI:derives G (input mode P k t s))
 (HT:derives G (replaced P T (Succ n) F s w)) (BU:derives G (Le u (worker_bound P))) :
 branch (ArithmeticRawReplacementProgram.binder_rule lam) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (shifted P k u w).
Proof.
 pose proof (push 7 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 7 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 (worker_bound P) G _ HE) as PE;unfold raise in PE;rewrite environment_rename in PE.
 pose proof (push 7 (worker_bound P) G _ HI) as PI;unfold raise in PI;rewrite input_rename in PI.
 pose proof (push 7 (worker_bound P) G _ HT) as PT;unfold raise in PT;rewrite replaced_rename in PT;cbn [rename_term] in PT.
 pose proof (push 7 (worker_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
 pose proof (push 7 (worker_bound P) G _ BU) as PU;unfold raise in PU;cbn [rename_formula] in PU.
 unfold branch;rewrite binder_size;unfold raise;rewrite shifted_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [n;E;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [n;E;t;u] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [n;E;t;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as H0;
 pose proof (recursive_premise C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 1 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map) [Var 1;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as H1;
 pose proof (recursive_premise C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 2 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ (Var 0);binary GExtend (Var 6) (unary TVar (nc 0));Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as H2 end.
 rewrite binder_size in EN,EE,ET,EU,H0,H1,H2.
 match goal with |-derives ?C _=>
 assert (KN:derives C (Le (up 7 k) (Var 0))) by (eapply right_equality;[apply symmetry;exact EN|apply under;exact PK]);
 assert (ER:derives C (environment mode (up_parameters 7 P) (up 7 k) (Var 1) (up 7 F))) by
 (eapply environment_source_equal;[apply symmetry;exact EE|apply under;exact PE]);
 assert (IR:derives C (input mode (up_parameters 7 P) (up 7 k) (binary (binder_tag lam) (Var 2) (Var 3)) (up 7 s))) by
 (eapply input_source_equal;[apply symmetry;exact ET|apply under;exact PI]);
 assert (TR:derives C (replaced (up_parameters 7 P) (up 7 T) (Succ (Var 0)) (up 7 F) (up 7 s) (up 7 w))) by
 (eapply (ArithmeticFactTransport.transport _ _ _ (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ (up 7 n);up 7 F;up 7 s;up 7 w]);[|apply under;exact PT];split;[apply successor,symmetry;exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]);
 assert (BS:derives C (Le (binary (binder_tag lam) (Var 4) (Var 5)) (up 7 (worker_bound P)))) by
 (eapply left_equality;[apply symmetry;exact EU|apply under;exact PU]);
 assert (IA:derives C (at_code (up_parameters 7 P) (up 7 T) (Var 2))) by
 (eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply first_bound]]);
 assert (IB:derives C (at_code (up_parameters 7 P) (up 7 T) (Var 3))) by
 (eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply second_bound]]) end.
 eapply (ArithmeticFactTransport.transport _ _ _ Shift [up 7 k;binary (binder_tag lam) (Var 4) (Var 5);up 7 w]);
 [split;[apply eq_reflexivity|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]|].
 eapply ((ArithmeticRawReplacementRenamingNodeInputs.binder_result same) _ mode (up_parameters 7 P) (up 7 T) lam (Var 0) (Var 1) (Var 6) (Var 2) (Var 3) (Var 4) (Var 5) (up 7 k) (up 7 F) (up 7 s) (up 7 w));
 [apply under;exact PM|apply under;exact PR|exact IA|exact IB|exact H0|exact H1|exact H2|exact BS|exact KN|exact ER|exact IR|exact TR].
Defined.
Definition application_case G mode P T  n E t u k F s w
 (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HP:derives G (before (property P T) t)) (HK:derives G (Le k n))
 (HE:derives G (environment mode P k E F)) (HI:derives G (input mode P k t s))
 (HT:derives G (replaced P T (Succ n) F s w)) (BU:derives G (Le u (worker_bound P))) :
 branch (ArithmeticRawReplacementProgram.application_rule) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (shifted P k u w).
Proof.
 pose proof (push 6 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 6 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 6 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 6 (worker_bound P) G _ HE) as PE;unfold raise in PE;rewrite environment_rename in PE.
 pose proof (push 6 (worker_bound P) G _ HI) as PI;unfold raise in PI;rewrite input_rename in PI.
 pose proof (push 6 (worker_bound P) G _ HT) as PT;unfold raise in PT;rewrite replaced_rename in PT;cbn [rename_term] in PT.
 pose proof (push 6 (worker_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
 pose proof (push 6 (worker_bound P) G _ BU) as PU;unfold raise in PU;cbn [rename_formula] in PU.
 unfold branch;unfold raise;rewrite shifted_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as H0;
 pose proof (recursive_premise C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) 1 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as H1 end.
 match goal with |-derives ?C _=>
 assert (KN:derives C (Le (up 6 k) (Var 0))) by (eapply right_equality;[apply symmetry;exact EN|apply under;exact PK]);
 assert (ER:derives C (environment mode (up_parameters 6 P) (up 6 k) (Var 1) (up 6 F))) by
 (eapply environment_source_equal;[apply symmetry;exact EE|apply under;exact PE]);
 assert (IR:derives C (input mode (up_parameters 6 P) (up 6 k) (binary TApp (Var 2) (Var 3)) (up 6 s))) by
 (eapply input_source_equal;[apply symmetry;exact ET|apply under;exact PI]);
 assert (TR:derives C (replaced (up_parameters 6 P) (up 6 T) (Succ (Var 0)) (up 6 F) (up 6 s) (up 6 w))) by
 (eapply (ArithmeticFactTransport.transport _ _ _ (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ (up 6 n);up 6 F;up 6 s;up 6 w]);[|apply under;exact PT];split;[apply successor,symmetry;exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]);
 assert (BS:derives C (Le (binary TApp (Var 4) (Var 5)) (up 6 (worker_bound P)))) by
 (eapply left_equality;[apply symmetry;exact EU|apply under;exact PU]);
 assert (IA:derives C (at_code (up_parameters 6 P) (up 6 T) (Var 2))) by
 (eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply first_bound]]);
 assert (IB:derives C (at_code (up_parameters 6 P) (up 6 T) (Var 3))) by
 (eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply second_bound]]) end.
 eapply (ArithmeticFactTransport.transport _ _ _ Shift [up 6 k;binary TApp (Var 4) (Var 5);up 6 w]);
 [split;[apply eq_reflexivity|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]|].
 eapply ((ArithmeticRawReplacementRenamingNodeInputs.application_result same) _ mode (up_parameters 6 P) (up 6 T) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (up 6 k) (up 6 F) (up 6 s) (up 6 w));
 [apply under;exact PM|apply under;exact PR|exact IA|exact IB|exact H0|exact H1|exact BS|exact KN|exact ER|exact IR|exact TR].
Defined.
Definition point_step G mode P T t n E v k F s w
 (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HP:derives G (before (property P T) t)) (HK:derives G (Le k n))
 (HF:derives G (replaced P T n E t v))
 (HE:derives G (environment mode P k E F)) (HI:derives G (input mode P k t s))
 (HT:derives G (replaced P T (Succ n) F s w)) : derives G (shifted P k v w).
Proof.
 pose proof (raw_field G P T ArithmeticRawReplacementProgram.Replace [n;E;t;v] 3 HF) as BV.
 eapply (ArithmeticRawReplacementProgram.cases G ArithmeticRawReplacementProgram.Replace
 (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P)) [n;E;t;v] (shifted P k v w));[|exact HR|exact HF].
 split;[eapply sort_case;[exact HM|exact HR|exact HP|exact HK|exact HE|exact HI|exact HT|exact BV]|].
 split;[eapply variable_case;[exact HM|exact HR|exact HP|exact HK|exact HE|exact HI|exact HT|exact BV]|].
 split;[eapply (binder_case _ mode P T false);[exact HM|exact HR|exact HP|exact HK|exact HE|exact HI|exact HT|exact BV]|].
 split;[eapply (binder_case _ mode P T true);[exact HM|exact HR|exact HP|exact HK|exact HE|exact HI|exact HT|exact BV]|].
 split;[eapply application_case;[exact HM|exact HR|exact HP|exact HK|exact HE|exact HI|exact HT|exact BV]|exact tt].
Defined.
Definition one_step G mode P T t (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HP:derives G (before (property P T) t)) : derives G (one_at mode P T t).
Proof.
 pose proof (push 7 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 7 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro.
 eapply (point_step _ mode (up_parameters 7 P));[relax PM|relax PR|relax PP|
 do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition at_step G P T t (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HP:derives G (before (property P T) t)) : derives G (at_code P T t).
Proof. apply and_intro;eapply one_step;[exact HM|exact HR|exact HP|exact HM|exact HR|exact HP]. Defined.
Definition all_natural G P T (HM:derives G (conditions P)) (HR:derives G (model P T)) : derives G (All (property P T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite model_rename in PR.
 apply all_intro,imp_intro;eapply at_step;[relax PM|relax PR|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P T)) end.
 apply here.
Defined.
Definition replacement_naturality G mode P T t n E v k F s w
 (HM:derives G (conditions P)) (HR:derives G (model P T)) (HK:derives G (Le k n))
 (HF:derives G (replaced P T n E t v))
 (HE:derives G (environment mode P k E F)) (HI:derives G (input mode P k t s))
 (HT:derives G (replaced P T (Succ n) F s w)) : derives G (shifted P k v w).
Proof.
 pose proof (all_elim G _ t (all_natural G P T HM HR)) as D;rewrite property_inst in D.
 exact (use_at G mode P T t n E v k F s w D HK HF HE HI HT).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 11
 (let P:=HereditaryNaturalityParameters (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) in
 Imp (conditions P) (Imp (model P (Var 0)) (All (property P (Var 0))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 11 apply all_intro;do 2 apply imp_intro;eapply all_natural;[apply under,here|apply here]. Defined.

End Cutoff.
End ArithmeticRawReplacementRenaming.
