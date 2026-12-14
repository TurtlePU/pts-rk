(** Complete bounded numeric-index induction constructs both lookup
    branches under alignment; no destination lookup is supplied. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction ArithmeticMappedLookup ArithmeticEnvironmentInsertionBounds ArithmeticEnvironmentLookupViews ArithmeticAlignedLookupSyntax ArithmeticEnvironmentAlignmentProgram ArithmeticAlignedLookupValues ArithmeticAlignedLookupCases.
Module ArithmeticAlignedLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup.ArithmeticEnvironmentAlignmentSetup ArithmeticMappedLookupSyntax.ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction.ArithmeticMappedLookupConstruction ArithmeticAlignedLookupSyntax.ArithmeticAlignedLookupSyntax ArithmeticAlignedLookupValues.ArithmeticAlignedLookupValues ArithmeticAlignedLookupCases.ArithmeticAlignedLookupCases.
Definition point_zero G P Y U k j E F u (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y))
 (BJ:derives G (Le j (worker_bound P))) (BF:derives G (Le F (worker_bound P)))
 (HI:derives G (aligned P j k E F)) (HG:derives G (get P E Zero u)) : derives G (result P Y U k j F Zero u).
Proof.
 eapply ArithmeticEnvironmentAlignmentProgram.cases;[|exact (map_model G P (core G P HM))|exact HI].
 split;[exact (base_branch G P Y U k j E F Zero u HM MT CY BF HG)|].
 split;[exact (zero_branch G P Y U k j E F u HM MT CY BF HG)|exact tt].
Defined.
Definition point_successor G P Y U k j E F i u (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y))
 (HP:derives G (at_code P Y U k i))
 (BJ:derives G (Le j (worker_bound P))) (BF:derives G (Le F (worker_bound P)))
 (HI:derives G (aligned P j k E F)) (HG:derives G (get P E (Succ i) u)) : derives G (result P Y U k j F (Succ i) u).
Proof.
 eapply ArithmeticEnvironmentAlignmentProgram.cases;[|exact (map_model G P (core G P HM))|exact HI].
 split;[exact (base_branch G P Y U k j E F (Succ i) u HM MT CY BF HG)|].
 split;[exact (successor_branch G P Y U k j E F i u HM MT CY BF BJ HP HG)|exact tt].
Defined.
Definition at_zero G P Y U k (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) : derives G (at_code P Y U k Zero).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 4 (worker_bound P) G _ MT) as PMT;unfold raise in PMT;rewrite output_model_rename in PMT.
 pose proof (push 4 (worker_bound P) G _ CY) as PCY;unfold raise in PCY;cbn [rename_formula] in PCY.
 rewrite limit_rename in PCY.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (point_zero _ (up_parameters 4 P));[relax PHM|relax PMT|relax PCY| | |apply under,here|apply here].
 - apply under,under;exact (variable_bound 4 (worker_bound P) G 3 ltac:(lia)).
 - apply under,under;exact (variable_bound 4 (worker_bound P) G 1 ltac:(lia)).
Defined.
Definition at_successor G P Y U k i (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) (HP:derives G (at_code P Y U k i)) : derives G (at_code P Y U k (Succ i)).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 4 (worker_bound P) G _ MT) as PMT;unfold raise in PMT;rewrite output_model_rename in PMT.
 pose proof (push 4 (worker_bound P) G _ CY) as PCY;unfold raise in PCY;cbn [rename_formula] in PCY.
 pose proof (push 4 (worker_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP.
 rewrite limit_rename in PCY.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (point_successor _ (up_parameters 4 P));[relax PHM|relax PMT|relax PCY|relax PHP| | |apply under,here|apply here].
 - apply under,under;exact (variable_bound 4 (worker_bound P) G 3 ltac:(lia)).
 - apply under,under;exact (variable_bound 4 (worker_bound P) G 1 ltac:(lia)).
Defined.
Definition all_transport G P Y U k (HM:derives G (conditions P)) (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) : derives G (All (property P Y U k)).
Proof.
 apply induct;[apply at_bounded|rewrite property_inst;exact (at_zero G P Y U k HM MT CY)|].
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MT) as PT;rewrite output_model_rename in PT.
 pose proof (renaming _ _ S CY) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 apply all_intro,imp_intro;rewrite property_next.
 eapply at_successor;[apply under;exact PM|apply under;exact PT|apply under;exact PC|apply here].
Defined.
Definition lookup_transport G P Y U k j E F i u (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y))
 (BJ:derives G (Le j (worker_bound P))) (BF:derives G (Le F (worker_bound P)))
 (HI:derives G (aligned P j k E F)) (HG:derives G (get P E i u)) : derives G (result P Y U k j F i u).
Proof. pose proof (all_elim G _ i (all_transport G P Y U k HM MT CY)) as HP;rewrite property_inst in HP;exact (use_at G P Y U k i j E F u HP BJ BF HI HG). Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (let P:=EnvironmentMapParameters (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) in Imp (conditions P) (Imp (output_model P (Var 2) (Var 1)) (Imp (Le (limit P) (Var 2)) (All (property P (Var 2) (Var 1) (Var 0))))))))))))))))).
Proof. do 11 apply all_intro;do 3 apply imp_intro;eapply all_transport;[apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticAlignedLookup.
Print Assumptions ArithmeticAlignedLookup.lookup_transport.
Print Assumptions ArithmeticAlignedLookup.universal.
