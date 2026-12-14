(** Construct identity alignment at zero and transport the successor
    case through the actual parent identities and both environment shifts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup ArithmeticIdentityAlignmentSyntax ArithmeticIdentityEnvironmentViews ArithmeticIdentityEnvironmentFunctionality ArithmeticEnvironmentMapSeed ArithmeticEnvironmentAlignmentLift.
Module ArithmeticIdentityAlignmentValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup.ArithmeticEnvironmentAlignmentSetup ArithmeticIdentityAlignmentSyntax.ArithmeticIdentityAlignmentSyntax.
Definition lifted:=ArithmeticEnvironmentAlignmentLift.lifted.
Lemma lifted_rename X f : rename_term f (lifted X)=lifted (rename_term f X).
Proof. unfold lifted,ArithmeticEnvironmentAlignmentLift.lifted;rewrite binary_rename,ArithmeticArgumentPruning.ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition base_value G P n E F (HM:derives G (conditions P)) (HE:derives G (identity P n E)) (HF:derives G (identity P (Succ n) F)) :
 derives G (aligned P Zero Zero E F).
Proof.
 pose proof (identity_field G P n E 1 HE) as BE.
 pose proof (identity_field G P (Succ n) F 1 HF) as BF.
 pose proof (push 2 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (worker_bound P) G _ HE) as PE;unfold raise in PE;rewrite identity_rename in PE.
 pose proof (push 2 (worker_bound P) G _ BE) as PBE;unfold raise in PBE;cbn [rename_formula] in PBE.
 pose proof (push 2 (worker_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF.
 pose proof (ArithmeticIdentityEnvironmentViews.successor_view G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) n F
  (worker_model G P (core G P HM)) HF) as HV.
 unfold ArithmeticIdentityEnvironmentViews.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite aligned_rename;cbn [rename_term].
 eapply transport;[|eapply (base _ (up_parameters 2 P) Zero (up 2 E) (Var 0) (unary TVar Zero));[apply under;exact PM|apply zero|apply under;exact PBE| |]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;eapply and_left;apply here|exact tt]]]].
 - eapply left_equality;[eapply and_left;apply here|apply under;exact PBF].
 - eapply ArithmeticEnvironmentMapSeed.from_shift;[eapply core;apply under;exact PM|].
   eapply transport;[|eapply and_right;eapply and_right;apply here].
   split;[|split;[apply eq_reflexivity|exact tt]].
   eapply ArithmeticIdentityEnvironmentFunctionality.identity_unique;
    [eapply original_model;eapply core;apply under;exact PM|eapply worker_model;eapply core;apply under;exact PM| |apply under;exact PE].
   eapply and_left;eapply and_right;apply here.
Defined.
Definition successor_value G P k n E X F (HM:derives G (conditions P)) (BN:derives G (zero_guard P))
 (HK:derives G (Le k n)) (BX:derives G (Le (lifted X) (worker_bound P))) (HP:derives G (at_code P k))
 (HE:derives G (identity P n E)) (HX:derives G (envshift P E X)) (HF:derives G (identity P (Succ (Succ n)) F)) :
 derives G (aligned P (Succ k) (Succ k) (lifted X) F).
Proof.
 pose proof (identity_field G P (Succ (Succ n)) F 1 HF) as BF.
 assert (BK:derives G (Le (Succ k) (worker_bound P))) by
  (eapply transitive;[apply ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone;exact HK|
   apply ArithmeticCallBounds.ArithmeticCallBounds.forget_successor;exact (identity_field G P (Succ (Succ n)) F 0 HF)]).
 pose proof (push 2 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (worker_bound P) G _ BN) as PBN;unfold raise in PBN;rewrite zero_guard_rename in PBN.
 pose proof (push 2 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (push 2 (worker_bound P) G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula rename_term] in PBK.
 pose proof (push 2 (worker_bound P) G _ BX) as PBX;unfold raise in PBX;cbn [rename_formula] in PBX.
 pose proof (push 2 (worker_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF.
 pose proof (push 2 (worker_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP.
 pose proof (push 2 (worker_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite identity_rename in PHE.
 pose proof (push 2 (worker_bound P) G _ HX) as PHX;unfold raise in PHX;rewrite envshift_rename in PHX.
 rewrite lifted_rename in PBX.
 pose proof (ArithmeticIdentityEnvironmentViews.successor_view G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ n) F
  (worker_model G P (core G P HM)) HF) as HV.
 unfold ArithmeticIdentityEnvironmentViews.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite aligned_rename,lifted_rename;cbn [rename_term].
 eapply transport;[|eapply (ArithmeticEnvironmentAlignmentLift.lift _ (up_parameters 2 P));
  [apply under;exact PHM|apply under;exact PBK|apply under;exact PBK|apply under;exact PBN|apply under;exact PBX| | |apply under;exact PHX|]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;eapply and_left;apply here|exact tt]]]].
 - eapply left_equality;[eapply and_left;apply here|apply under;exact PBF].
 - eapply use_at;[apply under;exact PHP|apply under;exact PHK|apply under;exact PHE|eapply and_left;eapply and_right;apply here].
 - eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticIdentityAlignmentValues.
Print Assumptions ArithmeticIdentityAlignmentValues.base_value.
Print Assumptions ArithmeticIdentityAlignmentValues.successor_value.
