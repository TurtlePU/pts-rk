(** Actual substitution environments at cutoff zero align at (Succ k,k)
    by extending the identity alignment with the original argument Shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup ArithmeticIdentityAlignmentSyntax ArithmeticIdentityEnvironmentViews ArithmeticIdentityEnvironmentFunctionality ArithmeticEnvironmentMapSeed ArithmeticEnvironmentAlignmentLift ArithmeticIdentityAlignment ArithmeticPushEnvironmentViews.
Module ArithmeticPushAlignment.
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
Definition push_zero P n u E:=fact (worker_table P) (Succ (worker_bound P)) (slot Push) [Zero;n;u;E].
Lemma push_zero_rename P n u E f : rename_formula f (push_zero P n u E)=push_zero (rename_parameters f P) (rename_term f n) (rename_term f u) (rename_term f E).
Proof. unfold push_zero;rewrite fact_rename;reflexivity. Qed.
Definition push_field G P n u E j (H:derives G (push_zero P n u E)) : derives G (Le (nth j [Zero;n;u;E] Zero) (worker_bound P)).
Proof. apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (slot Push) [Zero;n;u;E] j H). Defined.
Definition after_left G P k n u v E F D (HM:derives G (conditions P)) (BN:derives G (zero_guard P))
 (HK:derives G (Le k n)) (BK:derives G (Le (Succ k) (worker_bound P)))
 (BE:derives G (Le E (worker_bound P))) (BF:derives G (Le F (worker_bound P)))
 (EE:derives G (Eq E (binary GExtend D u))) (HD:derives G (identity P n D))
 (HS:derives G (shifted P k u v)) (HF:derives G (push_zero P (Succ n) v F)) : derives G (aligned P (Succ k) k E F).
Proof.
 pose proof (push 1 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 1 (worker_bound P) G _ BN) as PBN;unfold raise in PBN;rewrite zero_guard_rename in PBN.
 pose proof (push 1 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (push 1 (worker_bound P) G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula rename_term] in PBK.
 pose proof (push 1 (worker_bound P) G _ BE) as PBE;unfold raise in PBE;cbn [rename_formula] in PBE.
 pose proof (push 1 (worker_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF.
 pose proof (push 1 (worker_bound P) G _ EE) as PEE;unfold raise in PEE;cbn [rename_formula] in PEE.
 pose proof (push 1 (worker_bound P) G _ HD) as PHD;unfold raise in PHD;rewrite identity_rename in PHD.
 pose proof (push 1 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
 rewrite binary_rename in PEE.
 pose proof (ArithmeticPushEnvironmentViews.base_view G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ n) v F
  (worker_model G P (core G P HM)) HF) as HV.
 unfold ArithmeticPushEnvironmentViews.base_result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite aligned_rename;cbn [rename_term].
 eapply transport;[|eapply (step _ (up_parameters 1 P) (up 1 k) (up 1 k) (up 1 D) (Var 0) (up 1 u) (up 1 v));
  [apply under;exact PHM|apply under;exact PBK| | | | |apply under;exact PHS]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;apply under;exact PEE|split;[apply symmetry;eapply and_left;apply here|exact tt]]]].
 - apply ArithmeticCallBounds.ArithmeticCallBounds.forget_successor;apply under;exact PBK.
 - eapply left_equality;[apply under;exact PEE|apply under;exact PBE].
 - eapply left_equality;[eapply and_left;apply here|apply under;exact PBF].
 - eapply ArithmeticIdentityAlignment.identities;[apply under;exact PHM|apply under;exact PBN|apply under;exact PHK|apply under;exact PHD|eapply and_right;apply here].
Defined.
Definition at_zero G P k n u v E F (HM:derives G (conditions P)) (BN:derives G (zero_guard P))
 (HK:derives G (Le k n)) (HS:derives G (shifted P k u v))
 (HE:derives G (push_zero P n u E)) (HF:derives G (push_zero P (Succ n) v F)) : derives G (aligned P (Succ k) k E F).
Proof.
 pose proof (push_field G P n u E 3 HE) as BE.
 pose proof (push_field G P (Succ n) v F 3 HF) as BF.
 assert (BK:derives G (Le (Succ k) (worker_bound P))) by
  (eapply transitive;[apply ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone;exact HK|exact (push_field G P (Succ n) v F 1 HF)]).
 pose proof (push 1 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 1 (worker_bound P) G _ BN) as PBN;unfold raise in PBN;rewrite zero_guard_rename in PBN.
 pose proof (push 1 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (push 1 (worker_bound P) G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula rename_term] in PBK.
 pose proof (push 1 (worker_bound P) G _ BE) as PBE;unfold raise in PBE;cbn [rename_formula] in PBE.
 pose proof (push 1 (worker_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF.
 pose proof (push 1 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
 pose proof (push 1 (worker_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite push_zero_rename in PHF.
 pose proof (ArithmeticPushEnvironmentViews.base_view G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) n u E
  (worker_model G P (core G P HM)) HE) as HV.
 unfold ArithmeticPushEnvironmentViews.base_result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite aligned_rename;cbn [rename_term].
 eapply (after_left _ (up_parameters 1 P));[apply under;exact PHM|apply under;exact PBN|apply under;exact PHK|apply under;exact PBK|
  apply under;exact PBE|apply under;exact PBF| | |apply under;exact PHS|apply under;exact PHF].
 - eapply and_left;apply here.
 - eapply and_right;apply here.
Defined.
End ArithmeticPushAlignment.
Print Assumptions ArithmeticPushAlignment.at_zero.
