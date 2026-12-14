(** Compute the grade of a lambda classifier directly from its two original grade codes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSortRule ArithmeticTypingLocalConstructors ArithmeticNormalConstructors ArithmeticReadbackConstructors ArithmeticNumericConstructors ArithmeticNormalEnvironmentBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets ArithmeticGroundClauseConstruction ArithmeticNaturalTotality ArithmeticNaturalSuccessorBound ArithmeticPairSquaring.
Module ArithmeticTypedSourceProductGrade.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Definition maximum G (right:bool) W R x y (MR:derives G (model W R (Succ W)))
 (CMP:derives G (if right then Le x y else Le y x))
 (CAP:derives G (Le (invoke Maximum [x;y;if right then y else x]) W)):
 derives G (fact R (Succ W) Maximum [x;y;if right then y else x]).
Proof.
 eapply (ArithmeticGroundClauseConstruction.original_instance G (if right then maximum_right else maximum_left)
  (if right then 64 else 63) W R (fun i=>match i with 0=>x|_=>y end));
 [destruct right;reflexivity|exact MR| |destruct right;apply eq_reflexivity| |destruct right;apply eq_reflexivity|exact CAP].
 - intros [|[|i]] Hi;try (destruct right;cbn in Hi;exfalso;lia);
   first [eapply transitive;[exact (call_field G Maximum [x;y;if right then y else x] 0)|exact CAP]|
          eapply transitive;[exact (call_field G Maximum [x;y;if right then y else x] 1)|exact CAP]].
 - destruct right;apply and_intro;[exact CMP|apply eq_reflexivity|exact CMP|apply eq_reflexivity].
Defined.
Definition ceiling a b:=Add (ArithmeticPairSquaring.square (unary TVar a)) b.
Definition value W R av bv K c cv:=
 And (Le c K) (And (fact R (Succ W) Natural [c;cv]) (fact R (Succ W) Maximum [Succ av;bv;cv])).
Definition grade W R av bv K:=ArithmeticBoundedQuantifierBlocks.exists_block 2 W (value (up 2 W) (up 2 R) (up 2 av) (up 2 bv) (up 2 K) (Var 1) (Var 0)).
Lemma value_rename W R av bv K c cv f : rename_formula f (value W R av bv K c cv)=
 value (rename_term f W) (rename_term f R) (rename_term f av) (rename_term f bv) (rename_term f K) (rename_term f c) (rename_term f cv).
Proof. unfold value;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma value_subst W R av bv K c cv f : subst_formula f (value W R av bv K c cv)=
 value (subst_term f W) (subst_term f R) (subst_term f av) (subst_term f bv) (subst_term f K) (subst_term f c) (subst_term f cv).
Proof. unfold value;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma grade_rename W R av bv K f : rename_formula f (grade W R av bv K)=
 grade (rename_term f W) (rename_term f R) (rename_term f av) (rename_term f bv) (rename_term f K).
Proof. unfold grade;rewrite block_rename,value_rename,!up_rename;reflexivity. Qed.
Lemma ceiling_rename a b f : rename_term f (ceiling a b)=ceiling (rename_term f a) (rename_term f b).
Proof. unfold ceiling,ArithmeticPairSquaring.square;cbn [rename_term];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition introduce G W R av bv K c cv (B:derives G (Le c K))
 (N:derives G (fact R (Succ W) Natural [c;cv])) (MX:derives G (fact R (Succ W) Maximum [Succ av;bv;cv])):
 derives G (grade W R av bv K).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>cv|_=>c end)).
 - intros [|[|z]] I;try lia;apply reflects;[exact (field_bound _ _ _ _ _ 1 N)|exact (field_bound _ _ _ _ _ 0 N)].
 - rewrite value_subst,!assign_up;apply and_intro;[exact B|apply and_intro;assumption].
Defined.
Definition construct G W R a av b bv (MR:derives G (model W R (Succ W)))
 (NA:derives G (fact R (Succ W) Natural [a;av])) (NB:derives G (fact R (Succ W) Natural [b;bv]))
 (HN:derives G (Le (head_limit (Succ av)) W))
 (HL:derives G (Le (invoke Maximum [Succ av;bv;Succ av]) W))
 (HR:derives G (Le (invoke Maximum [Succ av;bv;bv]) W)):
 derives G (grade W R av bv (ceiling a b)).
Proof.
 eapply or_elim;[exact (compare G (Succ av) bv)| |].
 - eapply (introduce _ _ _ _ _ _ b bv);[apply extend_left|apply under;exact NB|].
   eapply (maximum _ true);[apply under;exact MR|apply here|apply under;exact HR].
 - assert (MX:derives (Le (Succ bv) (Succ av)::G) (fact R (Succ W) Maximum [Succ av;bv;Succ av])).
   { eapply (maximum _ false);[apply under;exact MR|apply forget_successor,here|apply under;exact HL]. }
   pose proof (renaming _ _ S MX) as QX;rewrite fact_rename in QX;cbn [map rename_term] in QX.
   pose proof (renaming _ _ S MR) as QM;rewrite model_rename in QM;cbn [rename_term] in QM.
   pose proof (renaming _ _ S NA) as QA;rewrite fact_rename in QA;cbn [map rename_term] in QA.
   eapply ex_elim;[apply under;exact (ArithmeticNaturalTotality.natural_total G W R (Succ av) MR HN)|].
   unfold shift_formula;rewrite grade_rename,ceiling_rename.
   eapply (introduce _ _ _ _ _ _ (Var 0) (Succ (shift_term av)));[|eapply and_right;eapply and_right;apply here|relax QX].
   eapply transitive;[|apply extend_right].
   eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|]. eapply ArithmeticNaturalSuccessorBound.bound;
     [relax QM|relax QA|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticTypedSourceProductGrade.
Print Assumptions ArithmeticTypedSourceProductGrade.construct.
