(** Construct both common model chains for the elementary substitution square. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticReadbackCommonChain ArithmeticForwardState ArithmeticElementaryForwardSyntax
 ArithmeticElementaryForwardCapacity ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryReadbackForwardSyntax ArithmeticElementaryReadbackForward ArithmeticSubstitutionReadbackSquare ArithmeticCountedModelBounds ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From PTSrk.SelfConsistency Require Import ArithmeticElementarySubstitutionSquareSyntax ArithmeticElementarySubstitutionSquare ArithmeticUniformSubstitutionReadback ArithmeticCommonStandardChain ArithmeticFiniteSetActions ArithmeticClauseAssignments ArithmeticModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticElementarySubstitutionReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBoundedPrefix.
Module ArithmeticElementarySubstitutionReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.




Import ArithmeticElementarySubstitutionReadbackSyntax.ArithmeticElementarySubstitutionReadbackSyntax.
Definition enlarge_count G W R N S n t c v d
 (HB:derives G (Le c d)) (HR:derives G (ArithmeticReadbackCommonChain.result W R N S n t c v)) :
 derives G (ArithmeticReadbackCommonChain.result W R N S n t d v).
Proof. apply and_intro;[eapply and_left;exact HR|].
 apply and_intro;[eapply and_left;eapply and_right;exact HR|].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact HR|].
 apply (ArithmeticStandardBoundedPrefix.enlarge G W S n t v c d HB);do 3 eapply and_right;exact HR.
Defined.
Definition from_models G f R N H S P Q K L
 (HI:derives G (inputs f))
 (HS:derives G (ArithmeticStandardChainSyntax.common (source f) R N H S))
 (HT:derives G (ArithmeticStandardChainSyntax.common (target f) P Q K L))
 (BP:derives G (Le P (storage f))) : derives G (package f).
Proof.
 pose proof (ArithmeticReadbackCommonChain.export G (f 0) (f 1) (f 2) (f 3)
  (source f) R N H S (Succ (f 14)) (f 15) (f 17) (f 16) (body G f HI) HS
  (ArithmeticUniformSubstitutionReadback.body_capacity G f)) as HB.
 pose proof (ArithmeticReadbackCommonChain.export G (f 4) (f 5) (f 6) (f 7)
  (source f) R N H S (f 14) (f 18) (f 20) (f 19) (argument G f HI) HS
  (ArithmeticUniformSubstitutionReadback.argument_capacity G f)) as HU.
 pose proof (ArithmeticReadbackCommonChain.export G (f 8) (f 9) (f 10) (f 11)
  (target f) P Q K L (f 14) (f 21) (f 23) (f 22) (contractum G f HI) HT
  (ArithmeticUniformSubstitutionReadback.contractum_capacity G f)) as HC.
 assert (BC:derives G (Le (f 23) (f 9))).
 { apply reflects;exact (field_bound G (f 11) (Succ (f 9)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
   [f 14;f 21;f 23;f 22] 2 (and_right _ _ _ (and_right _ _ _ (contractum G f HI)))). }
 pose proof (enlarge_count G (target f) P Q L (f 14) (f 21) (f 23) (f 22) (f 9) BC HC) as HCAPPED.
 pose proof (ArithmeticStandardChainSyntax.original G (target f) (target f) (target f) (target f) P Q K L HT) as MP.
 pose proof (ArithmeticModelCarrier.original_fact G (f 12) (target f) (f 13) P Substitute
  [Zero;f 18;f 15;f 21] (ArithmeticUniformSubstitutionReadback.original_capacity G f)
  (original G f HI) MP (substituted G f HI)) as SUB.
 eapply introduce;[exact BP|apply and_intro;[exact MP|]].
 apply (ArithmeticElementarySubstitutionSquare.construct G (parameters f R P Q K L)
  N H S (f 17) (f 20));[|exact HS|exact HB|exact HU].
 unfold ArithmeticElementarySubstitutionSquareSyntax.inputs.
 apply and_intro;[exact (ArithmeticStandardChainSyntax.original G (source f) (source f) (source f) (source f) R N H S HS)|].
 apply and_intro;[eapply and_left;eapply and_right;exact HB|].
 apply and_intro;[eapply and_left;eapply and_right;exact HU|].
 apply and_intro;[exact HT|apply and_intro;[exact HCAPPED|apply and_intro;[exact SUB|]]].
 apply and_intro;[apply ArithmeticUniformSubstitutionReadback.square_capacity|exact (destination_models G f HI)].
Defined.
Definition after_source G f R N H S (HI:derives G (inputs f))
 (HM:derives G (ArithmeticStandardChainSyntax.common (source f) R N H S)) : derives G (package f).
Proof.
 pose (C:=ArithmeticFiniteSetActions.capacity (Succ (target f))).
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 C G _ HI) as PI;
 unfold ArithmeticQuantifierBlocks.raise in PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 C G _ HM) as PM;
 unfold ArithmeticQuantifierBlocks.raise in PM;rewrite ArithmeticStandardChainSyntax.common_rename,source_rename in PM.
 pose proof (ArithmeticCommonStandardChain.construct G (target f)) as EX.
 unfold ArithmeticCommonStandardChain.package in EX;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold ArithmeticQuantifierBlocks.raise;rewrite package_rename.
 eapply (from_models _ (fun i=>up 4 (f i)) (up 4 R) (up 4 N) (up 4 H) (up 4 S) (Var 3) (Var 2) (Var 1) (Var 0));
 [relax PI|relax PM| |].
 - unfold up;rewrite <- target_rename;apply here.
 - pose proof (ArithmeticClauseAssignments.variable_bound 4 C G 3 ltac:(lia)) as PB.
   unfold C,up,ArithmeticFiniteSetActions.capacity in PB;cbn [rename_term] in PB;rewrite target_rename in PB;apply under;exact PB.
Defined.
Definition construct G f (HI:derives G (inputs f)) : derives G (package f).
Proof.
 pose (C:=ArithmeticFiniteSetActions.capacity (Succ (source f))).
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 C G _ HI) as PI;
 unfold ArithmeticQuantifierBlocks.raise in PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticCommonStandardChain.construct G (source f)) as EX.
 unfold ArithmeticCommonStandardChain.package in EX;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold ArithmeticQuantifierBlocks.raise;rewrite package_rename.
 eapply (after_source _ (fun i=>up 4 (f i)) (Var 3) (Var 2) (Var 1) (Var 0));[relax PI|].
 unfold up;rewrite <- source_rename;apply here.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 28
 (Imp (inputs (fun i=>Var (27-i))) (package (fun i=>Var (27-i)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 28 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticElementarySubstitutionReadback.
Print Assumptions ArithmeticElementarySubstitutionReadback.construct.
Print Assumptions ArithmeticElementarySubstitutionReadback.universal.
