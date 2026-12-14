(** Weaken a whole normalized declaration packet along an actual typed context insertion, keeping the readback scripts and reconstructing the shifted lookup. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceProductGrade.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLambda ArithmeticNormalLookupValues ArithmeticNaturalHeadRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticReadbackScopeSyntax ArithmeticModelCarrier ArithmeticTypedSourcePrefix ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads ArithmeticTypingShiftWitnesses ArithmeticTypingShift ArithmeticTypingShiftTransport ArithmeticInsertionConstructors ArithmeticShiftOutputSyntax ArithmeticLookupConstructors ArithmeticRelativeModelCarrier.
Module ArithmeticTypedSourceWeakening.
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
Import ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.

Import ArithmeticTypedSourcePrefix.ArithmeticTypedSourcePrefix.
Module S:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Definition source F:=HereditaryNormalParameters (S.src_bound F) (S.src_bound F) Zero Zero (S.src_original F) (S.src_aux F) Zero Zero.
Definition target F:=HereditaryNormalParameters (S.out_bound F) (S.out_aux_bound F) Zero Zero (S.out_original F) (S.out_aux F) Zero Zero.
Lemma source_rename F f : rename_parameters f (source F)=source (S.rename_parameters f F). Proof. reflexivity. Qed.
Lemma target_rename F f : rename_parameters f (target F)=target (S.rename_parameters f F). Proof. reflexivity. Qed.
Definition insertion F n D E:=ArithmeticContextInsertionSyntax.insertion (S.insert_table F) (Succ (S.context_bound F)) n D Zero E.
Definition shift F a b:=fact (S.shift_table F) (Succ (S.shift_bound F)) Shift [Zero;a;b].
Definition origin (old:bool) F D U i T:=if old then lookup (source F) D i T else Eq T U.
Definition index (old:bool) i:=if old then Succ i else Zero.
Lemma index_rename old i f : rename_term f (index old i)=index old (rename_term f i). Proof. destruct old;reflexivity. Qed.
Lemma origin_rename old F D U i T f : rename_formula f (origin old F D U i T)=
 origin old (S.rename_parameters f F) (rename_term f D) (rename_term f U) (rename_term f i) (rename_term f T).
Proof. destruct old;unfold origin;[rewrite lookup_rename,source_rename|];reflexivity. Qed.
Definition sorted_body G F n D E A T A' T' d j g v (MF:derives G (S.conditions F))
 (I:derives G (insertion F n D E)) (NA:derives G (nat_value (source F) g v))
 (B:derives G (body (source F) n D A (sort g) T d j))
 (SX:derives G (shift F A A')) (Y:derives G (shift F T T')):
 derives G (body (target F) (Succ n) E A' (sort g) T' d j).
Proof.
 pose proof (raw_typed _ _ _ _ _ _ _ _ _ B) as TA;pose proof (normal_typed _ _ _ _ _ _ _ _ _ B) as TT.
 pose proof (ArithmeticTypingShiftWitnesses.classifier G F n D A g v Zero MF (ArithmeticOrderDeductions.zero _ _) TA NA) as Z.
 unfold body;apply and_intro.
 - eapply and_right;exact (ArithmeticTypingShift.typing_transport G F n D A (sort g) Zero E A' (sort g) MF TA I SX Z).
 - apply and_intro.
   + eapply (ArithmeticTypingShiftTransport.readback_transport _ ArithmeticReadbackScopeSyntax.NormalRead);[exact MF|apply ArithmeticOrderDeductions.zero|exact (raw_read _ _ _ _ _ _ _ _ _ B)|exact SX|exact Y].
   + apply and_intro.
     * eapply and_right;exact (ArithmeticTypingShift.typing_transport G F n D T (sort g) Zero E T' (sort g) MF TT I Y Z).
     * apply and_intro.
       -- eapply ArithmeticTypingShiftHeads.normal_preserved;[exact MF|apply ArithmeticOrderDeductions.zero|exact (normal_value _ _ _ _ _ _ _ _ _ B)|exact Y].
       -- eapply (ArithmeticTypingShiftTransport.readback_transport _ ArithmeticReadbackScopeSyntax.NormalRead);[exact MF|apply ArithmeticOrderDeductions.zero|exact (self_read _ _ _ _ _ _ _ _ _ B)|exact Y|exact Y].
Defined.
Definition context_insertion G F n D A U d j g v (MF:derives G (S.conditions F))
 (N:derives G (nat_value (source F) g v)) (B:derives G (body (source F) n D A (sort g) U d j))
 (Q:derives G (Le (query Wf [Succ n;ext D U]) (S.out_aux_bound F))):
 derives G (And (insertion F n D (ext D U)) (wf (target F) (Succ n) (ext D U))).
Proof.
 pose proof (normal_typed _ _ _ _ _ _ _ _ _ B) as T.
 assert (WF:derives G (wf (target F) (Succ n) (ext D U))).
 { eapply ArithmeticTypingLocalConstructors.wf_extension;[exact (S.target_auxiliary _ _ MF)|exact (S.target_original _ _ MF)|
   exact (ArithmeticTypingShiftCarrier.auxiliary_fact _ _ Typing _ MF T)|
   eapply (ArithmeticTypingShiftCarrier.auxiliary_fact _ _ Normal _ MF);exact (normal_value _ _ _ _ _ _ _ _ _ B)|
   exact (ArithmeticTypingShiftCarrier.old_fact _ _ Natural _ MF N)|exact Q]. }
 apply and_intro;[|exact WF]. eapply and_left;apply (ArithmeticInsertionConstructors.base _ (ArithmeticTypingShiftModels.insertion_parameters F));
 [exact (ArithmeticTypingShiftModels.insertion_conditions _ _ MF)|exact (ArithmeticTypingShiftCarrier.typed_context _ _ _ _ _ _ MF T)|
 exact (ArithmeticTypingShiftCarrier.typed_subject _ _ _ _ _ _ MF T)|exact WF].
Defined.
Definition destination_lookup G old F D U i T T' (MF:derives G (S.conditions F))
 (O:derives G (origin old F D U i T)) (CD:derives G (fact (S.out_original F) (Succ (S.out_bound F)) Code [D]))
 (CU:derives G (fact (S.out_original F) (Succ (S.out_bound F)) Code [U]))
 (Y:derives G (shift F T T'))
 (Q:derives G (Le (invoke Lookup [ext D U;index old i;S.shift_bound F]) (S.out_bound F))):
 derives G (lookup (target F) (ext D U) (index old i) T').
Proof.
 pose proof (ArithmeticTypingShiftCarrier.shifted_fact _ _ Shift _ MF Y) as HS.
 assert (HQ:derives G (Le (invoke Lookup [ext D U;index old i;T']) (S.out_bound F))).
 { eapply transitive;[|exact Q]. repeat first [apply reflexive|solve [apply reflects;exact (field_bound _ _ _ _ _ 2 Y)]|apply pair_monotone]. }
 destruct old.
 - eapply ArithmeticLookupConstructors.successor;[exact (S.target_original _ _ MF)|exact CU|exact (ArithmeticTypingShiftCarrier.old_fact _ _ Lookup _ MF O)|exact HS|exact HQ].
 - eapply ArithmeticLookupConstructors.zero;[exact (S.target_original _ _ MF)|exact CD| |exact HQ].
   eapply ArithmeticFactTransport.transport;[|exact HS]. split;[apply eq_reflexivity|split;[exact O|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition select_shifted G old F n D U i A A' T d j g v (MF:derives G (S.conditions F))
 (I:derives G (insertion F n D (ext D U))) (N:derives G (nat_value (source F) g v))
 (B:derives G (body (source F) n D A (sort g) T d j)) (SX:derives G (shift F A A'))
 (O:derives G (origin old F D U i T))
 (CD:derives G (fact (S.out_original F) (Succ (S.out_bound F)) Code [D]))
 (CU:derives G (fact (S.out_original F) (Succ (S.out_bound F)) Code [U]))
 (Q:derives G (Le (invoke Lookup [ext D U;index old i;S.shift_bound F]) (S.out_bound F))):
 derives G (selected (target F) (Succ n) (ext D U) (index old i) A').
Proof.
 pose proof (ArithmeticTypingShiftCarrier.subject_shift G F n D T (sort g) Zero MF (ArithmeticOrderDeductions.zero _ _) (normal_typed _ _ _ _ _ _ _ _ _ B)) as EY.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite S.conditions_rename in PMF;cbn [map rename_term] in PMF;try rewrite binary_rename,index_rename in PMF.
 pose proof (renaming _ _ Datatypes.S I) as PI;unfold insertion,ext in PI;rewrite ArithmeticContextInsertionSyntax.insertion_rename,binary_rename in PI;cbn [map rename_term] in PI;try rewrite binary_rename,index_rename in PI.
 pose proof (renaming _ _ Datatypes.S N) as PN;unfold nat_value in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN;try rewrite binary_rename,index_rename in PN.
 pose proof (renaming _ _ Datatypes.S B) as PB;unfold sort in PB;rewrite body_rename,source_rename,ArithmeticArgumentPruning.unary_rename in PB;cbn [map rename_term] in PB;try rewrite binary_rename,index_rename in PB.
 pose proof (renaming _ _ Datatypes.S SX) as PX;unfold shift in PX;rewrite fact_rename in PX;cbn [map rename_term] in PX;try rewrite binary_rename,index_rename in PX.
 pose proof (renaming _ _ Datatypes.S O) as PO;rewrite origin_rename in PO;cbn [map rename_term] in PO;try rewrite binary_rename,index_rename in PO.
 pose proof (renaming _ _ Datatypes.S CD) as PCD;rewrite fact_rename in PCD;cbn [map rename_term] in PCD;try rewrite binary_rename,index_rename in PCD.
 pose proof (renaming _ _ Datatypes.S CU) as PCU;rewrite fact_rename in PCU;cbn [map rename_term] in PCU;try rewrite binary_rename,index_rename in PCU.
 pose proof (renaming _ _ Datatypes.S Q) as PQ;unfold ext in PQ;cbn [rename_formula] in PQ;rewrite invoke_rename in PQ;cbn [map rename_term] in PQ;try rewrite binary_rename,index_rename in PQ.

 eapply ex_elim;[exact EY|]. unfold shift_formula;rewrite selected_rename,target_rename,index_rename;unfold ext;rewrite binary_rename;cbn [rename_term].
 eapply (ArithmeticTypedSourcePrefix.introduce _ _ _ _ _ _ (Var 0) (shift_term d) (shift_term j) (shift_term g) (shift_term v)).
 - eapply destination_lookup;[relax PMF|relax PO|relax PCD|relax PCU|eapply and_right;eapply and_right;apply here|relax PQ].
 - eapply (ArithmeticTypingShiftCarrier.old_fact _ _ Natural);[relax PMF|relax PN].
 - eapply sorted_body;[relax PMF|relax PI|relax PN|relax PB|relax PX|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticTypedSourceWeakening.
Print Assumptions ArithmeticTypedSourceWeakening.context_insertion.
Print Assumptions ArithmeticTypedSourceWeakening.select_shifted.
