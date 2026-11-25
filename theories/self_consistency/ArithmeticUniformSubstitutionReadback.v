(** Substitution/readback compatibility from three actual ReadN facts
    and the input original substitution. Construct both common model chains,
    scopes, capacities and the reordered Substitute/ReadN endpoint internally.
    Supplied tower segments and their forward reserves remain explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticNormalCarrier ArithmeticReadbackNormalTransport
 ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStandardChainSyntax ArithmeticStandardChainTransport
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardModelSyntax ArithmeticReadbackStandardModels
 ArithmeticReadbackStandardOutput ArithmeticReadbackStandardSyntax ArithmeticReadbackCostProgram.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCommonChain
 ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFixedTowerReserve
 ArithmeticForwardReservoir ArithmeticForwardTransitionBounds ArithmeticTowerSyntax ArithmeticTowerRowSyntax
 ArithmeticHistoryStandardBounds ArithmeticHistoryStandardStart ArithmeticForwardState ArithmeticForwardIterationSyntax
 ArithmeticConstructedForwardReadback ArithmeticConstructedStandardReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackForwardAdapter
 ArithmeticReadbackSubstitutionTransport ArithmeticConstructedSubstitutionSyntax
 ArithmeticCountedModelBounds ArithmeticModelTelescope ArithmeticModelCarrier ArithmeticStandardSubstitutionBudget
 ArithmeticSubstitutionFunctionality ArithmeticSubstitutionScope ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionReadbackSquare
 ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionModelSyntax ArithmeticCallEnvelope
 ArithmeticPairEnvelope ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionSquareCapacity
 ArithmeticCommonStandardChain ArithmeticFiniteSetActions ArithmeticClauseAssignments ArithmeticHornModelSubstitution.
From Stdlib Require Import Lia.
Module ArithmeticUniformSubstitutionReadback.



Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Lemma readback_limit_rename B V rho : rename_term rho (ArithmeticReadbackCommonChain.limit B V)=ArithmeticReadbackCommonChain.limit (rename_term rho B) (rename_term rho V).
Proof. unfold ArithmeticReadbackCommonChain.limit;rewrite ArithmeticStandardChainSyntax.carrier_rename;
 cbn [rename_term];rewrite ArithmeticNormalCarrier.limit_rename,ArithmeticCallSyntax.invoke_rename,!ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Lemma readback_limit_subst B V rho : subst_term rho (ArithmeticReadbackCommonChain.limit B V)=ArithmeticReadbackCommonChain.limit (subst_term rho B) (subst_term rho V).
Proof. unfold ArithmeticReadbackCommonChain.limit;rewrite ArithmeticStandardChainSyntax.carrier_subst;
 cbn [subst_term];rewrite ArithmeticNormalCarrier.limit_subst,ArithmeticCallSyntax.invoke_subst,!ArithmeticStandardBounds.limit_subst;reflexivity. Qed.
Definition readback_capacity G B V Z (HL:derives G (Le (ArithmeticReadbackCommonChain.limit B V) Z)) :
 derives G (ArithmeticReadbackCommonChain.capacities B V Z).
Proof.
 pose proof (ArithmeticReadbackCommonChain.capacity G B V) as HC.
 pose proof (and_left _ _ _ HC) as HS.
 apply and_intro.
 - apply and_intro;[eapply transitive;[eapply and_left;exact HS|exact HL]|].
   apply and_intro;[eapply transitive;[eapply and_left;eapply and_right;exact HS|exact HL]|].
   apply and_intro;eapply transitive;[|exact HL| |exact HL].
   + eapply and_left;eapply and_right;eapply and_right;exact HS.
   + eapply and_right;eapply and_right;eapply and_right;exact HS.
 - apply and_intro;eapply transitive;[|exact HL| |exact HL].
   + eapply and_left;eapply and_right;exact HC.
   + eapply and_right;eapply and_right;exact HC.
Defined.
(** Body B,V,R,T; argument B,V,R,T; contractum B,V,R,T; original
    substitution B,R; n,t,v,body certificate,u,z,argument certificate,x,y,
    contractum certificate; two supplied tower segments and reserve indices. *)
Definition source (f:nat->term):=Add (ArithmeticReadbackCommonChain.limit (f 0) (f 1))
 (ArithmeticReadbackCommonChain.limit (f 4) (f 5)).
Definition target (f:nat->term):=Add (ArithmeticSubstitutionSquareCapacity.limit (source f))
 (Add (ArithmeticReadbackCommonChain.limit (f 8) (f 9)) (f 12)).
Lemma source_rename f rho : rename_term rho (source f)=source (fun i=>rename_term rho (f i)).
Proof. unfold source;cbn [rename_term];rewrite !readback_limit_rename;reflexivity. Qed.
Lemma source_subst f rho : subst_term rho (source f)=source (fun i=>subst_term rho (f i)).
Proof. unfold source;cbn [subst_term];rewrite !readback_limit_subst;reflexivity. Qed.
Lemma target_rename f rho : rename_term rho (target f)=target (fun i=>rename_term rho (f i)).
Proof. unfold target;cbn [rename_term];rewrite ArithmeticSubstitutionSquareCapacity.limit_rename,
 source_rename,readback_limit_rename;reflexivity. Qed.
Lemma target_subst f rho : subst_term rho (target f)=target (fun i=>subst_term rho (f i)).
Proof. unfold target;cbn [subst_term];rewrite ArithmeticSubstitutionSquareCapacity.limit_subst,
 source_subst,readback_limit_subst;reflexivity. Qed.
Definition body_capacity G f : derives G (ArithmeticReadbackCommonChain.capacities (f 0) (f 1) (source f)).
Proof. apply readback_capacity,ArithmeticAdditionCancellation.extend_right. Defined.
Definition argument_capacity G f : derives G (ArithmeticReadbackCommonChain.capacities (f 4) (f 5) (source f)).
Proof. apply readback_capacity,ArithmeticDigitBounds.extend_left. Defined.
Definition contractum_capacity G f : derives G (ArithmeticReadbackCommonChain.capacities (f 8) (f 9) (target f)).
Proof. apply readback_capacity;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition square_capacity G f : derives G (ArithmeticSubstitutionReadbackSquare.capacities (source f) (target f)).
Proof. apply ArithmeticSubstitutionSquareCapacity.from_bound,ArithmeticAdditionCancellation.extend_right. Defined.
Definition original_capacity G f : derives G (Le (f 12) (target f)).
Proof. eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition inputs (f:nat->term):=And (ArithmeticReadbackCommonChain.input (f 0) (f 1) (f 2) (f 3) (Succ (f 14)) (f 15) (f 17) (f 16)) (And (ArithmeticReadbackCommonChain.input (f 4) (f 5) (f 6) (f 7) (f 14) (f 18) (f 20) (f 19)) (And (ArithmeticReadbackCommonChain.input (f 8) (f 9) (f 10) (f 11) (f 14) (f 21) (f 23) (f 22)) (And (model (f 12) (f 13) (Succ (f 12))) (And (fact (f 13) (Succ (f 12)) Substitute [Zero;f 18;f 15;f 21]) (And (ArithmeticTowerSyntax.segment (f 24) (f 25) (f 26) (f 27)) (And (ArithmeticTowerSyntax.segment (f 30) (f 31) (f 32) (f 33)) (And (ArithmeticForwardReservoir.reservoir (f 24) (f 25) (f 26) (f 27) (target f) (f 28) (f 29) (f 23)) (ArithmeticFixedTowerReserve.reservoir ArithmeticHistoryStandardBounds.fixed_height (f 30) (f 31) (f 32) (f 33) (ArithmeticHistoryStandardStart.start (f 25)) (f 34) (f 35) (f 23))))))))).
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun i=>rename_term rho (f i)).
Proof. unfold inputs;cbn [rename_formula];rewrite !ArithmeticReadbackCommonChain.input_rename,
 model_rename,fact_rename,!ArithmeticTowerRowSyntax.segment_rename,
 ArithmeticForwardReservoir.reservoir_rename,ArithmeticFixedTowerReserve.reservoir_rename,
 ArithmeticHistoryStandardStart.start_rename,target_rename;reflexivity. Qed.
Definition storage f:=ArithmeticFiniteSetActions.capacity (Succ (target f)).
Lemma storage_rename f rho : rename_term rho (storage f)=storage (fun i=>rename_term rho (f i)).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite target_rename;reflexivity. Qed.
Definition point (f:nat->term) P:=And (model (target f) P (Succ (target f)))
 (ArithmeticSubstitutionReadbackSquare.output (source f) (target f) P (f 31) (f 14) (f 16) (f 19) (f 22)).
Definition package (f:nat->term):=BEx (storage f)
 (point (fun i=>shift_term (f i)) (Var 0)).
Lemma point_rename f P rho : rename_formula rho (point f P)=point (fun i=>rename_term rho (f i)) (rename_term rho P).
Proof. unfold point;cbn [rename_formula];rewrite model_rename,ArithmeticSubstitutionReadbackSquare.output_rename;
 cbn [rename_term];rewrite !source_rename,!target_rename;reflexivity. Qed.
Lemma point_subst f P rho : subst_formula rho (point f P)=point (fun i=>subst_term rho (f i)) (subst_term rho P).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticSubstitutionReadbackSquare.output_subst;
 cbn [subst_term];rewrite !source_subst,!target_subst;reflexivity. Qed.
Lemma point_inst f P : inst P (point (fun i=>shift_term (f i)) (Var 0))=point f P.
Proof. unfold inst;rewrite point_subst;cbn [subst_term replace_zero];
 unfold point,target,source;cbn beta;rewrite !instantiate_shift_term;reflexivity. Qed.
Lemma package_rename f rho : rename_formula rho (package f)=package (fun i=>rename_term rho (f i)).
Proof. unfold package,BEx;cbn [rename_formula];rewrite point_rename,rename_shift,storage_rename;
 unfold point,target,source;cbn beta;rewrite !rename_shift;reflexivity. Qed.
Definition body G f (HI:derives G (inputs f)) : derives G (ArithmeticReadbackCommonChain.input (f 0) (f 1) (f 2) (f 3) (Succ (f 14)) (f 15) (f 17) (f 16)).
Proof. do 0 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition argument G f (HI:derives G (inputs f)) : derives G (ArithmeticReadbackCommonChain.input (f 4) (f 5) (f 6) (f 7) (f 14) (f 18) (f 20) (f 19)).
Proof. do 1 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition contractum G f (HI:derives G (inputs f)) : derives G (ArithmeticReadbackCommonChain.input (f 8) (f 9) (f 10) (f 11) (f 14) (f 21) (f 23) (f 22)).
Proof. do 2 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition original G f (HI:derives G (inputs f)) : derives G (model (f 12) (f 13) (Succ (f 12))).
Proof. do 3 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition substituted G f (HI:derives G (inputs f)) : derives G (fact (f 13) (Succ (f 12)) Substitute [Zero;f 18;f 15;f 21]).
Proof. do 4 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition forward_segment G f (HI:derives G (inputs f)) : derives G (ArithmeticTowerSyntax.segment (f 24) (f 25) (f 26) (f 27)).
Proof. do 5 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition history_segment G f (HI:derives G (inputs f)) : derives G (ArithmeticTowerSyntax.segment (f 30) (f 31) (f 32) (f 33)).
Proof. do 6 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition forward_reserve G f (HI:derives G (inputs f)) : derives G (ArithmeticForwardReservoir.reservoir (f 24) (f 25) (f 26) (f 27) (target f) (f 28) (f 29) (f 23)).
Proof. do 7 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition history_reserve G f (HI:derives G (inputs f)) : derives G (ArithmeticFixedTowerReserve.reservoir ArithmeticHistoryStandardBounds.fixed_height (f 30) (f 31) (f 32) (f 33) (ArithmeticHistoryStandardStart.start (f 25)) (f 34) (f 35) (f 23)).
Proof. do 8 apply and_right in HI;exact HI. Defined.
Definition introduce G f P
 (BP:derives G (Le P (ArithmeticFiniteSetActions.capacity (Succ (target f)))))
 (HP:derives G (point f P)) : derives G (package f).
Proof. apply (ex_intro _ _ P).
 change (derives G (And (Le P (subst_term (replace_zero P) (shift_term (storage f))))
 (inst P (point (fun i=>shift_term (f i)) (Var 0))))).
 rewrite instantiate_shift_term,point_inst;apply and_intro;assumption. Defined.
Definition from_models G f R N H S P Q K L
 (HI:derives G (inputs f))
 (HS:derives G (ArithmeticStandardChainSyntax.common (source f) R N H S))
 (HT:derives G (ArithmeticStandardChainSyntax.common (target f) P Q K L))
 (BP:derives G (Le P (ArithmeticFiniteSetActions.capacity (Succ (target f))))) : derives G (package f).
Proof.
 pose proof (ArithmeticReadbackCommonChain.export G (f 0) (f 1) (f 2) (f 3)
  (source f) R N H S (Succ (f 14)) (f 15) (f 17) (f 16) (body G f HI) HS (body_capacity G f)) as HB.
 pose proof (ArithmeticReadbackCommonChain.export G (f 4) (f 5) (f 6) (f 7)
  (source f) R N H S (f 14) (f 18) (f 20) (f 19) (argument G f HI) HS (argument_capacity G f)) as HU.
 pose proof (ArithmeticReadbackCommonChain.export G (f 8) (f 9) (f 10) (f 11)
  (target f) P Q K L (f 14) (f 21) (f 23) (f 22) (contractum G f HI) HT (contractum_capacity G f)) as HC.
 pose proof (ArithmeticStandardChainSyntax.original G (target f) (target f) (target f) (target f) P Q K L HT) as MP.
 pose proof (ArithmeticModelCarrier.original_fact G (f 12) (target f) (f 13) P Substitute
  [Zero;f 18;f 15;f 21] (original_capacity G f) (original G f HI) MP (substituted G f HI)) as SUB.
 eapply introduce;[exact BP|apply and_intro;[exact MP|]].
 apply (ArithmeticSubstitutionReadbackSquare.construct G (source f) R (target f) P Q K L
  (f 14) (f 15) (f 16) (f 18) (f 19) (f 21) (f 23) (f 22)
  (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) (f 32) (f 33) (f 34) (f 35)
  N H S (f 17) (f 20));[|exact HS|exact HB|exact HU].
 apply and_intro;[exact (ArithmeticStandardChainSyntax.original G (source f) (source f) (source f) (source f) R N H S HS)|].
 apply and_intro;[eapply and_left;eapply and_right;exact HB|].
 apply and_intro;[eapply and_left;eapply and_right;exact HU|].
 apply and_intro;[exact HT|apply and_intro;[exact HC|apply and_intro;[exact SUB|]]].
 apply and_intro;[apply square_capacity|].
 apply and_intro;[exact (forward_segment G f HI)|apply and_intro;[exact (history_segment G f HI)|]].
 apply and_intro;[exact (forward_reserve G f HI)|exact (history_reserve G f HI)].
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
Definition sentence:=ArithmeticQuantifierBlocks.alls 36
 (Imp (inputs (fun i=>Var (35-i))) (package (fun i=>Var (35-i)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 36 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticUniformSubstitutionReadback.
Print Assumptions ArithmeticUniformSubstitutionReadback.construct.
Print Assumptions ArithmeticUniformSubstitutionReadback.universal.
