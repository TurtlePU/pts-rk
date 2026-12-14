From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSuccessorDeductions ArithmeticArgumentPruning ArithmeticAuxiliaryTypingConstructors
 ArithmeticOffsetContextData ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetHeads
 ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetSyntax ArithmeticTypingOffsetInvariant ArithmeticOperationLeaves ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftIndexSyntax ArithmeticOffsetShiftCoherenceOperations ArithmeticIndexOffset ArithmeticIndexOffsetBinder ArithmeticAdditionOrder.
Module ArithmeticTypingOffsetLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier.ArithmeticTypingOffsetCarrier
 ArithmeticTypingOffsetHeads.ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations.ArithmeticTypingOffsetOperations
 ArithmeticTypingOffsetTransport.ArithmeticTypingOffsetTransport ArithmeticTypingOffsetSyntax.ArithmeticTypingOffsetSyntax
 ArithmeticTypingOffsetInvariant.ArithmeticTypingOffsetInvariant.

Definition values_bound G X n D t A u B (HE:derives G (Eq t u)) (HF:derives G (Eq A B))
  (HB:derives G (Le (query Typing [n;D;t;A]) X)) :
  derives G (Le (query Typing [n;D;u;B]) X).
Proof.
  eapply left_equality;[apply call_equal|exact HB].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|split;[exact HF|exact tt]]]].
Defined.
Definition values_transport G T X n D t A u B (HE:derives G (Eq t u)) (HF:derives G (Eq A B))
  (HB:derives G (fact T (Succ X) (slot Typing) [n;D;u;B])) :
  derives G (fact T (Succ X) (slot Typing) [n;D;t;A]).
Proof.
  eapply transport;[|exact HB].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HE|split;[apply symmetry;exact HF|exact tt]]]].
Defined.
Definition sort_values G P n D a v k E u B (HM:derives G (conditions P))
  (HP:derives G (wf_result P n D))
  (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [n;D]))
  (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v]))
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;unary TSort a;u]))
  (HT:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;unary TSort (nc 0);B])) :
  derives G (And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Add n (amount P);E])
    (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [Add n (amount P);E;u;B])).
Proof.
  pose proof (use_wf G P n D k E HP HI) as HW.
  pose proof (ArithmeticOffsetShiftCoherenceOperations.sort_value G _ _ _ _ k (amount P) a u (offset_model G P HM) HS) as EU.
  pose proof (ArithmeticOffsetShiftCoherenceOperations.sort_value G _ _ _ _ k (amount P) (nc 0) B (offset_model G P HM) HT) as EB.
  pose proof (typing_head G P n D k E _ _ u B HM HI (wf_scope G P n D HM HD) HS HT) as HB.
  apply and_intro;[exact HW|].
  eapply values_transport;[exact EU|exact EB|].
  eapply ArithmeticAuxiliaryTypingConstructors.sort;[exact (target_auxiliary G P HM)|exact (original_auxiliary_capacity G P HM)|
    exact HW|exact (old_fact G P Natural _ HM HN)|exact (values_bound G _ (Add n (amount P)) E u B _ _ EU EB HB)].
Defined.
Definition variable_values G P n D a i A k E u B b j (HM:derives G (conditions P))
  (HP:derives G (wf_result P n D))
  (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [n;D]))
  (HL:derives G (fact (src_original P) (Succ (src_bound P)) Lookup [D;i;A]))
  (HG:derives G (Le (Succ i) n))
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;unary TVar a;u]))
  (HT:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;A;B]))
  (HU:derives G (Eq u (unary TVar b)))
  (HN:derives G (fact (ArithmeticOffsetSubstitutionSetup.offset_syntax (substitutions P)) (Succ (offset_bound P)) Natural [b;j]))
  (HJ:derives G (ArithmeticIndexOffset.offset k (amount P) i j)) :
  derives G (And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Add n (amount P);E])
    (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [Add n (amount P);E;u;B])).
Proof.
  pose proof (use_wf G P n D k E HP HI) as HW.
  pose proof (wf_scope G P n D HM HD) as HC.
  pose proof (typing_head G P n D k E _ _ u B HM HI HC HS HT) as HB.
  apply and_intro;[exact HW|].
  eapply values_transport;[exact HU|apply eq_reflexivity|].
  eapply ArithmeticAuxiliaryTypingConstructors.variable.
  - exact (target_auxiliary G P HM).
  - exact (original_auxiliary_capacity G P HM).
  - exact HW.
  - exact (offset_syntax_fact G P Natural _ HM HN).
  - exact (lookup_transport G P n D k E i A B j HM HI HL HT HJ).
  - eapply transitive;[apply successor_monotone;exact (ArithmeticIndexOffsetBinder.output_bound G k (amount P) i j HJ)|].
    eapply left_equality;[apply left_successor|apply ArithmeticAdditionOrder.monotone;[exact HG|apply reflexive]].
  - exact (values_bound G _ (Add n (amount P)) E u B _ B HU (eq_reflexivity G B) HB).
Defined.
Definition variable G P n D a i A k E u B (HM:derives G (conditions P))
  (HP:derives G (wf_result P n D))
  (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [n;D]))
  (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;i]))
  (HL:derives G (fact (src_original P) (Succ (src_bound P)) Lookup [D;i;A]))
  (HG:derives G (Le (Succ i) n))
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;unary TVar a;u]))
  (HT:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;A;B])) :
  derives G (And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Add n (amount P);E])
    (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [Add n (amount P);E;u;B])).
Proof.
  pose proof (ArithmeticOffsetShiftIndexView.variable_view G _ _ _ k (amount P) a i u (offset_original G P HM) (offset_model G P HM) (old_offset_fact G P Natural _ HM HN) HS) as HV.
  pose proof (push 2 (offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 2 (offset_bound P) G _ HP) as PP;unfold raise in PP;rewrite wf_result_rename in PP.
  pose proof (push 2 (offset_bound P) G _ HD) as PD;unfold raise in PD;rewrite fact_rename in PD;cbn [map] in PD.
  pose proof (push 2 (offset_bound P) G _ HL) as PL;unfold raise in PL;rewrite fact_rename in PL;cbn [map] in PL.
  pose proof (push 2 (offset_bound P) G _ HG) as PG.
  pose proof (push 2 (offset_bound P) G _ HI) as PI;unfold raise in PI;rewrite ArithmeticOffsetContextData.insertion_rename in PI.
  pose proof (push 2 (offset_bound P) G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map] in PS;rewrite unary_rename in PS.
  pose proof (push 2 (offset_bound P) G _ HT) as PT;unfold raise in PT;rewrite fact_rename in PT;cbn [map] in PT.
  unfold ArithmeticOffsetShiftIndexSyntax.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term].
  eapply (variable_values _ (up_parameters 2 P));[apply under;exact PM|apply under;exact PP|apply under;exact PD|
    apply under;exact PL|apply under;exact PG|apply under;exact PI|apply under;exact PS|apply under;exact PT|
    eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticTypingOffsetLeaves.
Print Assumptions ArithmeticTypingOffsetLeaves.sort_values.
Print Assumptions ArithmeticTypingOffsetLeaves.variable.
