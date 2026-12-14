(** Sort and variable preservation use actual Shift output views, original
    numerical witnesses and the proved context-insertion Lookup theorem. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticFactTransport ArithmeticBinaryConstructors
  ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads
  ArithmeticTypingShiftOperations ArithmeticTypingShiftTransport ArithmeticTypingShiftSyntax ArithmeticTypingShiftInvariant
  ArithmeticAuxiliaryTypingConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticSuccessorDeductions ArithmeticOperationLeaves ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax
  ArithmeticIndexBump ArithmeticIndexBumpTotality.
Module ArithmeticTypingShiftLeaves.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftModels.ArithmeticTypingShiftModels
  ArithmeticTypingShiftCarrier.ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads.ArithmeticTypingShiftHeads
  ArithmeticTypingShiftOperations.ArithmeticTypingShiftOperations ArithmeticTypingShiftTransport.ArithmeticTypingShiftTransport
  ArithmeticTypingShiftSyntax.ArithmeticTypingShiftSyntax ArithmeticTypingShiftInvariant.ArithmeticTypingShiftInvariant.
Import ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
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
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;unary TSort a;u]))
  (HT:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;unary TSort (nc 0);B])) :
  derives G (And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Succ n;E])
    (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [Succ n;E;u;B])).
Proof.
  pose proof (use_wf G P n D k E HP HI) as HW.
  pose proof (ArithmeticOperationLeaves.shift_sort_value G _ _ _ k a u (shift_original G P HM) HS) as EU.
  pose proof (ArithmeticOperationLeaves.shift_sort_value G _ _ _ k (nc 0) B (shift_original G P HM) HT) as EB.
  pose proof (typing_head G P n D k E _ _ u B HM HI (wf_scope G P n D HM HD) HS HT) as HB.
  apply and_intro;[exact HW|].
  eapply values_transport;[exact EU|exact EB|].
  eapply ArithmeticAuxiliaryTypingConstructors.sort;[exact (target_auxiliary G P HM)|exact (external_capacity G P HM)|
    exact HW|exact (old_fact G P Natural _ HM HN)|exact (values_bound G _ (Succ n) E u B _ _ EU EB HB)].
Defined.
Definition variable_values G P n D a i A k E u B b j (HM:derives G (conditions P))
  (HP:derives G (wf_result P n D))
  (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [n;D]))
  (HL:derives G (fact (src_original P) (Succ (src_bound P)) Lookup [D;i;A]))
  (HG:derives G (Le (Succ i) n))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;unary TVar a;u]))
  (HT:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B]))
  (HU:derives G (Eq u (unary TVar b)))
  (HN:derives G (fact (shift_table P) (Succ (shift_bound P)) Natural [b;j]))
  (HJ:derives G (ArithmeticIndexBump.bump k i j)) :
  derives G (And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Succ n;E])
    (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [Succ n;E;u;B])).
Proof.
  pose proof (use_wf G P n D k E HP HI) as HW.
  pose proof (wf_scope G P n D HM HD) as HC.
  pose proof (typing_head G P n D k E _ _ u B HM HI HC HS HT) as HB.
  apply and_intro;[exact HW|].
  eapply values_transport;[exact HU|apply eq_reflexivity|].
  eapply ArithmeticAuxiliaryTypingConstructors.variable.
  - exact (target_auxiliary G P HM).
  - exact (external_capacity G P HM).
  - exact HW.
  - exact (shifted_fact G P Natural _ HM HN).
  - exact (lookup_transport G P n D k E i A B j HM HI HC HL HT HJ).
  - apply successor_monotone;eapply transitive;[exact (ArithmeticIndexBumpTotality.upper G k i j HJ)|exact HG].
  - exact (values_bound G _ (Succ n) E u B _ B HU (eq_reflexivity G B) HB).
Defined.
Definition variable G P n D a i A k E u B (HM:derives G (conditions P))
  (HP:derives G (wf_result P n D))
  (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [n;D]))
  (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;i]))
  (HL:derives G (fact (src_original P) (Succ (src_bound P)) Lookup [D;i;A]))
  (HG:derives G (Le (Succ i) n))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;unary TVar a;u]))
  (HT:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B])) :
  derives G (And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Succ n;E])
    (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [Succ n;E;u;B])).
Proof.
  pose proof (ArithmeticShiftIndexView.variable_view G _ _ k a i u (shift_original G P HM) (old_shift_fact G P Natural _ HM HN) HS) as HV.
  pose proof (push 2 (shift_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 2 (shift_bound P) G _ HP) as PP;unfold raise in PP;rewrite wf_result_rename in PP.
  pose proof (push 2 (shift_bound P) G _ HD) as PD;unfold raise in PD;rewrite fact_rename in PD;cbn [map] in PD.
  pose proof (push 2 (shift_bound P) G _ HL) as PL;unfold raise in PL;rewrite fact_rename in PL;cbn [map] in PL.
  pose proof (push 2 (shift_bound P) G _ HG) as PG.
  pose proof (push 2 (shift_bound P) G _ HI) as PI;unfold raise in PI;rewrite ArithmeticContextInsertionSyntax.insertion_rename in PI.
  pose proof (push 2 (shift_bound P) G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map] in PS;rewrite unary_rename in PS.
  pose proof (push 2 (shift_bound P) G _ HT) as PT;unfold raise in PT;rewrite fact_rename in PT;cbn [map] in PT.
  unfold ArithmeticShiftIndexViewSyntax.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term].
  eapply (variable_values _ (up_parameters 2 P));[apply under;exact PM|apply under;exact PP|apply under;exact PD|
    apply under;exact PL|apply under;exact PG|apply under;exact PI|apply under;exact PS|apply under;exact PT|
    eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticTypingShiftLeaves.
Print Assumptions ArithmeticTypingShiftLeaves.sort_values.
Print Assumptions ArithmeticTypingShiftLeaves.variable.
