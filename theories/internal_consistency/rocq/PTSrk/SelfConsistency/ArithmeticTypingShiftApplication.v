(** Application insertion constructs all hidden function-type, normalized
    operand and substitution-result witnesses in fixed carriers. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticOperationLeaves ArithmeticShiftNodeView
  ArithmeticReadbackScopeSyntax ArithmeticTypingShiftWitnesses ArithmeticTypingShiftWitnessView ArithmeticTypingShiftResults.
Module ArithmeticTypingShiftApplication.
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
Import ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax
  ArithmeticTypingShiftWitnesses.ArithmeticTypingShiftWitnesses ArithmeticTypingShiftResults.ArithmeticTypingShiftResults.
Definition application_values G P Q n D f u A B C du U a av b bv dc s k E f' u' A' B' U' s' C'
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;f;binary TPi A B]))
  (Hu:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;u;A]))
  (HU:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;U;A]))
  (HA:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HB:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HC:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;C;unary TSort b]))
  (HN:derives G (fact Q (Succ (src_bound P)) (slot Normal) [n;C]))
  (HRu:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;u;du;U]))
  (HRs:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;s;dc;C]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HSub:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;U;B;s]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (Sf:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;f;f']))
  (Su:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;u']))
  (SA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;A']))
  (SB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;B;B']))
  (SP:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary TPi A B;binary TPi A' B']))
  (SU:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;U;U']))
  (SS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;s;s']))
  (SC:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;C;C']))
  (HW:derives G (Le (query Typing [Succ n;E;binary TApp f' u';C']) (out_aux_bound P))) :
  derives G (result P (Succ n) E (binary TApp f' u') C').
Proof.
  pose proof (original_fact G P Q Typing _ HR HA) as OA.
  pose proof (original_fact G P Q Typing _ HR HB) as OB.
  pose proof (original_fact G P Q Typing _ HR HC) as OC.
  pose proof (original_fact G P Q Typing _ HR HU) as OU.
  pose proof (original_fact G P Q Normal _ HR HN) as ON.
  pose proof (original_fact G P Q ReadN _ HR HRu) as ORu.
  pose proof (original_fact G P Q ReadN _ HR HRs) as ORs.
  pose proof (cutoff G P n D k E HM HI) as HK.
  pose proof (classifier G P n D A a av k HM HK OA HNa) as Sa.
  pose proof (classifier G P (Succ n) (binary GExtend D A) B b bv (Succ k)
    HM (successor_monotone _ _ _ HK) OB HNb) as Sb.
  pose proof (classifier G P n D C b bv k HM HK OC HNb) as Sc.
  pose proof (lift_insertion G P n D k E A A' HM HI
    (typed_context G P (Succ n) (binary GExtend D A) B (unary TSort b) HM OB) SA) as IL.
  pose proof (use_child G P Q n D f (binary TPi A B) k E f' (binary TPi A' B') HM HR HF HI Sf SP) as PF.
  pose proof (use_child G P Q n D u A k E u' A' HM HR Hu HI Su SA) as Pu.
  pose proof (use_child G P Q n D U A k E U' A' HM HR HU HI SU SA) as PU.
  pose proof (use_child G P Q n D A (unary TSort a) k E A' (unary TSort a) HM HR HA HI SA Sa) as PA.
  pose proof (use_child G P Q (Succ n) (binary GExtend D A) B (unary TSort b)
    (Succ k) (binary GExtend E A') B' (unary TSort b) HM HR HB IL SB Sb) as PB.
  pose proof (use_child G P Q n D C (unary TSort b) k E C' (unary TSort b) HM HR HC HI SC Sc) as PC.
  pose proof (application_substitution G P n k U B s U' B' s' HM HK
    (typed_subject G P (Succ n) (binary GExtend D A) B (unary TSort b) HM OB)
    (typed_subject G P n D U A HM OU) HSub SU SB SS) as HS.
  apply and_intro;[eapply and_left;exact PF|].
  eapply ArithmeticAuxiliaryTypingConstructors.application;[exact (target_auxiliary G P HM)|exact (external_capacity G P HM)|
    eapply and_right;exact PF|eapply and_right;exact Pu|eapply and_right;exact PU|eapply and_right;exact PA|
    eapply and_right;exact PB|eapply and_right;exact PC|exact (normal_preserved G P n k C C' HM HK ON SC)|
    exact (readback_transport G NormalRead P n k u du U u' U' HM HK ORu Su SU)|
    exact (readback_transport G NormalRead P n k s dc C s' C' HM HK ORs SS SC)|
    exact (old_fact G P Natural _ HM HNa)|exact (old_fact G P Natural _ HM HNb)|exact HS|exact HW].
Defined.
Definition application_substituted G P Q n D f u A B C du U a av b bv dc s k E f' u' A' B' U' C'
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;f;binary TPi A B]))
  (Hu:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;u;A]))
  (HU:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;U;A]))
  (HA:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HB:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HC:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;C;unary TSort b]))
  (HN:derives G (fact Q (Succ (src_bound P)) (slot Normal) [n;C]))
  (HRu:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;u;du;U]))
  (HRs:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;s;dc;C]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HSub:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;U;B;s]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (Sf:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;f;f']))
  (Su:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;u']))
  (SA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;A']))
  (SB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;B;B']))
  (SP:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary TPi A B;binary TPi A' B']))
  (SU:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;U;U']))
  (SC:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;C;C']))
  (HW:derives G (Le (query Typing [Succ n;E;binary TApp f' u';C']) (out_aux_bound P))) :
  derives G (result P (Succ n) E (binary TApp f' u') C').
Proof.
  pose proof (ArithmeticTypingShiftWitnessView.project G _ _ n k s
    (readback_witness G NormalRead false P n k s dc C HM (cutoff G P n D k E HM HI)
      (original_fact G P Q ReadN _ HR HRs))) as HV.
  push_conditions 1 (shift_bound P) HM PHM.
  push_candidate 1 (shift_bound P) HR PHR.
  push_fact 1 (shift_bound P) HF PHF.
  push_fact 1 (shift_bound P) Hu PHu.
  push_fact 1 (shift_bound P) HU PHU.
  push_fact 1 (shift_bound P) HA PHA.
  push_fact 1 (shift_bound P) HB PHB.
  push_fact 1 (shift_bound P) HC PHC.
  push_fact 1 (shift_bound P) HN PHN.
  push_fact 1 (shift_bound P) HRu PHRu.
  push_fact 1 (shift_bound P) HRs PHRs.
  push_fact 1 (shift_bound P) HNa PHNa.
  push_fact 1 (shift_bound P) HNb PHNb.
  push_fact 1 (shift_bound P) HSub PHSub.
  push_insertion 1 (shift_bound P) HI PHI.
  push_fact 1 (shift_bound P) Sf PSf.
  push_fact 1 (shift_bound P) Su PSu.
  push_fact 1 (shift_bound P) SA PSA.
  push_fact 1 (shift_bound P) SB PSB.
  push_fact 1 (shift_bound P) SP PSP.
  push_fact 1 (shift_bound P) SU PSU.
  push_fact 1 (shift_bound P) SC PSC.
  push_bound 1 (shift_bound P) HW PHW.
  unfold ArithmeticTypingShiftWitnessView.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite result_rename;cbn [rename_term];rewrite binary_rename.
  eapply (application_values _ (up_parameters 1 P));
    [apply under;exact PHM|apply under;exact PHR|apply under;exact PHF|apply under;exact PHu|apply under;exact PHU|apply under;exact PHA|apply under;exact PHB|apply under;exact PHC|apply under;exact PHN|apply under;exact PHRu|apply under;exact PHRs|apply under;exact PHNa|apply under;exact PHNb|apply under;exact PHSub|apply under;exact PHI|apply under;exact PSf|apply under;exact PSu|apply under;exact PSA|apply under;exact PSB|apply under;exact PSP|apply under;exact PSU|apply here|apply under;exact PSC|apply under;exact PHW].
Defined.
Definition application_operand G P Q n D f u A B C du U a av b bv dc s k E f' u' A' B' C'
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;f;binary TPi A B]))
  (Hu:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;u;A]))
  (HU:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;U;A]))
  (HA:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HB:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HC:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;C;unary TSort b]))
  (HN:derives G (fact Q (Succ (src_bound P)) (slot Normal) [n;C]))
  (HRu:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;u;du;U]))
  (HRs:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;s;dc;C]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HSub:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;U;B;s]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (Sf:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;f;f']))
  (Su:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;u']))
  (SA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;A']))
  (SB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;B;B']))
  (SP:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary TPi A B;binary TPi A' B']))
  (SC:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;C;C']))
  (HW:derives G (Le (query Typing [Succ n;E;binary TApp f' u';C']) (out_aux_bound P))) :
  derives G (result P (Succ n) E (binary TApp f' u') C').
Proof.
  pose proof (ArithmeticTypingShiftWitnessView.project G _ _ n k U
    (subject_shift G P n D U A k HM (cutoff G P n D k E HM HI)
      (original_fact G P Q Typing _ HR HU))) as HV.
  push_conditions 1 (shift_bound P) HM PHM.
  push_candidate 1 (shift_bound P) HR PHR.
  push_fact 1 (shift_bound P) HF PHF.
  push_fact 1 (shift_bound P) Hu PHu.
  push_fact 1 (shift_bound P) HU PHU.
  push_fact 1 (shift_bound P) HA PHA.
  push_fact 1 (shift_bound P) HB PHB.
  push_fact 1 (shift_bound P) HC PHC.
  push_fact 1 (shift_bound P) HN PHN.
  push_fact 1 (shift_bound P) HRu PHRu.
  push_fact 1 (shift_bound P) HRs PHRs.
  push_fact 1 (shift_bound P) HNa PHNa.
  push_fact 1 (shift_bound P) HNb PHNb.
  push_fact 1 (shift_bound P) HSub PHSub.
  push_insertion 1 (shift_bound P) HI PHI.
  push_fact 1 (shift_bound P) Sf PSf.
  push_fact 1 (shift_bound P) Su PSu.
  push_fact 1 (shift_bound P) SA PSA.
  push_fact 1 (shift_bound P) SB PSB.
  push_fact 1 (shift_bound P) SP PSP.
  push_fact 1 (shift_bound P) SC PSC.
  push_bound 1 (shift_bound P) HW PHW.
  unfold ArithmeticTypingShiftWitnessView.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite result_rename;cbn [rename_term];rewrite binary_rename.
  eapply (application_substituted _ (up_parameters 1 P));
    [apply under;exact PHM|apply under;exact PHR|apply under;exact PHF|apply under;exact PHu|apply under;exact PHU|apply under;exact PHA|apply under;exact PHB|apply under;exact PHC|apply under;exact PHN|apply under;exact PHRu|apply under;exact PHRs|apply under;exact PHNa|apply under;exact PHNb|apply under;exact PHSub|apply under;exact PHI|apply under;exact PSf|apply under;exact PSu|apply under;exact PSA|apply under;exact PSB|apply under;exact PSP|apply here|apply under;exact PSC|apply under;exact PHW].
Defined.
Definition application_product G P Q n D f u A B C du U a av b bv dc s k E f' u' p' C'
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;f;binary TPi A B]))
  (Hu:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;u;A]))
  (HU:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;U;A]))
  (HA:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HB:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HC:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;C;unary TSort b]))
  (HN:derives G (fact Q (Succ (src_bound P)) (slot Normal) [n;C]))
  (HRu:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;u;du;U]))
  (HRs:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;s;dc;C]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HSub:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;U;B;s]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (Sf:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;f;f']))
  (Su:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;u']))
  (SPp:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary TPi A B;p']))
  (SC:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;C;C']))
  (HW:derives G (Le (query Typing [Succ n;E;binary TApp f' u';C']) (out_aux_bound P))) :
  derives G (result P (Succ n) E (binary TApp f' u') C').
Proof.
  pose proof (ArithmeticShiftNodeView.node_view G PiNode _ _ k A B p' (shift_original G P HM) SPp) as HV.
  push_conditions 2 (shift_bound P) HM PHM.
  push_candidate 2 (shift_bound P) HR PHR.
  push_fact 2 (shift_bound P) HF PHF.
  push_fact 2 (shift_bound P) Hu PHu.
  push_fact 2 (shift_bound P) HU PHU.
  push_fact 2 (shift_bound P) HA PHA.
  push_fact 2 (shift_bound P) HB PHB.
  push_fact 2 (shift_bound P) HC PHC.
  push_fact 2 (shift_bound P) HN PHN.
  push_fact 2 (shift_bound P) HRu PHRu.
  push_fact 2 (shift_bound P) HRs PHRs.
  push_fact 2 (shift_bound P) HNa PHNa.
  push_fact 2 (shift_bound P) HNb PHNb.
  push_fact 2 (shift_bound P) HSub PHSub.
  push_insertion 2 (shift_bound P) HI PHI.
  push_fact 2 (shift_bound P) Sf PSf.
  push_fact 2 (shift_bound P) Su PSu.
  push_fact 2 (shift_bound P) SPp PSPp.
  push_fact 2 (shift_bound P) SC PSC.
  push_bound 2 (shift_bound P) HW PHW.
  unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite result_rename;cbn [rename_term];rewrite binary_rename.
  eapply (application_operand _ (up_parameters 2 P));
    [apply under;exact PHM|apply under;exact PHR|apply under;exact PHF|apply under;exact PHu|apply under;exact PHU|apply under;exact PHA|apply under;exact PHB|apply under;exact PHC|apply under;exact PHN|apply under;exact PHRu|apply under;exact PHRs|apply under;exact PHNa|apply under;exact PHNb|apply under;exact PHSub|apply under;exact PHI|apply under;exact PSf|apply under;exact PSu|
     eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here| |apply under;exact PSC|apply under;exact PHW].
  eapply transport;[|apply under;exact PSPp].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;apply here|exact tt]]].
Defined.
Definition application_children G P Q n D f u A B C du U a av b bv dc s k E f' u' C'
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;f;binary TPi A B]))
  (Hu:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;u;A]))
  (HU:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;U;A]))
  (HA:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HB:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HC:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;C;unary TSort b]))
  (HN:derives G (fact Q (Succ (src_bound P)) (slot Normal) [n;C]))
  (HRu:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;u;du;U]))
  (HRs:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;s;dc;C]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HSub:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;U;B;s]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (Sf:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;f;f']))
  (Su:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;u']))
  (SC:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;C;C']))
  (HW:derives G (Le (query Typing [Succ n;E;binary TApp f' u';C']) (out_aux_bound P))) :
  derives G (result P (Succ n) E (binary TApp f' u') C').
Proof.
  pose proof (ArithmeticTypingShiftWitnessView.project G _ _ n k (binary TPi A B)
    (product_shift G P n D f A B a b k HM (cutoff G P n D k E HM HI)
      (original_fact G P Q Typing _ HR HF) (original_fact G P Q Typing _ HR HA)
      (original_fact G P Q Typing _ HR HB))) as HV.
  push_conditions 1 (shift_bound P) HM PHM.
  push_candidate 1 (shift_bound P) HR PHR.
  push_fact 1 (shift_bound P) HF PHF.
  push_fact 1 (shift_bound P) Hu PHu.
  push_fact 1 (shift_bound P) HU PHU.
  push_fact 1 (shift_bound P) HA PHA.
  push_fact 1 (shift_bound P) HB PHB.
  push_fact 1 (shift_bound P) HC PHC.
  push_fact 1 (shift_bound P) HN PHN.
  push_fact 1 (shift_bound P) HRu PHRu.
  push_fact 1 (shift_bound P) HRs PHRs.
  push_fact 1 (shift_bound P) HNa PHNa.
  push_fact 1 (shift_bound P) HNb PHNb.
  push_fact 1 (shift_bound P) HSub PHSub.
  push_insertion 1 (shift_bound P) HI PHI.
  push_fact 1 (shift_bound P) Sf PSf.
  push_fact 1 (shift_bound P) Su PSu.
  push_fact 1 (shift_bound P) SC PSC.
  push_bound 1 (shift_bound P) HW PHW.
  unfold ArithmeticTypingShiftWitnessView.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite result_rename;cbn [rename_term];rewrite binary_rename.
  eapply (application_product _ (up_parameters 1 P));
    [apply under;exact PHM|apply under;exact PHR|apply under;exact PHF|apply under;exact PHu|apply under;exact PHU|apply under;exact PHA|apply under;exact PHB|apply under;exact PHC|apply under;exact PHN|apply under;exact PHRu|apply under;exact PHRs|apply under;exact PHNa|apply under;exact PHNb|apply under;exact PHSub|apply under;exact PHI|apply under;exact PSf|apply under;exact PSu| |apply under;exact PSC|apply under;exact PHW].
  match goal with |-derives ?G' _=>
    pose proof (here _ _:derives G' (fact (up 1 (shift_table P)) (Succ (up 1 (shift_bound P))) Shift
      [up 1 k;up 1 (binary TPi A B);Var 0])) as HH
  end.
  unfold up in HH;rewrite binary_rename in HH;exact HH.
Defined.
Definition application G P Q n D f u A B C du U a av b bv dc s k E v C'
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;f;binary TPi A B]))
  (Hu:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;u;A]))
  (HU:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;U;A]))
  (HA:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HB:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HC:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;C;unary TSort b]))
  (HN:derives G (fact Q (Succ (src_bound P)) (slot Normal) [n;C]))
  (HRu:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;u;du;U]))
  (HRs:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;s;dc;C]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HSub:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;U;B;s]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary TApp f u;v]))
  (SC:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;C;C'])) :
  derives G (result P (Succ n) E v C').
Proof.
  pose proof (typed_context G P n D f (binary TPi A B) HM (original_fact G P Q Typing _ HR HF)) as HD.
  pose proof (typing_head G P n D k E _ _ v C' HM HI HD HS SC) as HW.
  pose proof (ArithmeticShiftNodeView.node_view G AppNode _ _ k f u v (shift_original G P HM) HS) as HV.
  push_conditions 2 (shift_bound P) HM PHM.
  push_candidate 2 (shift_bound P) HR PHR.
  push_fact 2 (shift_bound P) HF PHF.
  push_fact 2 (shift_bound P) Hu PHu.
  push_fact 2 (shift_bound P) HU PHU.
  push_fact 2 (shift_bound P) HA PHA.
  push_fact 2 (shift_bound P) HB PHB.
  push_fact 2 (shift_bound P) HC PHC.
  push_fact 2 (shift_bound P) HN PHN.
  push_fact 2 (shift_bound P) HRu PHRu.
  push_fact 2 (shift_bound P) HRs PHRs.
  push_fact 2 (shift_bound P) HNa PHNa.
  push_fact 2 (shift_bound P) HNb PHNb.
  push_fact 2 (shift_bound P) HSub PHSub.
  push_insertion 2 (shift_bound P) HI PHI.
  push_fact 2 (shift_bound P) SC PSC.
  push_bound 2 (shift_bound P) HW PHW.
  unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite result_rename;cbn [rename_term].
  match goal with |-derives ?G' _=>
    pose proof (and_left _ _ _ (here _ _):derives G' (Eq (up 2 v) (binary TApp (Var 1) (Var 0)))) as EV
  end.
  eapply values;[exact EV|apply eq_reflexivity|].
  eapply (application_children _ (up_parameters 2 P));
    [apply under;exact PHM|apply under;exact PHR|apply under;exact PHF|apply under;exact PHu|apply under;exact PHU|apply under;exact PHA|apply under;exact PHB|apply under;exact PHC|apply under;exact PHN|apply under;exact PHRu|apply under;exact PHRs|apply under;exact PHNa|apply under;exact PHNb|apply under;exact PHSub|apply under;exact PHI|
     eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|apply under;exact PSC|].
  eapply bound;[exact EV|apply eq_reflexivity|apply under;exact PHW].
Defined.
End ArithmeticTypingShiftApplication.
Print Assumptions ArithmeticTypingShiftApplication.application.
