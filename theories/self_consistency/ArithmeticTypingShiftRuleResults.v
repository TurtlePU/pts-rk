(** Assemble the concrete case deductions into their bounded universal
    conclusions. No candidate model, typing or Wf conclusion is assumed. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypingShiftLeaves ArithmeticTypingShiftWf
  ArithmeticTypingShiftProduct ArithmeticTypingShiftLambda ArithmeticTypingShiftApplication.
Module ArithmeticTypingShiftRuleResults.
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
Definition empty_result G P (HM:derives G (conditions P)) : derives G (wf_result P Zero (atom GEmpty)).
Proof.
  push_conditions 2 (context_bound P) HM PM.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  eapply (ArithmeticTypingShiftWf.empty _ (up_parameters 2 P));[apply under;exact PM|apply here].
Defined.
Definition extension_result G P Q n D A a v (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HT:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HN:derives G (fact Q (Succ (src_bound P)) (slot Normal) [n;A]))
  (HV:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v]))
  (HW:derives G (Le (query Wf [Succ n;binary GExtend D A]) (src_bound P))) :
  derives G (wf_result P (Succ n) (binary GExtend D A)).
Proof.
  pose proof (original_fact G P Q Typing _ HR HT) as OT.
  pose proof (original_fact G P Q Normal _ HR HN) as ON.
  pose proof (typing_induction G P Q n D A (unary TSort a) HR HT) as IH.
  pose proof (ArithmeticAuxiliaryTypingConstructors.wf_extension G (src_bound P) (src_bound P) (src_original P) (src_aux P)
    n D A a v (source_auxiliary G P HM) (reflexive G (src_bound P)) OT ON HV HW) as OW.
  change (derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [Succ n;binary GExtend D A])) in OW.
  push_conditions 2 (context_bound P) HM PM.
  pose proof (push 2 (context_bound P) G _ IH) as PI;unfold raise in PI;rewrite typing_result_rename,unary_rename in PI.
  push_fact 2 (context_bound P) OT PT.
  push_fact 2 (context_bound P) ON PN.
  push_fact 2 (context_bound P) OW PW.
  push_fact 2 (context_bound P) HV PV.
  unfold wf_result,up;rewrite binary_rename;cbn [rename_term].
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  eapply (ArithmeticTypingShiftWf.extension _ (up_parameters 2 P));[apply under;exact PM|apply under;exact PI|
    apply under;exact PW|apply under;exact PT|apply under;exact PN|apply under;exact PV|apply here].
Defined.
Definition sort_result G P Q n D a i
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HD:derives G (fact Q (Succ (src_bound P)) (slot Wf) [n;D]))
  (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;i])) : derives G (typing_result P n D (unary TSort a) (unary TSort (nc 0))).
Proof.
  pose proof (wf_induction G P Q n D HR HD) as IH.
  pose proof (original_fact G P Q Wf _ HR HD) as OD.
  push_conditions 4 (context_bound P) HM PM.
  pose proof (push 4 (context_bound P) G _ IH) as PI;unfold raise in PI;rewrite wf_result_rename in PI.
  push_fact 4 (context_bound P) OD PD.
  push_fact 4 (context_bound P) HN PN.

  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
  eapply (ArithmeticTypingShiftLeaves.sort_values _ (up_parameters 4 P));[relax PM|relax PI|relax PD|relax PN|
    apply under,under,here|apply under,here|apply here].
Defined.
Definition variable_result G P Q n D a i A
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HD:derives G (fact Q (Succ (src_bound P)) (slot Wf) [n;D]))
  (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;i]))
  (HL:derives G (fact (src_original P) (Succ (src_bound P)) Lookup [D;i;A]))
  (HG:derives G (Le (Succ i) n)) : derives G (typing_result P n D (unary TVar a) A).
Proof.
  pose proof (wf_induction G P Q n D HR HD) as IH.
  pose proof (original_fact G P Q Wf _ HR HD) as OD.
  push_conditions 4 (context_bound P) HM PM.
  pose proof (push 4 (context_bound P) G _ IH) as PI;unfold raise in PI;rewrite wf_result_rename in PI.
  push_fact 4 (context_bound P) OD PD.
  push_fact 4 (context_bound P) HN PN.
  push_fact 4 (context_bound P) HL PL.
  pose proof (push 4 (context_bound P) G _ HG) as PG.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
  eapply (ArithmeticTypingShiftLeaves.variable _ (up_parameters 4 P));[relax PM|relax PI|relax PD|relax PN|relax PL|relax PG|
    apply under,under,here|apply under,here|apply here].
Defined.
Definition product_result G P Q n D Ann B A d a av b bv c cv
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HAnn:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;Ann;unary TSort a]))
  (HRead:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;Ann;d;A]))
  (HB:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HNc:derives G (fact (src_original P) (Succ (src_bound P)) Natural [c;cv]))
  (HMx:derives G (fact (src_original P) (Succ (src_bound P)) Maximum [Succ av;bv;cv])) : derives G (typing_result P n D (binary TPi Ann B) (unary TSort c)).
Proof.
  push_conditions 4 (context_bound P) HM PHM.
  push_candidate 4 (context_bound P) HR PHR.
  push_fact 4 (context_bound P) HAnn PHAnn.
  push_fact 4 (context_bound P) HRead PHRead.
  push_fact 4 (context_bound P) HB PHB.
  push_fact 4 (context_bound P) HNa PHNa.
  push_fact 4 (context_bound P) HNb PHNb.
  push_fact 4 (context_bound P) HNc PHNc.
  push_fact 4 (context_bound P) HMx PHMx.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
  eapply (ArithmeticTypingShiftProduct.product _ (up_parameters 4 P));
    [relax PHM|relax PHR|relax PHAnn|relax PHRead|relax PHB|relax PHNa|relax PHNb|relax PHNc|relax PHMx|apply under,under,here|apply under,here|apply here].
Defined.
Definition lambda_result G P Q n D Ann t A B d a av b bv
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HAnn:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;Ann;unary TSort a]))
  (HRead:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;Ann;d;A]))
  (HAd:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HBd:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HNormal:derives G (fact Q (Succ (src_bound P)) (slot Normal) [Succ n;B]))
  (HBody:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;t;B]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv])) : derives G (typing_result P n D (binary TLam Ann t) (binary TPi A B)).
Proof.
  push_conditions 4 (context_bound P) HM PHM.
  push_candidate 4 (context_bound P) HR PHR.
  push_fact 4 (context_bound P) HAnn PHAnn.
  push_fact 4 (context_bound P) HRead PHRead.
  push_fact 4 (context_bound P) HAd PHAd.
  push_fact 4 (context_bound P) HBd PHBd.
  push_fact 4 (context_bound P) HNormal PHNormal.
  push_fact 4 (context_bound P) HBody PHBody.
  push_fact 4 (context_bound P) HNa PHNa.
  push_fact 4 (context_bound P) HNb PHNb.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
  eapply (ArithmeticTypingShiftLambda.lambda _ (up_parameters 4 P));
    [relax PHM|relax PHR|relax PHAnn|relax PHRead|relax PHAd|relax PHBd|relax PHNormal|relax PHBody|relax PHNa|relax PHNb|apply under,under,here|apply under,here|apply here].
Defined.
Definition application_result G P Q n D f u A B C du U a av b bv dc s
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
  (HSub:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;U;B;s])) : derives G (typing_result P n D (binary TApp f u) (C)).
Proof.
  push_conditions 4 (context_bound P) HM PHM.
  push_candidate 4 (context_bound P) HR PHR.
  push_fact 4 (context_bound P) HF PHF.
  push_fact 4 (context_bound P) Hu PHu.
  push_fact 4 (context_bound P) HU PHU.
  push_fact 4 (context_bound P) HA PHA.
  push_fact 4 (context_bound P) HB PHB.
  push_fact 4 (context_bound P) HC PHC.
  push_fact 4 (context_bound P) HN PHN.
  push_fact 4 (context_bound P) HRu PHRu.
  push_fact 4 (context_bound P) HRs PHRs.
  push_fact 4 (context_bound P) HNa PHNa.
  push_fact 4 (context_bound P) HNb PHNb.
  push_fact 4 (context_bound P) HSub PHSub.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
  eapply (ArithmeticTypingShiftApplication.application _ (up_parameters 4 P));
    [relax PHM|relax PHR|relax PHF|relax PHu|relax PHU|relax PHA|relax PHB|relax PHC|relax PHN|relax PHRu|relax PHRs|relax PHNa|relax PHNb|relax PHSub|apply under,under,here|apply under,here|apply here].
Defined.
End ArithmeticTypingShiftRuleResults.
Print Assumptions ArithmeticTypingShiftRuleResults.extension_result.
Print Assumptions ArithmeticTypingShiftRuleResults.application_result.
