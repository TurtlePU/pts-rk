(** Lambda insertion preserves both annotated children, the normalized
    domain and body type, their original readback, and body typing. *)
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
Module ArithmeticTypingShiftLambda.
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
Definition lambda_values G P Q n D Ann t A B d a av b bv k E Ann' t' A' B'
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HAnn:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;Ann;unary TSort a]))
  (HRead:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;Ann;d;A]))
  (HAd:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HBd:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HNormal:derives G (fact Q (Succ (src_bound P)) (slot Normal) [Succ n;B]))
  (HBody:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;t;B]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HX:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;Ann;Ann']))
  (HY:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;t;t']))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;A']))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;B;B']))
  (HW:derives G (Le (query Typing [Succ n;E;binary TLam Ann' t';binary TPi A' B']) (out_aux_bound P))) :
  derives G (result P (Succ n) E (binary TLam Ann' t') (binary TPi A' B')).
Proof.
  pose proof (original_fact G P Q Typing _ HR HAnn) as OAnn.
  pose proof (original_fact G P Q ReadN _ HR HRead) as ORead.
  pose proof (original_fact G P Q Typing _ HR HBd) as OB.
  pose proof (original_fact G P Q Normal _ HR HNormal) as ON.
  pose proof (cutoff G P n D k E HM HI) as HK.
  pose proof (classifier G P n D Ann a av k HM HK OAnn HNa) as Sa.
  pose proof (classifier G P (Succ n) (binary GExtend D A) B b bv (Succ k)
    HM (successor_monotone _ _ _ HK) OB HNb) as Sb.
  pose proof (lift_insertion G P n D k E A A' HM HI
    (typed_context G P (Succ n) (binary GExtend D A) B (unary TSort b) HM OB) HA) as IL.
  pose proof (use_child G P Q n D Ann (unary TSort a) k E Ann' (unary TSort a) HM HR HAnn HI HX Sa) as PAnn.
  pose proof (use_child G P Q n D A (unary TSort a) k E A' (unary TSort a) HM HR HAd HI HA Sa) as PA.
  pose proof (use_child G P Q (Succ n) (binary GExtend D A) B (unary TSort b)
    (Succ k) (binary GExtend E A') B' (unary TSort b) HM HR HBd IL HB Sb) as PB.
  pose proof (use_child G P Q (Succ n) (binary GExtend D A) t B
    (Succ k) (binary GExtend E A') t' B' HM HR HBody IL HY HB) as PT.
  apply and_intro;[eapply and_left;exact PAnn|].
  eapply ArithmeticAuxiliaryTypingConstructors.lambda;[exact (target_auxiliary G P HM)|exact (external_capacity G P HM)|
    eapply and_right;exact PAnn|exact (readback_transport G NormalRead P n k Ann d A Ann' A' HM HK ORead HX HA)|
    eapply and_right;exact PA|eapply and_right;exact PB|
    exact (normal_preserved G P (Succ n) (Succ k) B B' HM (successor_monotone _ _ _ HK) ON HB)|
    eapply and_right;exact PT|exact (old_fact G P Natural _ HM HNa)|exact (old_fact G P Natural _ HM HNb)|exact HW].
Defined.
Definition lambda_type G P Q n D Ann t A B d a av b bv k E Ann' t' C
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HAnn:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;Ann;unary TSort a]))
  (HRead:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;Ann;d;A]))
  (HAd:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HBd:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HNormal:derives G (fact Q (Succ (src_bound P)) (slot Normal) [Succ n;B]))
  (HBody:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;t;B]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HX:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;Ann;Ann']))
  (HY:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;t;t']))
  (HT:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary TPi A B;C]))
  (HW:derives G (Le (query Typing [Succ n;E;binary TLam Ann' t';C]) (out_aux_bound P))) :
  derives G (result P (Succ n) E (binary TLam Ann' t') C).
Proof.
  pose proof (ArithmeticShiftNodeView.node_view G PiNode _ _ k A B C (shift_original G P HM) HT) as HV.
  push_conditions 2 (shift_bound P) HM PHM.
  push_candidate 2 (shift_bound P) HR PHR.
  push_fact 2 (shift_bound P) HAnn PHAnn.
  push_fact 2 (shift_bound P) HRead PHRead.
  push_fact 2 (shift_bound P) HAd PHAd.
  push_fact 2 (shift_bound P) HBd PHBd.
  push_fact 2 (shift_bound P) HNormal PHNormal.
  push_fact 2 (shift_bound P) HBody PHBody.
  push_fact 2 (shift_bound P) HNa PHNa.
  push_fact 2 (shift_bound P) HNb PHNb.
  push_insertion 2 (shift_bound P) HI PHI.
  push_fact 2 (shift_bound P) HX PHX.
  push_fact 2 (shift_bound P) HY PHY.
  push_bound 2 (shift_bound P) HW PHW.
  unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite result_rename;cbn [rename_term];rewrite binary_rename.
  match goal with |-derives ?G' _=>
    pose proof (and_left _ _ _ (here _ _):derives G' (Eq (up 2 C) (binary TPi (Var 1) (Var 0)))) as EC
  end.
  eapply values;[apply eq_reflexivity|exact EC|].
  eapply (lambda_values _ (up_parameters 2 P));
    [apply under;exact PHM|apply under;exact PHR|apply under;exact PHAnn|apply under;exact PHRead|apply under;exact PHAd|apply under;exact PHBd|apply under;exact PHNormal|apply under;exact PHBody|apply under;exact PHNa|apply under;exact PHNb|apply under;exact PHI|apply under;exact PHX|apply under;exact PHY|
     eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|].
  eapply bound;[apply eq_reflexivity|exact EC|apply under;exact PHW].
Defined.
Definition lambda G P Q n D Ann t A B d a av b bv k E u C
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HAnn:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;Ann;unary TSort a]))
  (HRead:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;Ann;d;A]))
  (HAd:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HBd:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HNormal:derives G (fact Q (Succ (src_bound P)) (slot Normal) [Succ n;B]))
  (HBody:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;t;B]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary TLam Ann t;u]))
  (HT:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary TPi A B;C])) :
  derives G (result P (Succ n) E u C).
Proof.
  pose proof (typed_context G P n D Ann (unary TSort a) HM (original_fact G P Q Typing _ HR HAnn)) as HD.
  pose proof (typing_head G P n D k E _ _ u C HM HI HD HS HT) as HW.
  pose proof (ArithmeticShiftNodeView.node_view G LamNode _ _ k Ann t u (shift_original G P HM) HS) as HV.
  push_conditions 2 (shift_bound P) HM PHM.
  push_candidate 2 (shift_bound P) HR PHR.
  push_fact 2 (shift_bound P) HAnn PHAnn.
  push_fact 2 (shift_bound P) HRead PHRead.
  push_fact 2 (shift_bound P) HAd PHAd.
  push_fact 2 (shift_bound P) HBd PHBd.
  push_fact 2 (shift_bound P) HNormal PHNormal.
  push_fact 2 (shift_bound P) HBody PHBody.
  push_fact 2 (shift_bound P) HNa PHNa.
  push_fact 2 (shift_bound P) HNb PHNb.
  push_insertion 2 (shift_bound P) HI PHI.
  push_fact 2 (shift_bound P) HT PHT.
  push_bound 2 (shift_bound P) HW PHW.
  unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite result_rename;cbn [rename_term].
  match goal with |-derives ?G' _=>
    pose proof (and_left _ _ _ (here _ _):derives G' (Eq (up 2 u) (binary TLam (Var 1) (Var 0)))) as EU
  end.
  eapply values;[exact EU|apply eq_reflexivity|].
  eapply (lambda_type _ (up_parameters 2 P));
    [apply under;exact PHM|apply under;exact PHR|apply under;exact PHAnn|apply under;exact PHRead|apply under;exact PHAd|apply under;exact PHBd|apply under;exact PHNormal|apply under;exact PHBody|apply under;exact PHNa|apply under;exact PHNb|apply under;exact PHI|
     eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|apply under;exact PHT|].
  eapply bound;[exact EU|apply eq_reflexivity|apply under;exact PHW].
Defined.
End ArithmeticTypingShiftLambda.
Print Assumptions ArithmeticTypingShiftLambda.lambda.
