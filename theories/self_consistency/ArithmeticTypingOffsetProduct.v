From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSuccessorDeductions ArithmeticArgumentPruning ArithmeticAuxiliaryTypingConstructors
 ArithmeticOffsetContextData ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetHeads
 ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetSyntax ArithmeticTypingOffsetInvariant ArithmeticTypingOffsetWitnesses ArithmeticTypingOffsetWitnessView ArithmeticTypingOffsetResults ArithmeticOffsetShiftNodeView ArithmeticOffsetShiftCoherenceOperations ArithmeticTypingOffsetReadbackConstructors.
Module ArithmeticTypingOffsetProduct.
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
Import ArithmeticTypingOffsetWitnesses.ArithmeticTypingOffsetWitnesses ArithmeticTypingOffsetResults.ArithmeticTypingOffsetResults.

Definition product_values G P Q n D Ann B A d a av b bv c cv k E Ann' B' A'
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HAnn:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;Ann;unary TSort a]))
  (HRead:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;Ann;d;A]))
  (HB:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HNc:derives G (fact (src_original P) (Succ (src_bound P)) Natural [c;cv]))
  (HMx:derives G (fact (src_original P) (Succ (src_bound P)) Maximum [Succ av;bv;cv]))
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HX:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;Ann;Ann']))
  (HY:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [Succ k;amount P;B;B']))
  (HA:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;A;A']))
  (HW:derives G (Le (query Typing [Add n (amount P);E;binary TPi Ann' B';unary TSort c]) (out_aux_bound P))) :
  derives G (result P (Add n (amount P)) E (binary TPi Ann' B') (unary TSort c)).
Proof.
  pose proof (original_fact G P Q Typing _ HR HAnn) as OAnn.
  pose proof (original_fact G P Q ReadN _ HR HRead) as ORead.
  pose proof (original_fact G P Q Typing _ HR HB) as OB.
  pose proof (cutoff G P n D k E HM HI) as HK.
  pose proof (classifier G P n D Ann a av k HM HK OAnn HNa) as Sa.
  pose proof (classifier G P (Succ n) (binary GExtend D A) B b bv (Succ k)
    HM (successor_monotone _ _ _ HK) OB HNb) as Sb.
  pose proof (lift_insertion G P n D k E A A' HM HI
    (typed_context G P (Succ n) (binary GExtend D A) B (unary TSort b) HM OB) HA) as IL.
  pose proof (use_child G P Q n D Ann (unary TSort a) k E Ann' (unary TSort a) HM HR HAnn HI HX Sa) as PA.
  pose proof (use_child G P Q (Succ n) (binary GExtend D A) B (unary TSort b)
    (Succ k) (binary GExtend E A') B' (unary TSort b) HM HR HB IL HY Sb) as PB.
  apply and_intro;[eapply and_left;exact PA|].
  eapply ArithmeticTypingOffsetReadbackConstructors.product;[exact (target_auxiliary G P HM)|exact (original_auxiliary_capacity G P HM)|
    eapply and_right;exact PA|exact (readback_transport G P n k Ann d A Ann' A' HM HK ORead HX HA)|
    eapply and_right;eapply next_result;exact PB|exact (old_fact G P Natural _ HM HNa)|exact (old_fact G P Natural _ HM HNb)|
    exact (old_fact G P Natural _ HM HNc)|exact (old_fact G P Maximum _ HM HMx)|exact HW].
Defined.
Definition product_children G P Q n D Ann B A d a av b bv c cv k E Ann' B'
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HAnn:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;Ann;unary TSort a]))
  (HRead:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;Ann;d;A]))
  (HB:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HNc:derives G (fact (src_original P) (Succ (src_bound P)) Natural [c;cv]))
  (HMx:derives G (fact (src_original P) (Succ (src_bound P)) Maximum [Succ av;bv;cv]))
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HX:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;Ann;Ann']))
  (HY:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [Succ k;amount P;B;B']))
  (HW:derives G (Le (query Typing [Add n (amount P);E;binary TPi Ann' B';unary TSort c]) (out_aux_bound P))) :
  derives G (result P (Add n (amount P)) E (binary TPi Ann' B') (unary TSort c)).
Proof.
  pose proof (ArithmeticTypingOffsetWitnessView.project G _ _ (amount P) n k A
    (readback_witness G true P n k Ann d A HM (cutoff G P n D k E HM HI)
      (original_fact G P Q ReadN _ HR HRead))) as HV.
  push_conditions 1 (offset_bound P) HM PHM.
  push_candidate 1 (offset_bound P) HR PHR.
  push_fact 1 (offset_bound P) HAnn PHAnn.
  push_fact 1 (offset_bound P) HRead PHRead.
  push_fact 1 (offset_bound P) HB PHB.
  push_fact 1 (offset_bound P) HNa PHNa.
  push_fact 1 (offset_bound P) HNb PHNb.
  push_fact 1 (offset_bound P) HNc PHNc.
  push_fact 1 (offset_bound P) HMx PHMx.
  push_insertion 1 (offset_bound P) HI PHI.
  push_fact 1 (offset_bound P) HX PHX.
  push_fact 1 (offset_bound P) HY PHY.
  push_bound 1 (offset_bound P) HW PHW.
  unfold ArithmeticTypingOffsetWitnessView.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite result_rename;cbn [rename_term];rewrite binary_rename,unary_rename.
  eapply (product_values _ (up_parameters 1 P));
    [apply under;exact PHM|apply under;exact PHR|apply under;exact PHAnn|apply under;exact PHRead|apply under;exact PHB|apply under;exact PHNa|apply under;exact PHNb|apply under;exact PHNc|apply under;exact PHMx|apply under;exact PHI|apply under;exact PHX|apply under;exact PHY|apply here|apply under;exact PHW].
Defined.
Definition product G P Q n D Ann B A d a av b bv c cv k E u C
  (HM:derives G (conditions P))
  (HR:derives G (candidate P Q))
  (HAnn:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;Ann;unary TSort a]))
  (HRead:derives G (fact Q (Succ (src_bound P)) (slot ReadN) [n;Ann;d;A]))
  (HB:derives G (fact Q (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b]))
  (HNa:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
  (HNb:derives G (fact (src_original P) (Succ (src_bound P)) Natural [b;bv]))
  (HNc:derives G (fact (src_original P) (Succ (src_bound P)) Natural [c;cv]))
  (HMx:derives G (fact (src_original P) (Succ (src_bound P)) Maximum [Succ av;bv;cv]))
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;binary TPi Ann B;u]))
  (HT:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;unary TSort c;C])) :
  derives G (result P (Add n (amount P)) E u C).
Proof.
  pose proof (typed_context G P n D Ann (unary TSort a) HM (original_fact G P Q Typing _ HR HAnn)) as HD.
  pose proof (typing_head G P n D k E _ _ u C HM HI HD HS HT) as HW.
  pose proof (ArithmeticOffsetShiftCoherenceOperations.sort_value G _ _ _ _ k (amount P) c C (offset_model G P HM) HT) as EC.
  pose proof (ArithmeticOffsetShiftNodeView.node_view G PiNode _ _ _ _ k (amount P) Ann B u (offset_model G P HM) HS) as HV.
  push_conditions 2 (offset_bound P) HM PHM.
  push_candidate 2 (offset_bound P) HR PHR.
  push_fact 2 (offset_bound P) HAnn PHAnn.
  push_fact 2 (offset_bound P) HRead PHRead.
  push_fact 2 (offset_bound P) HB PHB.
  push_fact 2 (offset_bound P) HNa PHNa.
  push_fact 2 (offset_bound P) HNb PHNb.
  push_fact 2 (offset_bound P) HNc PHNc.
  push_fact 2 (offset_bound P) HMx PHMx.
  push_insertion 2 (offset_bound P) HI PHI.
  push_bound 2 (offset_bound P) HW PHW.
  pose proof (push 2 (offset_bound P) G _ EC) as PEC;unfold raise in PEC;cbn [rename_formula] in PEC;rewrite unary_rename in PEC.
  unfold ArithmeticOffsetShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite result_rename;cbn [rename_term].
  match goal with |-derives ?G' _=>
    pose proof (and_left _ _ _ (here _ _):derives G' (Eq (up 2 u) (binary TPi (Var 1) (Var 0)))) as EU
  end.
  eapply values;[exact EU|apply under;exact PEC|].
  eapply (product_children _ (up_parameters 2 P));
    [apply under;exact PHM|apply under;exact PHR|apply under;exact PHAnn|apply under;exact PHRead|apply under;exact PHB|apply under;exact PHNa|apply under;exact PHNb|apply under;exact PHNc|apply under;exact PHMx|apply under;exact PHI|
     eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|].
  eapply bound;[exact EU|apply under;exact PEC|apply under;exact PHW].
Defined.
End ArithmeticTypingOffsetProduct.
Print Assumptions ArithmeticTypingOffsetProduct.product.
