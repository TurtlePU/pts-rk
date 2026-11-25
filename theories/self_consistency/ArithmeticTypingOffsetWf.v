From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSuccessorDeductions ArithmeticArgumentPruning ArithmeticAuxiliaryTypingConstructors
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetHeads
 ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetSyntax ArithmeticTypingOffsetInvariant ArithmeticOffsetContextData ArithmeticOffsetContextParameters ArithmeticContextInsertionBounds ArithmeticCallArguments ArithmeticOffsetContextRules ArithmeticOffsetContextViews ArithmeticTypingOffsetWitnesses ArithmeticAdditionOrder.
Module ArithmeticTypingOffsetWf.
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
Import ArithmeticOffsetContextViews.ArithmeticOffsetContextViews ArithmeticTypingOffsetWitnesses.ArithmeticTypingOffsetWitnesses.

Definition base_case G P n D k E (HM:derives G (conditions P)) :
 derives (ArithmeticOffsetContextData.base_point (ArithmeticOffsetContextParameters.up_parameters 3 (contexts P))
 (up 3 (ArithmeticContextInsertionBounds.query n D k E)) (Var 0) (Var 1) (Var 2)::context 3 (context_bound P) G)
 (raise 3 (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Add n (amount P);E])).
Proof.
 unfold raise;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (base_argument C (contexts P) n D k E 0 (here _ _)) as HN;
 pose proof (base_argument C (contexts P) n D k E 3 (here _ _)) as HE end.
 cbn [base_arguments nth] in HN,HE.
 eapply transport;[|eapply and_left;eapply and_right;apply here].
 split;[apply addition;[exact HN|apply eq_reflexivity]|split;[exact HE|exact tt]].
Defined.
Definition empty G P k E (HM:derives G (conditions P))
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) Zero (atom GEmpty) k E)) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Add Zero (amount P);E]).
Proof.
  eapply ArithmeticOffsetContextRules.cases;[exact (insertion_model G P HM)|exact HI|exact (base_case G P Zero (atom GEmpty) k E HM)|].
  apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (lift_argument C (contexts P) (insert_table P) (Succ (context_bound P))
      Zero (atom GEmpty) k E 0 (here _ _)) as HN
  end.
  eapply imp_elim;[apply arithmetic,successor_nonzero|exact HN].
Defined.
Definition lift_wf G P n D k E A B a v (HM:derives G (conditions P))
  (HP:derives G (typing_result P n D A (unary TSort a)))
  (HW:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [Succ n;binary GExtend D A]))
  (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HN:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Normal) [n;A]))
  (HV:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v]))
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;A;B])) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Add (Succ n) (amount P);binary GExtend E B]).
Proof.
  pose proof (cutoff G P n D k E HM HI) as HK.
  pose proof (classifier G P n D A a v k HM HK HT HV) as HC.
  pose proof (use_typing G P n D A (unary TSort a) k E B (unary TSort a) HP (offset_context_capacity G P HM) HI HS HC) as HH.
  pose proof (wf_scope G P (Succ n) (binary GExtend D A) HM HW) as HD.
  pose proof (lift_insertion G P n D k E A B HM HI HD HS) as HL.
  eapply transport;[|eapply ArithmeticAuxiliaryTypingConstructors.wf_extension;[exact (target_auxiliary G P HM)|exact (original_auxiliary_capacity G P HM)|
    eapply and_right;exact HH|exact (normal_preserved G P n k A B HM HK HN HS)|exact (old_fact G P Natural _ HM HV)|]].
  - split;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|split;[apply eq_reflexivity|exact tt]].
  - eapply left_equality;[|exact (wf_head G P (Succ n) (binary GExtend D A) (Succ k) (binary GExtend E B) HM HL HD)].
    apply call_equal;split;[apply ArithmeticSuccessorDeductions.left_successor|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition extension G P n D A a v k E (HM:derives G (conditions P))
  (HP:derives G (typing_result P n D A (unary TSort a)))
  (HW:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [Succ n;binary GExtend D A]))
  (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HN:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Normal) [n;A]))
  (HV:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v]))
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) (Succ n) (binary GExtend D A) k E)) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Add (Succ n) (amount P);E]).
Proof.
  pose proof (push 6 (context_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 6 (context_bound P) G _ HP) as PP;unfold raise in PP;rewrite typing_result_rename,unary_rename in PP.
  pose proof (push 6 (context_bound P) G _ HW) as PW;unfold raise in PW;rewrite fact_rename in PW;cbn [map rename_term] in PW;rewrite binary_rename in PW.
  pose proof (push 6 (context_bound P) G _ HT) as PT;unfold raise in PT;rewrite fact_rename in PT;cbn [map] in PT;rewrite unary_rename in PT.
  pose proof (push 6 (context_bound P) G _ HN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map] in PN.
  pose proof (push 6 (context_bound P) G _ HV) as PV;unfold raise in PV;rewrite fact_rename in PV;cbn [map] in PV.
  eapply ArithmeticOffsetContextRules.cases;[exact (insertion_model G P HM)|exact HI|
    exact (base_case G P (Succ n) (binary GExtend D A) k E HM)|].
  unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (lift_argument C (contexts P) (insert_table P) (Succ (context_bound P))
      (Succ n) (binary GExtend D A) k E 0 (here _ _)) as EN;
    pose proof (lift_argument C (contexts P) (insert_table P) (Succ (context_bound P))
      (Succ n) (binary GExtend D A) k E 1 (here _ _)) as ED;
    pose proof (lift_argument C (contexts P) (insert_table P) (Succ (context_bound P))
      (Succ n) (binary GExtend D A) k E 3 (here _ _)) as EE
  end.
  cbn [lift_arguments nth] in EN,ED,EE.
  unfold up in ED;rewrite binary_rename in ED.
  match goal with |-derives ?C _=>
    assert (En:derives C (Eq (Var 0) (up 6 n))) by
      (eapply imp_elim;[apply arithmetic,successor_injective|exact EN]);
    assert (Ed:derives C (Eq (Var 1) (up 6 D))) by (eapply binary_first;exact ED);
    assert (Ea:derives C (Eq (Var 4) (up 6 A))) by (eapply binary_second;exact ED)
  end.
  eapply transport;[|eapply (lift_wf _ (up_parameters 6 P) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (up 6 a) (up 6 v))].
  - split;[apply addition;[exact EN|apply eq_reflexivity]|split;[exact EE|exact tt]].
  - apply under;exact PM.
  - eapply typing_result_equal;[apply symmetry;exact En|apply symmetry;exact Ed|apply symmetry;exact Ea|apply eq_reflexivity|apply under;exact PP].
  - eapply transport;[|apply under;exact PW].
    split;[apply symmetry;exact EN|split;[apply symmetry;exact ED|exact tt]].
  - eapply transport;[|apply under;exact PT].
    split;[apply symmetry;exact En|split;[apply symmetry;exact Ed|split;[apply symmetry;exact Ea|split;[apply eq_reflexivity|exact tt]]]].
  - eapply transport;[|apply under;exact PN].
    split;[apply symmetry;exact En|split;[apply symmetry;exact Ea|exact tt]].
  - apply under;exact PV.
  - eapply and_left;eapply and_right;apply here.
  - eapply and_left;eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticTypingOffsetWf.
Print Assumptions ArithmeticTypingOffsetWf.empty.
Print Assumptions ArithmeticTypingOffsetWf.extension.
