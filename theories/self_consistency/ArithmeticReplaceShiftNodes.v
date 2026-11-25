(** The binder coherence case retains the annotation, shifts both actual
    environments, and derives the lifted insertion from the two body facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryInversion ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax ArithmeticReplaceShiftOperations ArithmeticHereditaryFunctionBinder ArithmeticReplaceShiftBinder ArithmeticReplaceShiftApplication ArithmeticShiftNodeView.
Module ArithmeticReplaceShiftNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticReplaceShiftSetup.ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax.ArithmeticReplaceShiftSyntax ArithmeticReplaceShiftOperations.ArithmeticReplaceShiftOperations.
Import ArithmeticReplaceShiftBinder.ArithmeticReplaceShiftBinder.
Definition binder_mode (lam:bool):=if lam then LamNode else PiNode.
Lemma binder_mode_tag lam : tag (binder_mode lam)=binder_tag lam.
Proof. destruct lam;reflexivity. Qed.
Lemma binder_mode_next lam k : next (binder_mode lam) k=Succ k.
Proof. destruct lam;reflexivity. Qed.
Definition binder_shifted G P lam r n E F a b a' b' X k s v (HM:derives G (conditions P))
  (IA:derives G (at_code P a)) (IB:derives G (at_code P b))
  (HA:derives G (replace P r n E a a'))
  (HX:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
  (HB:derives G (replace P r (Succ n) (binary GExtend X (unary TVar (nc 0))) b b'))
  (HI:derives G (inserted P k E F))
  (HS:derives G (shifted P k (binary (binder_tag lam) a b) s))
  (HT:derives G (replace P r n F s v)) : derives G (Eq (binary (binder_tag lam) a' b') v).
Proof.
  pose proof (push 2 (syntax_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
  pose proof (push 2 (syntax_bound P) G _ IA) as PIA;unfold raise in PIA;rewrite at_rename in PIA.
  pose proof (push 2 (syntax_bound P) G _ IB) as PIB;unfold raise in PIB;rewrite at_rename in PIB.
  pose proof (push 2 (syntax_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite replace_rename in PHA.
  pose proof (push 2 (syntax_bound P) G _ HX) as PHX;unfold raise in PHX;rewrite fact_rename in PHX;cbn [map] in PHX.
  pose proof (push 2 (syntax_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite replace_rename,binary_rename,unary_rename in PHB;cbn [rename_term] in PHB.
  pose proof (push 2 (syntax_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
  pose proof (push 2 (syntax_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite replace_rename in PHT.
  assert (HS0:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Shift [k;binary (tag (binder_mode lam)) a b;s])) by (rewrite binder_mode_tag;exact HS).
  pose proof (ArithmeticShiftNodeView.node_view G (binder_mode lam) (syntax_bound P) (syntax_table P) k a b s (original_model G P HM) HS0) as HV.
  unfold ArithmeticShiftNodeView.result,ArithmeticShiftNodeView.point in HV;rewrite binder_mode_tag,binder_mode_next in HV.
  eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula];rewrite binary_rename.
  eapply (binder_value _ (up_parameters 2 P) lam);[apply under;exact PHM|apply under;exact PIA|apply under;exact PIB|
    apply under;exact PHA|apply under;exact PHX|apply under;exact PHB| | |apply under;exact PHI|].
  - eapply and_left;eapply and_right;apply here.
  - eapply and_right;eapply and_right;apply here.
  - eapply transport;[|apply under;exact PHT].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
Definition application_shifted G P r n E F f u f' u' k s v w (HM:derives G (conditions P))
  (IF:derives G (at_code P f)) (IU:derives G (at_code P u))
  (HF:derives G (replace P r n E f f')) (HU:derives G (replace P r n E u u'))
  (HI:derives G (inserted P k E F))
  (HA:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;f';u';v]))
  (HS:derives G (shifted P k (binary TApp f u) s)) (HT:derives G (replace P r n F s w)) : derives G (Eq v w).
Proof.
  pose proof (push 2 (syntax_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
  pose proof (push 2 (syntax_bound P) G _ IF) as PIF;unfold raise in PIF;rewrite at_rename in PIF.
  pose proof (push 2 (syntax_bound P) G _ IU) as PIU;unfold raise in PIU;rewrite at_rename in PIU.
  pose proof (push 2 (syntax_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite replace_rename in PHF.
  pose proof (push 2 (syntax_bound P) G _ HU) as PHU;unfold raise in PHU;rewrite replace_rename in PHU.
  pose proof (push 2 (syntax_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
  pose proof (push 2 (syntax_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite fact_rename in PHA;cbn [map] in PHA.
  pose proof (push 2 (syntax_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite replace_rename in PHT.
  pose proof (ArithmeticShiftNodeView.node_view G AppNode (syntax_bound P) (syntax_table P) k f u s (original_model G P HM) HS) as HV.
  unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula].
  eapply (ArithmeticReplaceShiftApplication.application_value _ (up_parameters 2 P));[apply under;exact PHM|
    apply under;exact PIF|apply under;exact PIU|apply under;exact PHF|apply under;exact PHU| | |
    apply under;exact PHI|apply under;exact PHA|].
  - eapply and_left;eapply and_right;apply here.
  - eapply and_right;eapply and_right;apply here.
  - eapply transport;[|apply under;exact PHT].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
End ArithmeticReplaceShiftNodes.
Print Assumptions ArithmeticReplaceShiftNodes.binder_shifted.
Print Assumptions ArithmeticReplaceShiftNodes.application_shifted.
