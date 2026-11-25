(** Input-shift coherence for actual sort and variable replacement. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticHereditaryProgram ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax ArithmeticReplaceShiftOperations ArithmeticOperationLeaves ArithmeticHereditaryFunctionLeaves ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax.
Module ArithmeticReplaceShiftLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticReplaceShiftSetup.ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax.ArithmeticReplaceShiftSyntax ArithmeticReplaceShiftOperations.ArithmeticReplaceShiftOperations.
Definition sort_value G P r n F k a s v (HM:derives G (conditions P))
  (HS:derives G (shifted P k (unary TSort a) s)) (HT:derives G (replace P r n F s v)) :
  derives G (Eq (unary TSort a) v).
Proof.
  pose proof (ArithmeticOperationLeaves.shift_sort_value G (syntax_bound P) (syntax_table P) (Succ (syntax_bound P)) k a s (original_model G P HM) HS) as HE.
  eapply (ArithmeticHereditaryFunctionLeaves.sort_value G (function_parameters P));[exact (function_conditions G P HM)|].
  eapply transport;[|exact HT];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
Definition variable_value G P r n E F a i u k s v (HM:derives G (conditions P))
  (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
  (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
  (HS:derives G (shifted P k (unary TVar a) s)) (HI:derives G (inserted P k E F))
  (HT:derives G (replace P r n F s v)) : derives G (Eq u v).
Proof.
  pose proof (shift_field G P k (unary TVar a) s 0 HM HS) as BK.
  pose proof (worker_field G P r n F s v 2 HT) as BF.
  pose proof (push 2 (syntax_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
  pose proof (push 2 (syntax_bound P) G _ HN) as PHN;unfold raise in PHN;rewrite fact_rename in PHN;cbn [map] in PHN.
  pose proof (push 2 (syntax_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite fact_rename in PHG;cbn [map] in PHG.
  pose proof (push 2 (syntax_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
  pose proof (push 2 (syntax_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite replace_rename in PHT.
  pose proof (push 2 (syntax_bound P) G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula] in PBK.
  pose proof (push 2 (syntax_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF.
  pose proof (ArithmeticShiftIndexView.variable_view G (syntax_bound P) (syntax_table P) k a i s (original_model G P HM) HN HS) as HV.
  unfold ArithmeticShiftIndexViewSyntax.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula].
  eapply (ArithmeticHereditaryFunctionLeaves.variable_value _ (lookup_parameters (up_parameters 2 P)));
    [eapply lookup_conditions;apply under;exact PHM| | |].
  - eapply and_left;eapply and_right;apply here.
  - eapply (lookup_bump _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PBK|apply under;exact PBF|
      apply under;exact PHI|apply under;exact PHG|].
    eapply and_right;eapply and_right;apply here.
  - eapply (export _ (up_parameters 2 P));[apply under;exact PHM|].
    eapply transport;[|apply under;exact PHT].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
End ArithmeticReplaceShiftLeaves.
Print Assumptions ArithmeticReplaceShiftLeaves.variable_value.
