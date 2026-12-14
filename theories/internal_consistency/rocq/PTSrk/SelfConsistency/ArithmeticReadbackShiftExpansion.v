(** An expansion shifts its original intermediate term once, within
    the fixed carrier, and uses that actual witness on both recursive edges. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticShiftOutputSyntax ArithmeticWeakReadbackConstructors.
Module ArithmeticReadbackShiftExpansion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Import ArithmeticFormulaActions.ArithmeticFormulaActions.
Definition with_middle G P n k t w u d v a b c
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HP:derives G (one_at WeakRead P w))
  (HR:derives G (one_at NormalRead P d))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;t;w;u]))
  (HG:derives G (fact (src_aux P) (Succ (src_bound P)) (slot ReadN) [n;u;d;v]))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b]))
  (HW:derives G (Le (query ReadN [Succ n;a;binary CConversion w d;b]) (out_aux_bound P)))
  (HC:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;c])) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot ReadN) [Succ n;a;binary CConversion w d;b]).
Proof.
  eapply ArithmeticWeakReadbackConstructors.expand;[exact (target_auxiliary G P HM)| | |exact HW].
  - eapply (use_one _ WeakRead P);[exact HP|exact (source_shift_bound G P HM)|exact HK|exact HF|exact HA|exact HC].
  - eapply (use_one _ NormalRead P);[exact HR|exact (source_shift_bound G P HM)|exact HK|exact HG|exact HC|exact HB].
Defined.
Definition expansion_complete G P n k t w u d v a b
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HP:derives G (one_at WeakRead P w))
  (HR:derives G (one_at NormalRead P d))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;t;w;u]))
  (HG:derives G (fact (src_aux P) (Succ (src_bound P)) (slot ReadN) [n;u;d;v]))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b]))
  (HW:derives G (Le (query ReadN [Succ n;a;binary CConversion w d;b]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot ReadN) [Succ n;a;binary CConversion w d;b]).
Proof.
  pose proof (new_shift G WeakRead true P n k t w u HM HK HF) as HC.
  pose proof (renaming _ _ Datatypes.S HM) as PHM. rewrite conditions_rename in PHM.
  pose proof (renaming _ _ Datatypes.S HK) as PHK.
  pose proof (renaming _ _ Datatypes.S HP) as PHP. rewrite one_rename in PHP.
  pose proof (renaming _ _ Datatypes.S HR) as PHR. rewrite one_rename in PHR.
  pose proof (renaming _ _ Datatypes.S HF) as PHF. rewrite fact_rename in PHF;cbn [map rename_term] in PHF.
  pose proof (renaming _ _ Datatypes.S HG) as PHG. rewrite fact_rename in PHG;cbn [map rename_term] in PHG.
  pose proof (renaming _ _ Datatypes.S HA) as PHA. rewrite fact_rename in PHA;cbn [map rename_term] in PHA.
  pose proof (renaming _ _ Datatypes.S HB) as PHB. rewrite fact_rename in PHB;cbn [map rename_term] in PHB.
  pose proof (renaming _ _ Datatypes.S HW) as PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite binary_rename in PHW.
  eapply ex_elim;[exact HC|].
  unfold shift_formula;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
  eapply (with_middle _ (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHP|apply under;exact PHR|apply under;exact PHF|apply under;exact PHG|apply under;exact PHA|apply under;exact PHB|apply under;exact PHW|].
  eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticReadbackShiftExpansion.
Print Assumptions ArithmeticReadbackShiftExpansion.expansion_complete.
