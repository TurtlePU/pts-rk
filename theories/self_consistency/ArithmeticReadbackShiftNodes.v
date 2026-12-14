(** Bounded actual Shift views supply the inserted binary children for
    the same original readback certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticReadbackShiftNodeValues.
Module ArithmeticReadbackShiftNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition with_input G q P n k a b da db x y t v aa bb
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HA:derives G (one_at (read_kind (first_normal q)) P da))
  (HB:derives G (one_at NormalRead P db))
  (F1:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (ArithmeticReadbackFunctionSyntax.op (first_normal q))) [n;a;da;x]))
  (F2:derives G (fact (src_aux P) (Succ (src_bound P)) (slot ReadN) [next q n;b;db;y]))
  (IP:derives G (ArithmeticShiftNodeView.point q (shift_table P) (Succ (shift_bound P)) k a b t aa bb))
  (HO:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary (tag q) x y;v]))
  (HW:derives G (Le (query (ArithmeticReadbackFunctionSyntax.op (normal q)) [Succ n;t;binary (certificate_tag q) da db;v]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot (ArithmeticReadbackFunctionSyntax.op (normal q)))
    [Succ n;t;binary (certificate_tag q) da db;v]).
Proof.
  pose proof (ArithmeticShiftNodeView.node_view G q (shift_bound P) (shift_table P) k x y v (insertion_original G P HM) HO) as HV.
  pose proof (push 2 (shift_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
  pose proof (push 2 (shift_bound P) G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 (shift_bound P) G _ HA) as PHA;unfold raise in PHA. rewrite one_rename in PHA.
  pose proof (push 2 (shift_bound P) G _ HB) as PHB;unfold raise in PHB. rewrite one_rename in PHB.
  pose proof (push 2 (shift_bound P) G _ F1) as PF1;unfold raise in PF1. rewrite fact_rename in PF1;cbn [map rename_term] in PF1.
  pose proof (push 2 (shift_bound P) G _ F2) as PF2;unfold raise in PF2. rewrite fact_rename in PF2;cbn [map rename_term] in PF2. rewrite next_rename in PF2.
  pose proof (push 2 (shift_bound P) G _ IP) as PIP;unfold raise in PIP. rewrite ArithmeticShiftNodeView.point_rename in PIP.
  pose proof (push 2 (shift_bound P) G _ HO) as PHO;unfold raise in PHO. rewrite fact_rename in PHO;cbn [map rename_term] in PHO. rewrite binary_rename in PHO.
  pose proof (push 2 (shift_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite binary_rename in PHW.
  unfold ArithmeticShiftNodeView.result in HV;eapply eliminate;[|exact HV].
  unfold raise;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
  eapply (ArithmeticReadbackShiftNodeValues.values_complete _ q (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHA|apply under;exact PHB|apply under;exact PF1|apply under;exact PF2|apply under;exact PIP|apply here|apply under;exact PHW].
Defined.
Definition node_complete G q P n k a b da db x y t v
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HA:derives G (one_at (read_kind (first_normal q)) P da))
  (HB:derives G (one_at NormalRead P db))
  (F1:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (ArithmeticReadbackFunctionSyntax.op (first_normal q))) [n;a;da;x]))
  (F2:derives G (fact (src_aux P) (Succ (src_bound P)) (slot ReadN) [next q n;b;db;y]))
  (HI:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary (tag q) a b;t]))
  (HO:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary (tag q) x y;v]))
  (HW:derives G (Le (query (ArithmeticReadbackFunctionSyntax.op (normal q)) [Succ n;t;binary (certificate_tag q) da db;v]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot (ArithmeticReadbackFunctionSyntax.op (normal q)))
    [Succ n;t;binary (certificate_tag q) da db;v]).
Proof.
  pose proof (ArithmeticShiftNodeView.node_view G q (shift_bound P) (shift_table P) k a b t (insertion_original G P HM) HI) as HV.
  pose proof (push 2 (shift_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
  pose proof (push 2 (shift_bound P) G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 (shift_bound P) G _ HA) as PHA;unfold raise in PHA. rewrite one_rename in PHA.
  pose proof (push 2 (shift_bound P) G _ HB) as PHB;unfold raise in PHB. rewrite one_rename in PHB.
  pose proof (push 2 (shift_bound P) G _ F1) as PF1;unfold raise in PF1. rewrite fact_rename in PF1;cbn [map rename_term] in PF1.
  pose proof (push 2 (shift_bound P) G _ F2) as PF2;unfold raise in PF2. rewrite fact_rename in PF2;cbn [map rename_term] in PF2. rewrite next_rename in PF2.
  pose proof (push 2 (shift_bound P) G _ HI) as PHI;unfold raise in PHI. rewrite fact_rename in PHI;cbn [map rename_term] in PHI. rewrite binary_rename in PHI.
  pose proof (push 2 (shift_bound P) G _ HO) as PHO;unfold raise in PHO. rewrite fact_rename in PHO;cbn [map rename_term] in PHO. rewrite binary_rename in PHO.
  pose proof (push 2 (shift_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite binary_rename in PHW.
  unfold ArithmeticShiftNodeView.result in HV;eapply eliminate;[|exact HV].
  unfold raise;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
  eapply (with_input _ q (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHA|apply under;exact PHB|apply under;exact PF1|apply under;exact PF2|apply here|apply under;exact PHO|apply under;exact PHW].
Defined.
End ArithmeticReadbackShiftNodes.
Print Assumptions ArithmeticReadbackShiftNodes.node_complete.
