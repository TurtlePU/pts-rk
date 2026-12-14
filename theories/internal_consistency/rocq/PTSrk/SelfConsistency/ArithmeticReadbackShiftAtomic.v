(** The atomic readback wrapper uses its strictly smaller original
    certificate. Its new query is constructed from the transported child. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticPairDeductions ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticReadbackShiftAtomic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition atomic_step G P n k t d v a b (HM:derives G (conditions P))
  (HP:derives G (before (property P) d)) (HK:derives G (Le k n))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b]))
  (HW:derives G (Le (query ReadN [Succ n;a;d;b]) (out_aux_bound P))) :
  branch read_atomic G (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
    (query ReadN [n;t;d;v]) (fact (out_aux P) (Succ (out_aux_bound P)) (slot ReadN) [Succ n;a;d;b]).
Proof.
  pose proof (push 4 (src_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 4 (src_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 4 (src_bound P) G _ HK) as PK.
  pose proof (push 4 (src_bound P) G _ HA) as PA;unfold raise in PA;rewrite fact_rename in PA;cbn [map] in PA.
  pose proof (push 4 (src_bound P) G _ HB) as PB;unfold raise in PB;rewrite fact_rename in PB;cbn [map] in PB.
  pose proof (push 4 (src_bound P) G _ HW) as PW;unfold raise in PW;cbn [rename_formula] in PW;unfold query in PW;rewrite invoke_rename in PW;cbn [map rename_term] in PW.
  unfold branch,raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C read_atomic (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot ReadN) [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;d;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_atomic (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot ReadN) [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;d;v] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C read_atomic (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot ReadN) [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;d;v] 2 eq_refl (here _ _)) as HC;
    pose proof (argument C read_atomic (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot ReadN) [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;d;v] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C read_atomic (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query ReadN [n;t;d;v]) 0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HF
  end.
  cbn [nth] in Hscope,HI,HC,HO.
  eapply (transport _ _ _ _ [Succ (Var 0);up 4 a;unary CVar (Var 2);up 4 b]).
  - split;[apply successor;exact Hscope|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
  - eapply ArithmeticReadbackConstructors.atomic;[exact (target_auxiliary _ (up_parameters 4 P) (under _ _ _ PM))| |].
    + eapply (use_one _ AtomicRead (up_parameters 4 P)).
      * eapply prior_one;[apply under;exact PP|eapply right_equality;[exact HC|apply right_bound]].
      * exact (source_shift_bound _ (up_parameters 4 P) (under _ _ _ PM)).
      * eapply right_equality;[apply symmetry;exact Hscope|apply under;exact PK].
      * exact HF.
      * eapply transport;[|apply under;exact PA].
        split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
      * eapply transport;[|apply under;exact PB].
        split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]].
    + eapply left_equality;[apply symmetry;apply call_equal|apply under;exact PW].
      split;[apply successor;exact Hscope|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticReadbackShiftAtomic.
Print Assumptions ArithmeticReadbackShiftAtomic.atomic_step.
