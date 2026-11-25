(** The literal beta clause retains all original certificate and scope guards while constructing its shifted Substitute fact. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticPairDeductions ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticWeakShiftBeta.
Module ArithmeticWeakShiftBetaStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticPairDeductions.ArithmeticPairDeductions
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition beta_step G P n k t d v a b
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b]))
  (HW:derives G (Le (query WeakTarget [Succ n;a;d;b]) (out_aux_bound P))) :
  branch target_beta G (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
    (query WeakTarget [n;t;d;v]) (fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [Succ n;a;d;b]).
Proof.
  pose proof (push 7 (src_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
  pose proof (push 7 (src_bound P) G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 7 (src_bound P) G _ HA) as PHA;unfold raise in PHA. rewrite fact_rename in PHA;cbn [map] in PHA.
  pose proof (push 7 (src_bound P) G _ HB) as PHB;unfold raise in PHB. rewrite fact_rename in PHB;cbn [map] in PHB.
  pose proof (push 7 (src_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW.
  unfold branch,raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;v] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;v] 2 eq_refl (here _ _)) as HC;
    pose proof (argument C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;v] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;v]) 0 (slot NShape) [Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HD;
    pose proof (recursive_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;v]) 1 (slot NShape) [Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HE;
    pose proof (external_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;v]) 0 Scope [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HSa;
    pose proof (external_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;v]) 1 Scope [Succ (Var 0);Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HSb;
    pose proof (external_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;v]) 2 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HSu;
    pose proof (external_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;v]) 3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as Hsub;
    pose proof (external_premise C target_beta (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;v]) 4 Scope [Var 0;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HSv
  end.
  cbn [nth] in Hscope,HI,HC,HO.
  eapply (transport _ _ _ _ [Succ (Var 0);up 7 a;binary SContract (Var 4) (Var 5);up 7 b]).
  - split;[apply successor;exact Hscope|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
  - eapply (ArithmeticWeakShiftBeta.beta_complete _ (up_parameters 7 P)).
    + apply under;exact PHM.
    + eapply right_equality;[apply symmetry;exact Hscope|apply under;exact PHK].
    + exact HD.
    + exact HE.
    + exact HSa.
    + exact HSb.
    + exact HSu.
    + exact Hsub.
    + exact HSv.
    + eapply transport;[|apply under;exact PHB].
      split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]].
    + eapply transport;[|apply under;exact PHA].
      split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
    + eapply left_equality;[apply symmetry;apply call_equal|apply under;exact PHW].
      split;[apply successor;exact Hscope|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticWeakShiftBetaStep.
Print Assumptions ArithmeticWeakShiftBetaStep.beta_step.
