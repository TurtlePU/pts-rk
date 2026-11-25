(** Atomic-readback clauses exclude weak steps. Only the application case
    recurses, through its strictly smaller function input. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticNormalizedInversion ArithmeticQueryPairSyntax ArithmeticAtomicWeakView.
Module ArithmeticAtomicWeakSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalizedInversion.ArithmeticNormalizedInversion ArithmeticQueryPairSyntax.ArithmeticQueryPairSyntax
  ArithmeticAtomicWeakView.ArithmeticAtomicWeakView.
Definition leaf_step G r args tag payload V R m T k x d e u v
  (EH:head (body r)=query ReadA args) (EF:nth 1 args Zero=unary tag payload) (ET:weak_cases tag=[])
  (HM:derives G (model V R m T (Succ V)))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;x;e;v])) :
  branch r G V R m T (Succ V) (query ReadA [k;x;d;u]) Bot.
Proof.
  pose proof (push (local_count (body r)) V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push (local_count (body r)) V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch.
  match goal with |-derives ?C _=>
    pose proof (argument C r R m T (Succ V) (slot ReadA) args [k;x;d;u] 1 EH (here _ _)) as HI;
    assert (HT:derives C (ArithmeticNormalizedFacts.fact (up (local_count (body r)) T)
      (up (local_count (body r)) (Succ V)) WeakTarget
      [up (local_count (body r)) k;unary tag payload;up (local_count (body r)) e;up (local_count (body r)) v]))
  end.
  { rewrite EF in HI;cbn [nth] in HI.
    eapply transport;[|apply under;exact Hother].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]. }
  match goal with |-derives ?C _=>
    pose proof (weak_invert C tag (up (local_count (body r)) V) (up (local_count (body r)) R)
      (up (local_count (body r)) m) (up (local_count (body r)) T) (up (local_count (body r)) (Succ V))
      (up (local_count (body r)) k) payload (up (local_count (body r)) e) (up (local_count (body r)) v)
      (under _ _ _ Hmodel) HT) as H
  end.
  rewrite ET in H;exact H.
Defined.
Definition application_step G V R m T k x d e u v (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property Source ReadA WeakTarget Exclusion V T (Succ V)) x))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;x;e;v])) :
  branch read_application G V R m T (Succ V) (query ReadA [k;x;d;u]) Bot.
Proof.
  pose proof (push 7 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 7 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 7 V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch.
  match goal with |-derives ?C _=>
    pose proof (argument C read_application R m T (Succ V) (slot ReadA)
      [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)]
      [k;x;d;u] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_application R m T (Succ V) (slot ReadA)
      [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)]
      [k;x;d;u] 1 eq_refl (here _ _)) as HI;
    pose proof (recursive_premise C read_application R m T (Succ V) (query ReadA [k;x;d;u])
      0 (slot ReadA) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  cbn [nth] in Hscope,HI.
  eapply exclude_application;[apply under;exact Hmodel| |exact HS|].
  - eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply first_bound]].
  - eapply transport;[|apply under;exact Hother].
    split;[apply symmetry;exact Hscope|split;[apply symmetry;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticAtomicWeakSteps.
Print Assumptions ArithmeticAtomicWeakSteps.leaf_step.
Print Assumptions ArithmeticAtomicWeakSteps.application_step.
