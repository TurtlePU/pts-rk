(** Every literal readback clause preserves an already-normal input.
    Expansion is impossible; the atomic wrapper reuses the atomic case proof
    without invoking induction at the same source code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHornProofs ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax ArithmeticReadbackLeafSteps ArithmeticNormalReadSyntax ArithmeticNormalReadNodes
  ArithmeticNormalReadAtomicInput ArithmeticNormalWeakExclusion.
Module ArithmeticNormalReadSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticNormalReadSyntax.ArithmeticNormalReadSyntax.
Definition atomic_step G V R m T n t d u (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property ReadIdentity V T (Succ V)) t))
  (HF:derives G (fact T (Succ V) AtomicNormal [n;t]))
  (HK:derives G (fact T (Succ V) ReadA [n;t;d;u])) : derives G (Eq t u).
Proof.
  eapply cases;[|exact HM|exact HK].
  split;[apply (ArithmeticReadbackLeafSteps.copied _ false)|].
  split;[apply (ArithmeticReadbackLeafSteps.copied _ true)|].
  split;[exact (ArithmeticNormalReadNodes.node_step G PiNode V R m T n t d u HM HP HF)|].
  split;[exact (ArithmeticNormalReadNodes.node_step G AppNode V R m T n t d u HM HP HF)|exact tt].
Defined.
Definition atomic_branch G V R m T n t d u (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property ReadIdentity V T (Succ V)) t))
  (HF:derives G (fact T (Succ V) Normal [n;t])) :
  branch read_atomic G V R m T (Succ V) (query ReadN [n;t;d;u]) (Eq t u).
Proof.
  pose proof (push 4 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 4 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 4 V G _ HF) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal;cbn [map] in Hnormal.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;d;u] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;d;u] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;d;u] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C read_atomic R m T (Succ V) (query ReadN [n;t;d;u])
      0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
    assert (HA:derives C (fact (up 4 T) (Succ (up 4 V)) ReadA [up 4 n;up 4 t;Var 2;Var 3])) by
      (eapply transport;[|exact HC];split;[exact Hscope|split;[exact HI|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]])
  end.
  eapply transitivity;[|exact HO].
  eapply atomic_step;[apply under;exact Hmodel|apply under;exact Hprior| |exact HA].
  eapply ArithmeticNormalReadAtomicInput.atomic_input;
    [apply under;exact Hmodel|apply under;exact Hnormal|exact HA].
Defined.
Definition expansion_impossible G V R m T n t d u (HM:derives G (model V R m T (Succ V)))
  (HF:derives G (fact T (Succ V) Normal [n;t])) :
  branch read_expand G V R m T (Succ V) (query ReadN [n;t;d;u]) (Eq t u).
Proof.
  pose proof (push 6 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 6 V G _ HF) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal;cbn [map] in Hnormal.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C read_expand R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;d;u] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_expand R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;d;u] 1 eq_refl (here _ _)) as HI;
    pose proof (recursive_premise C read_expand R m T (Succ V) (query ReadN [n;t;d;u])
      0 (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HC
  end.
  eapply (ArithmeticNormalWeakExclusion.normal_no_weak _ true);
    [apply under;exact Hmodel| |exact HC].
  eapply transport;[|apply under;exact Hnormal].
  split;[apply symmetry;exact Hscope|split;[apply symmetry;exact HI|exact tt]].
Defined.
Definition normal_step G V R m T n t d u (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property ReadIdentity V T (Succ V)) t))
  (HF:derives G (fact T (Succ V) Normal [n;t]))
  (HK:derives G (fact T (Succ V) ReadN [n;t;d;u])) : derives G (Eq t u).
Proof.
  eapply cases;[|exact HM|exact HK].
  split;[exact (atomic_branch G V R m T n t d u HM HP HF)|].
  split;[exact (ArithmeticNormalReadNodes.node_step G LamNode V R m T n t d u HM HP HF)|].
  split;[exact (expansion_impossible G V R m T n t d u HM HF)|exact tt].
Defined.
End ArithmeticNormalReadSteps.
Print Assumptions ArithmeticNormalReadSteps.atomic_step.
Print Assumptions ArithmeticNormalReadSteps.normal_step.
