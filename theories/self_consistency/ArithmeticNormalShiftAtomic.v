(** Atomic normality is preserved by Shift using only smaller source
    normality premises. The lambda source alternative is internally impossible. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalInversion ArithmeticNormalCallBounds
  ArithmeticNormalShiftSyntax ArithmeticNormalShiftLeaves ArithmeticNormalShiftNodes ArithmeticBinaryConstructors.
Module ArithmeticNormalShiftAtomic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticNormalInversion.ArithmeticNormalInversion
  ArithmeticNormalCallBounds.ArithmeticNormalCallBounds ArithmeticNormalShiftSyntax.ArithmeticNormalShiftSyntax
  ArithmeticNormalShiftLeaves.ArithmeticNormalShiftLeaves ArithmeticNormalShiftNodes.ArithmeticNormalShiftNodes
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition lambda_impossible G V W R T n k t u B (HM:derives G (model V R (Succ W) T (Succ V)))
  (HN:derives G (fact T (Succ V) AtomicNormal [n;t])) :
  branch (clause LamNode) G W R (Succ W) (invoke Shift [k;t;u]) B.
Proof.
  pose proof (push 5 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 W G _ HN) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal;cbn [map] in Hnormal.
  unfold branch;apply false_elim.
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx (clause LamNode) R (Succ W) Shift
      [Var 0;binary TLam (Var 1) (Var 2);binary TLam (Var 3) (Var 4)] [k;t;u] 1
      (head_exact LamNode) (here _ _)) as HI
  end.
  eapply atomic_no_lambda;[apply under;exact Hmodel|].
  eapply transport;[|apply under;exact Hnormal].
  split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]].
Defined.
Definition atomic_step G V W R T n k t u
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HP:derives G (before (property V W R T) t))
  (HN:derives G (fact T (Succ V) AtomicNormal [n;t]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ W) Shift [k;t;u]))
  (HB:derives G (Le (invoke Scope [Succ n;u]) W)) (HC:derives G (Le (both_head (Succ n) u) V)) :
  derives G (fact T (Succ V) AtomicNormal [Succ n;u]).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [shift_sort;shift_below;shift_above;clause PiNode;clause LamNode;clause AppNode]
    G W R (Succ W) (invoke Shift [k;t;u]) (fact T (Succ V) AtomicNormal [Succ n;u])).
  split;[exact (leaf_step G shift_sort [Var 0;unary TSort (Var 1);unary TSort (Var 1)] false
    (Var 1) (Var 1) V W R T n k t u eq_refl eq_refl eq_refl HL HM HN HF HB HC)|].
  split;[exact (leaf_step G shift_below [Var 0;unary TVar (Var 1);unary TVar (Var 1)] true
    (Var 1) (Var 1) V W R T n k t u eq_refl eq_refl eq_refl HL HM HN HF HB HC)|].
  split;[exact (leaf_step G shift_above [Var 0;unary TVar (Var 1);unary TVar (Var 3)] true
    (Var 1) (Var 3) V W R T n k t u eq_refl eq_refl eq_refl HL HM HN HF HB HC)|].
  split;[exact (node_step G PiNode V W R T n k t u HM HP HN HB HC)|].
  split;[exact (lambda_impossible G V W R T n k t u _ HM HN)|].
  split;[exact (node_step G AppNode V W R T n k t u HM HP HN HB HC)|exact tt].
Defined.
End ArithmeticNormalShiftAtomic.
Print Assumptions ArithmeticNormalShiftAtomic.atomic_step.
