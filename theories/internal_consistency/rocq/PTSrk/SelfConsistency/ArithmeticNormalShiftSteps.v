(** General normal forms are preserved by Shift. Non-lambda source
    constructors use the proved atomic step at the same source code; the
    lambda constructor uses only the already smaller child invariants. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticClauseArguments ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticNormalConstructors ArithmeticNormalAtomicView ArithmeticNormalCallBounds ArithmeticNormalShiftSyntax
  ArithmeticNormalShiftAtomic ArithmeticNormalShiftNodes ArithmeticBinaryConstructors.
Module ArithmeticNormalShiftSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
  ArithmeticNormalShiftSyntax.ArithmeticNormalShiftSyntax ArithmeticNormalShiftAtomic.ArithmeticNormalShiftAtomic
  ArithmeticNormalShiftNodes.ArithmeticNormalShiftNodes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition nonlambda_step G c args tag a V W R T n k t u
  (EH:head c=invoke Shift args) (EI:nth 1 args Zero=unary tag a) (HD:tag<>TLam)
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HP:derives G (before (property V W R T) t))
  (HN:derives G (fact T (Succ V) Normal [n;t]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ W) Shift [k;t;u]))
  (HB:derives G (Le (invoke Scope [Succ n;u]) W)) (HC:derives G (Le (both_head (Succ n) u) V)) :
  branch c G W R (Succ W) (invoke Shift [k;t;u]) (fact T (Succ V) Normal [Succ n;u]).
Proof.
  set (m:=local_count c).
  pose proof (push m W G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push m W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push m W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push m W G _ HN) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal;cbn [map] in Hnormal.
  pose proof (push m W G _ HF) as Hshift;unfold raise in Hshift;rewrite ArithmeticCheckerFacts.fact_rename in Hshift;cbn [map] in Hshift.
  pose proof (push m W G _ HB) as Hscopebound;unfold raise in Hscopebound;cbn [rename_formula] in Hscopebound;rewrite invoke_rename in Hscopebound;cbn [map rename_term] in Hscopebound.
  pose proof (push m W G _ HC) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite both_rename in Hbound.
  unfold branch;fold m;unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx c R (Succ W) Shift args [k;t;u] 1 EH (here _ _)) as HI
  end.
  rewrite EI in HI;cbn [nth] in HI;fold m in HI.
  match goal with |-derives ?Ctx _=>
    assert (HA:derives Ctx (fact (up m T) (Succ (up m V)) AtomicNormal [up m n;up m t]))
  end.
  { eapply (transport _ _ _ _ [up m n;unary tag a]);
      [split;[apply eq_reflexivity|split;[exact HI|exact tt]]|].
    eapply ArithmeticNormalAtomicView.normal_atomic;[exact HD|apply under;exact Hmodel|].
    eapply transport;[|apply under;exact Hnormal].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]]. }
  eapply ArithmeticNormalConstructors.atomic;[apply under;exact Hmodel| |].
  - eapply atomic_step;[apply under;exact Hsource|apply under;exact Hmodel|apply under;exact Hprior|
      exact HA|apply under;exact Hshift|apply under;exact Hscopebound|apply under;exact Hbound].
  - eapply transitive;[exact (kind_bound _ true _ _)|apply under;exact Hbound].
Defined.
Definition normal_step G V W R T n k t u
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HP:derives G (before (property V W R T) t))
  (HN:derives G (fact T (Succ V) Normal [n;t]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ W) Shift [k;t;u]))
  (HB:derives G (Le (invoke Scope [Succ n;u]) W)) (HC:derives G (Le (both_head (Succ n) u) V)) :
  derives G (fact T (Succ V) Normal [Succ n;u]).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [shift_sort;shift_below;shift_above;clause PiNode;clause LamNode;clause AppNode]
    G W R (Succ W) (invoke Shift [k;t;u]) (fact T (Succ V) Normal [Succ n;u])).
  split;[exact (nonlambda_step G shift_sort [Var 0;unary TSort (Var 1);unary TSort (Var 1)]
    TSort (Var 1) V W R T n k t u eq_refl eq_refl ltac:(discriminate) HL HM HP HN HF HB HC)|].
  split;[exact (nonlambda_step G shift_below [Var 0;unary TVar (Var 1);unary TVar (Var 1)]
    TVar (Var 1) V W R T n k t u eq_refl eq_refl ltac:(discriminate) HL HM HP HN HF HB HC)|].
  split;[exact (nonlambda_step G shift_above [Var 0;unary TVar (Var 1);unary TVar (Var 3)]
    TVar (Var 1) V W R T n k t u eq_refl eq_refl ltac:(discriminate) HL HM HP HN HF HB HC)|].
  split;[exact (nonlambda_step G (clause PiNode) [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4)]
    TPi (pair_term (Var 1) (Var 2)) V W R T n k t u eq_refl eq_refl ltac:(discriminate) HL HM HP HN HF HB HC)|].
  split;[exact (node_step G LamNode V W R T n k t u HM HP HN HB HC)|].
  split;[exact (nonlambda_step G (clause AppNode) [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4)]
    TApp (pair_term (Var 1) (Var 2)) V W R T n k t u eq_refl eq_refl ltac:(discriminate) HL HM HP HN HF HB HC)|exact tt].
Defined.
End ArithmeticNormalShiftSteps.
Print Assumptions ArithmeticNormalShiftSteps.normal_step.
