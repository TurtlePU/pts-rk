(** Original Scope clauses discharge every construction step, retaining
    their actual Natural facts, cutoff guards and annotated children. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornProofs
  ArithmeticGroundHornSyntax ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors
  ArithmeticScopeClauseViews ArithmeticOffsetShiftProgram ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftTotalitySyntax
  ArithmeticOffsetShiftTotalityLeaves ArithmeticOffsetShiftTotalityNodes.
Module ArithmeticOffsetShiftTotalitySteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors
  ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticOffsetShiftEnvelopes.ArithmeticOffsetShiftEnvelopes
  ArithmeticOffsetShiftOutputSyntax.ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftTotalitySyntax.ArithmeticOffsetShiftTotalitySyntax.
Definition leaf_step G variable B S W R T d n k t
  (MS:derives G (model B S (Succ B))) (MR:derives G (model W R (Succ W))) (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HK:derives G (Le k n))
  (HF:derives G (fact S (Succ B) Scope [n;t])) :
  branch (leaf_clause variable) G B S (Succ B) (invoke Scope [n;t]) (certificate W T d n k t).
Proof.
  pose proof (push 3 B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push 3 B G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR.
  pose proof (push 3 B G _ MT) as PMT;unfold raise in PMT;rewrite ArithmeticOffsetShiftProgram.model_rename in PMT.
  pose proof (push 3 B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  pose proof (push 3 B G _ HD) as PHD.
  pose proof (push 3 B G _ HK) as PHK.
  pose proof (push 3 B G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map] in PHF.
  unfold branch;rewrite leaf_size;unfold raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (leaf_clause variable) S (Succ B) Scope [Var 0;unary (leaf_tag variable) (Var 1)]
      [n;t] 0 (leaf_head variable) (here _ _)) as HL;
    pose proof (argument C (leaf_clause variable) S (Succ B) Scope [Var 0;unary (leaf_tag variable) (Var 1)]
      [n;t] 1 (leaf_head variable) (here _ _)) as HI;
    pose proof (leaf_natural C variable S (Succ B) (invoke Scope [n;t]) (here _ _)) as Hnum;
    pose proof (leaf_guard C variable S (Succ B) (invoke Scope [n;t]) (here _ _)) as Hguard
  end.
  rewrite leaf_size in HL,HI;cbn [nth] in HL,HI.
  match goal with |-derives ?C _=>assert (Hscope:derives C (fact (up 3 S) (Succ (up 3 B)) Scope
    [up 3 n;unary (leaf_tag variable) (Var 1)])) end.
  - eapply transport;[|apply under;exact PHF].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]].
  - eapply input_equal;[exact HI|].
    destruct variable.
    + eapply ArithmeticOffsetShiftTotalityLeaves.variable;[apply under;exact PMS|apply under;exact PMR|apply under;exact PMT|apply under;exact PHC|apply under;exact PHD|
        apply under;exact PHK|exact Hnum|exact Hscope|].
      eapply right_equality;[exact HL|exact Hguard].
    + eapply (ArithmeticOffsetShiftTotalityLeaves.copy _ false);[apply under;exact PMS|apply under;exact PMR|apply under;exact PMT|apply under;exact PHC|apply under;exact PHD|
        apply under;exact PHK|exact Hnum|exact Hscope|apply eq_reflexivity].
Defined.
Definition node_step G q B S W R T d n k t
  (MS:derives G (model B S (Succ B))) (MR:derives G (model W R (Succ W))) (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HP:derives G (before (property B S W T d) t)) (HK:derives G (Le k n))
  (HF:derives G (fact S (Succ B) Scope [n;t])) :
  branch (node_clause q) G B S (Succ B) (invoke Scope [n;t]) (certificate W T d n k t).
Proof.
  pose proof (push 3 B G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR.
  pose proof (push 3 B G _ MT) as PMT;unfold raise in PMT;rewrite ArithmeticOffsetShiftProgram.model_rename in PMT.
  pose proof (push 3 B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  pose proof (push 3 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
  pose proof (push 3 B G _ HD) as PHD.
  pose proof (push 3 B G _ HK) as PHK.
  pose proof (push 3 B G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map] in PHF.
  unfold branch;rewrite node_size;unfold raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (node_clause q) S (Succ B) Scope [Var 0;binary (tag q) (Var 1) (Var 2)]
      [n;t] 0 (node_head q) (here _ _)) as HL;
    pose proof (argument C (node_clause q) S (Succ B) Scope [Var 0;binary (tag q) (Var 1) (Var 2)]
      [n;t] 1 (node_head q) (here _ _)) as HI;
    pose proof (first_scope C q S (Succ B) (invoke Scope [n;t]) (here _ _)) as HA;
    pose proof (second_scope C q S (Succ B) (invoke Scope [n;t]) (here _ _)) as HB
  end.
  rewrite node_size in HL,HI;cbn [nth] in HL,HI.
  eapply input_equal;[exact HI|].
  eapply ArithmeticOffsetShiftTotalityNodes.node_total;[apply under;exact PMT|apply under;exact PHC|apply under;exact PHD|apply under;exact PHK| | |].
  - eapply transport;[|apply under;exact PHF].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]].
  - eapply use_at;[eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HI|apply first_bound]]|
      apply under;exact PHK|].
    eapply two_equal;[exact HL|apply eq_reflexivity|exact HA].
  - eapply use_at;[eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HI|apply second_bound]]| |].
    + destruct q;cbn [next];try apply successor_monotone;apply under;exact PHK.
    + eapply two_equal;[apply next_equal;exact HL|apply eq_reflexivity|exact HB].
Defined.
End ArithmeticOffsetShiftTotalitySteps.
Print Assumptions ArithmeticOffsetShiftTotalitySteps.leaf_step.
Print Assumptions ArithmeticOffsetShiftTotalitySteps.node_step.
