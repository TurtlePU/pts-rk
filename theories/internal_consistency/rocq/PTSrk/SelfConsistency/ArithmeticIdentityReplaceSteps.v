(** All literal normal/atomic clauses construct identity replacement.
    The wrapper reuses the atomic case proof at the same source code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
  ArithmeticBinaryConstructors ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases ArithmeticNormalConstructors ArithmeticNormalViews
  ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceNodes ArithmeticIdentityReplaceLeaves.
Module ArithmeticIdentityReplaceSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticIdentityReplaceSetup.ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax.ArithmeticIdentityReplaceSyntax.
Definition node_value G q P r n E a b (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HP:derives G (before (property P) (binary (tag q) a b)))
  (HN:derives G (normal (ArithmeticReadbackNodeCases.normal q) P n (binary (tag q) a b))) (HI:derives G (identity P n E)) :
  derives G (result P r n E (binary (tag q) a b)).
Proof. destruct q;[exact (ArithmeticIdentityReplaceNodes.binder_value G false P r n E a b HM HR HP HN HI)|
  exact (ArithmeticIdentityReplaceNodes.binder_value G true P r n E a b HM HR HP HN HI)|
  exact (ArithmeticIdentityReplaceNodes.application_value G P r n E a b HM HR HP HN HI)]. Defined.
Definition node_step G q P r n E t (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HP:derives G (before (property P) t))
  (HN:derives G (normal (ArithmeticReadbackNodeCases.normal q) P n t)) (HI:derives G (identity P n E)) :
  branch (ArithmeticNormalConstructors.node_clause q) G (normal_bound P) (syntax_table P) (Succ (syntax_bound P))
    (normal_table P) (Succ (normal_bound P)) (query (normal_op (ArithmeticReadbackNodeCases.normal q)) [n;t]) (result P r n E t).
Proof.
  pose proof (push 3 (normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 3 (normal_bound P) G _ HR) as PR;unfold raise in PR;cbn [rename_formula] in PR.
  pose proof (push 3 (normal_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 3 (normal_bound P) G _ HN) as PN;unfold raise in PN;rewrite normal_rename in PN.
  pose proof (push 3 (normal_bound P) G _ HI) as PI;unfold raise in PI;rewrite identity_rename in PI.
  unfold branch;rewrite ArithmeticNormalViews.node_size;unfold raise;rewrite result_rename.
  match goal with |-derives ?C _=>pose proof (argument C (ArithmeticNormalConstructors.node_clause q)
    (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (slot (normal_op (ArithmeticReadbackNodeCases.normal q)))
    [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 1 ltac:(destruct q;reflexivity) (here _ _)) as HT end.
  cbn [nth] in HT;rewrite ArithmeticNormalViews.node_size in HT.
  eapply transport;[|eapply (node_value _ q (up_parameters 3 P));[relax PM|relax PR| | |relax PI]].
  - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HT|split;[exact HT|exact tt]]]]].
  - eapply before_equal;[apply symmetry;exact HT|relax PP].
  - eapply transport;[|relax PN];split;[apply eq_reflexivity|split;[apply symmetry;exact HT|exact tt]].
Defined.
Definition atomic_step G P r n E t (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HP:derives G (before (property P) t)) (HN:derives G (normal false P n t)) (HI:derives G (identity P n E)) :
  derives G (result P r n E t).
Proof.
  eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model G P HM)|exact HN].
  split;[exact (ArithmeticIdentityReplaceLeaves.leaf_step G false P r n E t HM HR HN HI)|].
  split;[exact (ArithmeticIdentityReplaceLeaves.leaf_step G true P r n E t HM HR HN HI)|].
  split;[exact (node_step G PiNode P r n E t HM HR HP HN HI)|].
  split;[exact (node_step G AppNode P r n E t HM HR HP HN HI)|exact tt].
Defined.
Definition atomic_branch G P r n E t (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HP:derives G (before (property P) t)) (HI:derives G (identity P n E)) :
  branch normal_atomic G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
    (query Normal [n;t]) (result P r n E t).
Proof.
  pose proof (push 2 (normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 2 (normal_bound P) G _ HR) as PR;unfold raise in PR;cbn [rename_formula] in PR.
  pose proof (push 2 (normal_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 2 (normal_bound P) G _ HI) as PI;unfold raise in PI;rewrite identity_rename in PI.
  unfold branch,raise;rewrite result_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C normal_atomic (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
      (slot Normal) [Var 0;Var 1] [n;t] 0 eq_refl (here _ _)) as HC;
    pose proof (argument C normal_atomic (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
      (slot Normal) [Var 0;Var 1] [n;t] 1 eq_refl (here _ _)) as HT;
    pose proof (recursive_premise C normal_atomic (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
      (query Normal [n;t]) 0 (slot AtomicNormal) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HF end.
  eapply atomic_step;[relax PM|relax PR|relax PP| |relax PI].
  eapply transport;[|exact HF];split;[exact HC|split;[exact HT|exact tt]].
Defined.
Definition normal_step G P r n E t (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HP:derives G (before (property P) t)) (HN:derives G (normal true P n t)) (HI:derives G (identity P n E)) :
  derives G (result P r n E t).
Proof.
  eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model G P HM)|exact HN].
  split;[exact (atomic_branch G P r n E t HM HR HP HI)|].
  split;[exact (node_step G LamNode P r n E t HM HR HP HN HI)|exact tt].
Defined.
End ArithmeticIdentityReplaceSteps.
Print Assumptions ArithmeticIdentityReplaceSteps.normal_step.
