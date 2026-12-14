(** Original Scope constructors for the literal normal/atomic clauses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticScopeConstructors ArithmeticModelCarrier ArithmeticFactTransport
  ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases
  ArithmeticNormalConstructors ArithmeticNormalViews ArithmeticAuxiliaryScopeSyntax.
Module ArithmeticNormalScopeClauses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
  ArithmeticAuxiliaryScopeSyntax.ArithmeticAuxiliaryScopeSyntax.
Definition leaf_step G variable V B W R T U n t (HC:derives G (Le B W))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W))) :
  branch (ArithmeticNormalConstructors.leaf_clause variable) G V R (Succ B) T (Succ V) (query AtomicNormal [n;t])
    (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof.
  pose proof (push 2 V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity.
  pose proof (push 2 V G _ HR) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 2 V G _ HU) as Htarget;unfold raise in Htarget;rewrite ArithmeticCheckerFacts.model_rename in Htarget.
  unfold branch;rewrite ArithmeticNormalViews.leaf_size;unfold raise;rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C (ArithmeticNormalConstructors.leaf_clause variable) R (Succ B) T (Succ V) (slot AtomicNormal)
      [Var 0;unary (ArithmeticNormalConstructors.leaf_tag variable) (Var 1)] [n;t] 0 ltac:(destruct variable;reflexivity) (here _ _)) as Hscope;
    pose proof (argument C (ArithmeticNormalConstructors.leaf_clause variable) R (Succ B) T (Succ V) (slot AtomicNormal)
      [Var 0;unary (ArithmeticNormalConstructors.leaf_tag variable) (Var 1)] [n;t] 1 ltac:(destruct variable;reflexivity) (here _ _)) as HI;
    pose proof (external_premise C (ArithmeticNormalConstructors.leaf_clause variable) R (Succ B) T (Succ V)
      (query AtomicNormal [n;t]) 0 Scope [Var 0;unary (ArithmeticNormalConstructors.leaf_tag variable) (Var 1)]
      ltac:(destruct variable;cbn;lia) ltac:(destruct variable;reflexivity) (here _ _)) as HF
  end.
  cbn [nth] in Hscope,HI;rewrite ArithmeticNormalViews.leaf_size in Hscope,HI,HF.
  eapply transport;[|eapply ArithmeticModelCarrier.original_fact;[apply under;exact Hcapacity|
    apply under;exact Hsource|apply under;exact Htarget|exact HF]].
  split;[exact Hscope|split;[exact HI|exact tt]].
Defined.
Definition node_step G q V B W R T U n t (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
  (HP:derives G (before (property V W T U) t)) (HB:derives G (Le (invoke Scope [n;t]) W)) :
  branch (ArithmeticNormalConstructors.node_clause q) G V R (Succ B) T (Succ V) (query (normal_op (normal q)) [n;t])
    (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof.
  pose proof (push 3 V G _ HU) as Htarget;unfold raise in Htarget;rewrite ArithmeticCheckerFacts.model_rename in Htarget.
  pose proof (push 3 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 3 V G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  unfold branch;rewrite ArithmeticNormalViews.node_size;unfold raise;rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C (ArithmeticNormalConstructors.node_clause q) R (Succ B) T (Succ V) (slot (normal_op (normal q)))
      [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 0 ltac:(destruct q;reflexivity) (here _ _)) as Hscope;
    pose proof (argument C (ArithmeticNormalConstructors.node_clause q) R (Succ B) T (Succ V) (slot (normal_op (normal q)))
      [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 1 ltac:(destruct q;reflexivity) (here _ _)) as HI;
    pose proof (recursive_premise C (ArithmeticNormalConstructors.node_clause q) R (Succ B) T (Succ V)
      (query (normal_op (normal q)) [n;t]) 0 (slot (normal_op (first_normal q))) [Var 0;Var 1]
      ltac:(destruct q;cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as HF;
    pose proof (recursive_premise C (ArithmeticNormalConstructors.node_clause q) R (Succ B) T (Succ V)
      (query (normal_op (normal q)) [n;t]) 1 (slot Normal) [next q (Var 0);Var 2]
      ltac:(destruct q;cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as HK
  end.
  cbn [nth] in Hscope,HI;rewrite ArithmeticNormalViews.node_size in Hscope,HI,HF,HK.
  match goal with |-derives ?C _=>assert (Hroot:derives C (Le (invoke Scope [Var 0;binary (tag q) (Var 1) (Var 2)]) (up 3 W))) by
    (eapply left_equality;[apply symmetry;apply call_two_equal;[exact Hscope|exact HI]|apply under;exact Hbound]) end.
  eapply (transport _ _ _ _ [Var 0;binary (tag q) (Var 1) (Var 2)]);
    [split;[exact Hscope|split;[exact HI|exact tt]]|].
  eapply (ArithmeticScopeConstructors.node _ q);[apply under;exact Htarget| | |exact Hroot].
  - eapply (use_at _ (shape (first_normal q)) _ _ _ _ _ _ Zero Zero).
    + eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply first_bound]].
    + rewrite shape_operation,shape_arguments;exact HF.
    + eapply transitive;[apply first_call|exact Hroot].
  - eapply (use_at _ NormalSubject _ _ _ _ _ _ Zero Zero);
      [eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply second_bound]]|
        exact HK|eapply transitive;[apply second_call|exact Hroot]].
Defined.
End ArithmeticNormalScopeClauses.
Print Assumptions ArithmeticNormalScopeClauses.leaf_step.
Print Assumptions ArithmeticNormalScopeClauses.node_step.
