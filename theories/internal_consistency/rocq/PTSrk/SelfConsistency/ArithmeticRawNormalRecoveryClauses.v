(** Original Scope constructors for the literal normal/atomic clauses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticScopeConstructors ArithmeticModelCarrier ArithmeticFactTransport
  ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases
  ArithmeticNormalConstructors ArithmeticNormalViews ArithmeticAuxiliaryScopeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticRawNormalRecoverySyntax ArithmeticScopeViews ArithmeticScopeModelRecovery ArithmeticDomainDeductions.
Module ArithmeticRawNormalRecoveryClauses.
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
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticRawNormalRecoverySyntax.ArithmeticRawNormalRecoverySyntax.
Definition leaf_step G variable V R m T W U Z Q D n t
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HS:derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]))
 (HB:derives G (Le (invoke Scope [n;t]) D)) :
 branch (ArithmeticNormalConstructors.leaf_clause variable) G V R m T (Succ V) (query AtomicNormal [n;t])
 (ArithmeticCheckerFacts.fact Q (Succ Z) (slot AtomicNormal) [n;t]).
Proof.
 pose proof (push 2 V G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 2 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 2 V G _ HS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (push 2 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map rename_term] in PB.
 unfold branch;rewrite ArithmeticNormalViews.leaf_size;unfold raise;rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticNormalConstructors.leaf_clause variable) R m T (Succ V) (slot AtomicNormal)
 [Var 0;unary (ArithmeticNormalConstructors.leaf_tag variable) (Var 1)] [n;t] 0 ltac:(destruct variable;reflexivity) (here _ _)) as EN;
 pose proof (argument C (ArithmeticNormalConstructors.leaf_clause variable) R m T (Succ V) (slot AtomicNormal)
 [Var 0;unary (ArithmeticNormalConstructors.leaf_tag variable) (Var 1)] [n;t] 1 ltac:(destruct variable;reflexivity) (here _ _)) as ET
 end.
 rewrite ArithmeticNormalViews.leaf_size in EN,ET.
 eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;unary (ArithmeticNormalConstructors.leaf_tag variable) (Var 1)]);[split;[exact EN|split;[exact ET|exact tt]]|].
 eapply ArithmeticNormalConstructors.leaf;[relax PQ| |].
 - eapply ArithmeticFactTransport.transport;[|relax PS].
   split;[apply symmetry;exact EN|split;[apply symmetry;exact ET|exact tt]].
 - eapply (head_bound _ false);[relax PC|].
   eapply ArithmeticScopeModelRecovery.query_equal;[exact EN|exact ET|relax PB].
Defined.
Definition node_step G kind V R m T W U Z Q D n t
 (MU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property V T W U Z Q D) t))
 (HS:derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]))
 (HB:derives G (Le (invoke Scope [n;t]) D)) :
 branch (ArithmeticNormalConstructors.node_clause kind) G V R m T (Succ V) (query (normal_op (normal kind)) [n;t])
 (ArithmeticCheckerFacts.fact Q (Succ Z) (slot (normal_op (normal kind))) [n;t]).
Proof.
 pose proof (push 3 V G _ MU) as PU;unfold raise in PU;rewrite ArithmeticCheckerFacts.model_rename in PU.
 pose proof (push 3 V G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 3 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 3 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 3 V G _ HS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (push 3 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map rename_term] in PB.
 unfold branch;rewrite ArithmeticNormalViews.node_size;unfold raise;rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticNormalConstructors.node_clause kind) R m T (Succ V) (slot (normal_op (normal kind)))
 [Var 0;binary (tag kind) (Var 1) (Var 2)] [n;t] 0 ltac:(destruct kind;reflexivity) (here _ _)) as EN;
 pose proof (argument C (ArithmeticNormalConstructors.node_clause kind) R m T (Succ V) (slot (normal_op (normal kind)))
 [Var 0;binary (tag kind) (Var 1) (Var 2)] [n;t] 1 ltac:(destruct kind;reflexivity) (here _ _)) as ET;
 pose proof (recursive_premise C (ArithmeticNormalConstructors.node_clause kind) R m T (Succ V)
 (query (normal_op (normal kind)) [n;t]) 0 (slot (normal_op (first_normal kind))) [Var 0;Var 1]
 ltac:(destruct kind;cbn;lia) ltac:(destruct kind;reflexivity) (here _ _)) as LEFT;
 pose proof (recursive_premise C (ArithmeticNormalConstructors.node_clause kind) R m T (Succ V)
 (query (normal_op (normal kind)) [n;t]) 1 (slot Normal) [next kind (Var 0);Var 2]
 ltac:(destruct kind;cbn;lia) ltac:(destruct kind;reflexivity) (here _ _)) as RIGHT
 end.
 rewrite ArithmeticNormalViews.node_size in EN,ET,LEFT,RIGHT.
 match goal with |-derives ?C _=>
 assert (ROOT:derives C (ArithmeticCheckerFacts.fact (up 3 U) (Succ (up 3 W)) Scope [Var 0;binary (tag kind) (Var 1) (Var 2)]));
 [eapply ArithmeticFactTransport.transport;[|relax PS];split;[apply symmetry;exact EN|split;[apply symmetry;exact ET|exact tt]]|];
 assert (RB:derives C (Le (invoke Scope [Var 0;binary (tag kind) (Var 1) (Var 2)]) (up 3 D)))
 by (eapply ArithmeticScopeModelRecovery.query_equal;[exact EN|exact ET|relax PB]);
 pose proof (ArithmeticScopeViews.node_children C kind (up 3 W) (up 3 U) (Var 0) (Var 1) (Var 2) (under _ _ _ PU) ROOT) as CHILDREN
 end.
 eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;binary (tag kind) (Var 1) (Var 2)]);[split;[exact EN|split;[exact ET|exact tt]]|].
 eapply ArithmeticNormalConstructors.node;[relax PQ| | |].
 - eapply (use_at _ (first_normal kind));
   [eapply prior;[relax PP|eapply right_equality;[exact ET|apply first_bound]]|exact LEFT|eapply and_left;exact CHILDREN|eapply transitive;[apply first_call|exact RB]].
 - eapply (use_at _ true);
   [eapply prior;[relax PP|eapply right_equality;[exact ET|apply second_bound]]|exact RIGHT|eapply and_right;exact CHILDREN|eapply transitive;[apply second_call|exact RB]].
 - eapply head_bound;[relax PC|exact RB].
Defined.
End ArithmeticRawNormalRecoveryClauses.
Print Assumptions ArithmeticRawNormalRecoveryClauses.leaf_step.
Print Assumptions ArithmeticRawNormalRecoveryClauses.node_step.
