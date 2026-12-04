(** Atomic normality descends on strict children; the normal-to-atomic wrapper
    uses the atomic step at the same source, without a circular induction use. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticAuxiliaryScopeSyntax ArithmeticNormalScopeClauses.
From PTSrk.SelfConsistency Require Import ArithmeticRawNormalRecoverySyntax ArithmeticRawNormalRecoveryClauses ArithmeticNormalConstructors ArithmeticDomainDeductions.
Module ArithmeticRawNormalRecoverySteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticAuxiliaryScopeSyntax.ArithmeticAuxiliaryScopeSyntax
  ArithmeticNormalScopeClauses.ArithmeticNormalScopeClauses.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticRawNormalRecoverySyntax.ArithmeticRawNormalRecoverySyntax ArithmeticRawNormalRecoveryClauses.ArithmeticRawNormalRecoveryClauses.
Definition atomic_step G V R m T W U Z Q D n t
 (MT:derives G (model V R m T (Succ V)))
 (MU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
 (MQ:derives G (model Z U (Succ W) Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property V T W U Z Q D) t))
 (HS:derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]))
 (HB:derives G (Le (invoke Scope [n;t]) D))
 (HF:derives G (fact T (Succ V) AtomicNormal [n;t])) : derives G (fact Q (Succ Z) AtomicNormal [n;t]).
Proof.
 eapply cases;[|exact MT|exact HF].
 split;[exact (leaf_step G false V R m T W U Z Q D n t MQ HC HS HB)|].
 split;[exact (leaf_step G true V R m T W U Z Q D n t MQ HC HS HB)|].
 split;[exact (node_step G PiNode V R m T W U Z Q D n t MU MQ HC HP HS HB)|].
 split;[exact (node_step G AppNode V R m T W U Z Q D n t MU MQ HC HP HS HB)|exact tt].
Defined.
Definition atomic_branch G V R m T W U Z Q D n t
 (MT:derives G (model V R m T (Succ V)))
 (MU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
 (MQ:derives G (model Z U (Succ W) Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property V T W U Z Q D) t))
 (HS:derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]))
 (HB:derives G (Le (invoke Scope [n;t]) D)) :
 branch normal_atomic G V R m T (Succ V) (query Normal [n;t])
 (ArithmeticCheckerFacts.fact Q (Succ Z) (slot Normal) [n;t]).
Proof.
 pose proof (push 2 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 2 V G _ MU) as PU;unfold raise in PU;rewrite ArithmeticCheckerFacts.model_rename in PU.
 pose proof (push 2 V G _ MQ) as PQ;unfold raise in PQ;rewrite model_rename in PQ.
 pose proof (push 2 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 2 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 V G _ HS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (push 2 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map rename_term] in PB.
 unfold branch,raise;rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C normal_atomic R m T (Succ V) (slot Normal) [Var 0;Var 1] [n;t] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C normal_atomic R m T (Succ V) (slot Normal) [Var 0;Var 1] [n;t] 1 eq_refl (here _ _)) as ET;
 pose proof (recursive_premise C normal_atomic R m T (Succ V) (query Normal [n;t]) 0 (slot AtomicNormal)
 [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HF
 end.
 eapply ArithmeticNormalConstructors.atomic;[relax PQ| |eapply (head_bound _ true);[relax PC|relax PB]].
 eapply atomic_step;[relax PT|relax PU|relax PQ|relax PC|relax PP|relax PS|relax PB|].
 eapply transport;[|exact HF];split;[exact EN|split;[exact ET|exact tt]].
Defined.
Definition normal_step G V R m T W U Z Q D n t
 (MT:derives G (model V R m T (Succ V)))
 (MU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
 (MQ:derives G (model Z U (Succ W) Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property V T W U Z Q D) t))
 (HS:derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]))
 (HB:derives G (Le (invoke Scope [n;t]) D))
 (HF:derives G (fact T (Succ V) Normal [n;t])) : derives G (fact Q (Succ Z) Normal [n;t]).
Proof.
 eapply cases;[|exact MT|exact HF].
 split;[exact (atomic_branch G V R m T W U Z Q D n t MT MU MQ HC HP HS HB)|].
 split;[exact (node_step G LamNode V R m T W U Z Q D n t MU MQ HC HP HS HB)|exact tt].
Defined.
End ArithmeticRawNormalRecoverySteps.
Print Assumptions ArithmeticRawNormalRecoverySteps.atomic_step.
Print Assumptions ArithmeticRawNormalRecoverySteps.normal_step.
