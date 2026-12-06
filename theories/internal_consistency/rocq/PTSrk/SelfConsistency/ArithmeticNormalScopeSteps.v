(** Atomic scope descends on strict children; the normal-to-atomic wrapper
    uses the atomic step at the same source, without a circular induction use. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticAuxiliaryScopeSyntax ArithmeticNormalScopeClauses.
Module ArithmeticNormalScopeSteps.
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
Definition atomic_step G V B W R T U n t (HC:derives G (Le B W))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HP:derives G (before (property V W T U) t))
  (HF:derives G (fact T (Succ V) AtomicNormal [n;t])) (HB:derives G (Le (invoke Scope [n;t]) W)) :
  derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof.
  eapply cases;[|exact HT|exact HF].
  split;[exact (leaf_step G false V B W R T U n t HC HR HU)|].
  split;[exact (leaf_step G true V B W R T U n t HC HR HU)|].
  split;[exact (node_step G PiNode V B W R T U n t HU HP HB)|].
  split;[exact (node_step G AppNode V B W R T U n t HU HP HB)|exact tt].
Defined.
Definition atomic_branch G V B W R T U n t (HC:derives G (Le B W))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HP:derives G (before (property V W T U) t))
  (HB:derives G (Le (invoke Scope [n;t]) W)) :
  branch normal_atomic G V R (Succ B) T (Succ V) (query Normal [n;t])
    (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof.
  pose proof (push 2 V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity.
  pose proof (push 2 V G _ HR) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 2 V G _ HU) as Htarget;unfold raise in Htarget;rewrite ArithmeticCheckerFacts.model_rename in Htarget.
  pose proof (push 2 V G _ HT) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 2 V G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  unfold branch,raise;rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C normal_atomic R (Succ B) T (Succ V) (slot Normal) [Var 0;Var 1] [n;t] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C normal_atomic R (Succ B) T (Succ V) (slot Normal) [Var 0;Var 1] [n;t] 1 eq_refl (here _ _)) as HI;
    pose proof (recursive_premise C normal_atomic R (Succ B) T (Succ V) (query Normal [n;t]) 0 (slot AtomicNormal)
      [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HF
  end.
  eapply atomic_step;[apply under;exact Hcapacity|apply under;exact Hsource|apply under;exact Htarget|
    apply under;exact Hmodel|apply under;exact Hprior| |apply under;exact Hbound].
  eapply transport;[|exact HF];split;[exact Hscope|split;[exact HI|exact tt]].
Defined.
Definition normal_step G V B W R T U n t (HC:derives G (Le B W))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HP:derives G (before (property V W T U) t))
  (HF:derives G (fact T (Succ V) Normal [n;t])) (HB:derives G (Le (invoke Scope [n;t]) W)) :
  derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof.
  eapply cases;[|exact HT|exact HF].
  split;[exact (atomic_branch G V B W R T U n t HC HR HU HT HP HB)|].
  split;[exact (node_step G LamNode V B W R T U n t HU HP HB)|exact tt].
Defined.
End ArithmeticNormalScopeSteps.
Print Assumptions ArithmeticNormalScopeSteps.atomic_step.
Print Assumptions ArithmeticNormalScopeSteps.normal_step.
