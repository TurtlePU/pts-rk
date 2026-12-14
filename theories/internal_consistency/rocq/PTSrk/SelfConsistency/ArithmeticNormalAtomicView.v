(** A normal form whose root is not a lambda is atomic-normal. The
    literal lambda alternative is eliminated by constructor discrimination. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
  ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticRelativeArgumentPruning ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion.
Module ArithmeticNormalAtomicView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalizedInversion.ArithmeticNormalizedInversion.
Definition nonlambda_plan tag (HD:tag<>TLam) : plan (slot Normal) 1 tag (selected Normal) [normal_atomic].
Proof. destruct tag;try (exfalso;apply HD;reflexivity);unfold selected;build_plan. Defined.
Definition atomic_branch G V R m T h n t :
  branch normal_atomic G V R m T h (query Normal [n;t]) (fact T h AtomicNormal [n;t]).
Proof.
  unfold branch,raise;rewrite fact_rename;cbn [map].
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx normal_atomic R m T h (slot Normal) [Var 0;Var 1] [n;t] 0 eq_refl (here _ _)) as Hn;
    pose proof (argument Ctx normal_atomic R m T h (slot Normal) [Var 0;Var 1] [n;t] 1 eq_refl (here _ _)) as Ht;
    pose proof (recursive_premise Ctx normal_atomic R m T h (query Normal [n;t])
      0 (slot AtomicNormal) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HF
  end.
  eapply transport;[|exact HF].
  split;[exact Hn|split;[exact Ht|exact tt]].
Defined.
Definition normal_atomic G tag V R m T h n t (HD:tag<>TLam) (HM:derives G (model V R m T h))
  (HF:derives G (fact T h Normal [n;unary tag t])) : derives G (fact T h AtomicNormal [n;unary tag t]).
Proof.
  pose proof (selected_view G Normal 1 tag [ArithmeticNormalizedProgram.normal_atomic]
    (nonlambda_plan tag HD) V R m T h [n;unary tag t] t eq_refl HM HF) as H.
  eapply run;[|exact H].
  split;[apply atomic_branch|exact tt].
Defined.
End ArithmeticNormalAtomicView.
Print Assumptions ArithmeticNormalAtomicView.normal_atomic.
