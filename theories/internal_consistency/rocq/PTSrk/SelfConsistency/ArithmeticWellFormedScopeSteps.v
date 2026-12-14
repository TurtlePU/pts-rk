(** The literal auxiliary Wf clauses construct original Context facts.
    Extension uses proved scope of its typed declaration and its parent Wf. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticInductionSyntax ArithmeticClauseFormula
  ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCallCongruence
  ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds ArithmeticScopeCarrier ArithmeticFactTransport
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticTypingContext ArithmeticAuxiliaryScope ArithmeticContextConstructors ArithmeticWellFormedScopeSyntax.
Module ArithmeticWellFormedScopeSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticScopeCarrier.ArithmeticScopeCarrier
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticContextConstructors.ArithmeticContextConstructors
  ArithmeticWellFormedScopeSyntax.ArithmeticWellFormedScopeSyntax.
Definition empty_step G V B W R T U n D (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
  (HB:derives G (Le (invoke Context [n;D]) W)) :
  branch wf_empty G V R (Succ B) T (Succ V) (query Wf [n;D]) (ArithmeticCheckerFacts.fact U (Succ W) Context [n;D]).
Proof.
  unfold branch;change (derives (matrix wf_empty R (Succ B) T (Succ V) (query Wf [n;D])::G)
    (raise 0 (ArithmeticCheckerFacts.fact U (Succ W) Context [n;D])));rewrite raise_zero.
  match goal with |-derives ?C _=>
    pose proof (argument C wf_empty R (Succ B) T (Succ V) (slot Wf) [Zero;atom GEmpty] [n;D] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C wf_empty R (Succ B) T (Succ V) (slot Wf) [Zero;atom GEmpty] [n;D] 1 eq_refl (here _ _)) as HD;
    change (derives C (Eq Zero (up 0 n))) in Hscope;
    change (derives C (Eq (atom GEmpty) (up 0 D))) in HD
  end.
  unfold up in Hscope,HD;cbn [Nat.add] in Hscope,HD;rewrite term_identity in Hscope,HD.
  eapply (transport _ _ _ _ [Zero;atom GEmpty]);[split;[exact Hscope|split;[exact HD|exact tt]]|].
  eapply empty;[apply under;exact HU|].
  eapply left_equality;[apply symmetry;apply call_two_equal;[exact Hscope|exact HD]|apply under;exact HB].
Defined.
Definition extension_step G V B W R T U n D (HC:derives G (Le B W))
  (HS:derives G (Le (scope_limit V) W)) (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W))) (HT:derives G (model V R (Succ B) T (Succ V)))
  (HP:derives G (before (property V W T U) D)) (HB:derives G (Le (invoke Context [n;D]) W)) :
  branch wf_extend G V R (Succ B) T (Succ V) (query Wf [n;D]) (ArithmeticCheckerFacts.fact U (Succ W) Context [n;D]).
Proof.
  pose proof (push 5 V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity.
  pose proof (push 5 V G _ HS) as Hscopebound;unfold raise in Hscopebound;cbn [rename_formula] in Hscopebound;rewrite scope_limit_rename in Hscopebound.
  pose proof (push 5 V G _ HR) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 5 V G _ HU) as Htarget;unfold raise in Htarget;rewrite ArithmeticCheckerFacts.model_rename in Htarget.
  pose proof (push 5 V G _ HT) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 5 V G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  unfold branch;change (derives (matrix wf_extend R (Succ B) T (Succ V) (query Wf [n;D])::context 5 V G)
    (raise 5 (ArithmeticCheckerFacts.fact U (Succ W) Context [n;D])));unfold raise;rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C wf_extend R (Succ B) T (Succ V) (slot Wf) [Succ (Var 0);binary GExtend (Var 1) (Var 2)]
      [n;D] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C wf_extend R (Succ B) T (Succ V) (slot Wf) [Succ (Var 0);binary GExtend (Var 1) (Var 2)]
      [n;D] 1 eq_refl (here _ _)) as HD;
    pose proof (recursive_premise C wf_extend R (Succ B) T (Succ V) (query Wf [n;D]) 0 (slot Typing)
      [Var 0;Var 1;Var 2;unary TSort (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)) as HF;
    assert (Hroot:derives C (Le (invoke Context [Succ (Var 0);binary GExtend (Var 1) (Var 2)]) (up 5 W))) by
      (eapply left_equality;[apply symmetry;apply call_two_equal;[exact Hscope|exact HD]|apply under;exact Hbound])
  end.
  eapply (transport _ _ _ _ [Succ (Var 0);binary GExtend (Var 1) (Var 2)]);
    [split;[exact Hscope|split;[exact HD|exact tt]]|].
  eapply extension;[apply under;exact Htarget| | |exact Hroot].
  - eapply use_at.
    + eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HD|apply forget_successor,first_double]].
    + eapply ArithmeticTypingContext.typing_context;[apply under;exact Hmodel|exact HF].
    + eapply transitive;[apply parent_bound|exact Hroot].
  - eapply ArithmeticAuxiliaryScope.typing_scope;[apply under;exact Hcapacity|apply under;exact Hsource|
      apply under;exact Htarget|apply under;exact Hmodel|exact HF|].
    eapply head_bound;[apply under;exact Hscopebound| |];apply reflects;
      first [exact (field_bound _ (up 5 T) (Succ (up 5 V)) (slot Typing) [Var 0;Var 1;Var 2;unary TSort (Var 3)] 0 HF)|
        exact (field_bound _ (up 5 T) (Succ (up 5 V)) (slot Typing) [Var 0;Var 1;Var 2;unary TSort (Var 3)] 2 HF)].
Defined.
End ArithmeticWellFormedScopeSteps.
Print Assumptions ArithmeticWellFormedScopeSteps.empty_step.
Print Assumptions ArithmeticWellFormedScopeSteps.extension_step.
