(** Original Scope premises and strict weak-certificate induction cover
    both endpoints of beta and function-position weak steps. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticModelCarrier
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeConstructors ArithmeticStructuralCallBounds ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds.
Module ArithmeticWeakScopeSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax
  ArithmeticReadbackScopeBounds.ArithmeticReadbackScopeBounds.
Definition beta_step G out V B W R T U k t d v (HC:derives G (Le B W))
  (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
  (HB:derives G (Le (invoke Scope [k;endpoint out t v]) W)) :
  branch target_beta G V R (Succ B) T (Succ V) (query WeakTarget [k;t;d;v])
    (fact U (Succ W) Scope [k;endpoint out t v]).
Proof.
  pose proof (push 7 V G _ HC) as PC.
  pose proof (push 7 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 7 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
  pose proof (push 7 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;
    rewrite invoke_rename in PB;cbn [map] in PB;rewrite endpoint_rename in PB.
  unfold branch,raise;rewrite fact_rename;cbn [map];rewrite endpoint_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C target_beta R (Succ B) T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [k;t;d;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C target_beta R (Succ B) T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [k;t;d;v] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C target_beta R (Succ B) T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [k;t;d;v] 3 eq_refl (here _ _)) as HO;
    pose proof (external_premise C target_beta R (Succ B) T (Succ V) (query WeakTarget [k;t;d;v])
      0 Scope [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
    pose proof (external_premise C target_beta R (Succ B) T (Succ V) (query WeakTarget [k;t;d;v])
      1 Scope [Succ (Var 0);Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HBd;
    pose proof (external_premise C target_beta R (Succ B) T (Succ V) (query WeakTarget [k;t;d;v])
      2 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HCd;
    pose proof (external_premise C target_beta R (Succ B) T (Succ V) (query WeakTarget [k;t;d;v])
      4 Scope [Var 0;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HD
  end.
  cbn [nth] in Hscope,HI,HO.
  destruct out;cbn [endpoint] in PB |- *.
  - eapply two_equal;[exact Hscope|exact HO|].
    eapply ArithmeticModelCarrier.original_fact;[apply under;exact PC|apply under;exact PR|apply under;exact PU|exact HD].
  - match goal with |-derives ?C _=>
      assert (Hroot:derives C (Le (invoke Scope [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3)]) (up 7 W))) by
        (eapply equal_bound;[exact Hscope|exact HI|apply under;exact PB])
    end.
    eapply two_equal;[exact Hscope|exact HI|].
    eapply (ArithmeticScopeConstructors.node _ AppNode);[apply under;exact PU| | |exact Hroot].
    + eapply (ArithmeticScopeConstructors.node _ LamNode);[apply under;exact PU| | |].
      * eapply ArithmeticModelCarrier.original_fact;[apply under;exact PC|apply under;exact PR|apply under;exact PU|exact HA].
      * eapply ArithmeticModelCarrier.original_fact;[apply under;exact PC|apply under;exact PR|apply under;exact PU|exact HBd].
      * eapply transitive;[apply (first_call _ Scope AppNode)|exact Hroot].
    + eapply ArithmeticModelCarrier.original_fact;[apply under;exact PC|apply under;exact PR|apply under;exact PU|exact HCd].
Defined.
Definition function_step G out V B W R T U k t d v (HC:derives G (Le B W))
  (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
  (HP:derives G (before (property V W T U) d))
  (HB:derives G (Le (invoke Scope [k;endpoint out t v]) W)) :
  branch target_function G V R (Succ B) T (Succ V) (query WeakTarget [k;t;d;v])
    (fact U (Succ W) Scope [k;endpoint out t v]).
Proof.
  pose proof (push 5 V G _ HC) as PC.
  pose proof (push 5 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 5 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
  pose proof (push 5 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 5 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;
    rewrite invoke_rename in PB;cbn [map] in PB;rewrite endpoint_rename in PB.
  unfold branch,raise;rewrite fact_rename;cbn [map];rewrite endpoint_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C target_function R (Succ B) T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [k;t;d;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C target_function R (Succ B) T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [k;t;d;v] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C target_function R (Succ B) T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [k;t;d;v] 2 eq_refl (here _ _)) as HCd;
    pose proof (argument C target_function R (Succ B) T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [k;t;d;v] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C target_function R (Succ B) T (Succ V) (query WeakTarget [k;t;d;v])
      0 (slot WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HF;
    pose proof (external_premise C target_function R (Succ B) T (Succ V) (query WeakTarget [k;t;d;v])
      0 Scope [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  cbn [nth] in Hscope,HI,HCd,HO.
  match goal with |-derives ?C _=>
    assert (HE:derives C (Eq (binary TApp (endpoint out (Var 1) (Var 4)) (Var 2))
      (endpoint out (up 5 t) (up 5 v)))) by (destruct out;[exact HO|exact HI]);
    assert (Hroot:derives C (Le (invoke Scope [Var 0;binary TApp (endpoint out (Var 1) (Var 4)) (Var 2)]) (up 5 W))) by
      (eapply equal_bound;[exact Hscope|exact HE|apply under;exact PB])
  end.
  eapply two_equal;[exact Hscope|exact HE|].
  eapply (ArithmeticScopeConstructors.node _ AppNode);[apply under;exact PU| | |exact Hroot].
  - eapply (use_one _ WeakRead out).
    + eapply prior_one;[apply under;exact PP|eapply right_equality;[exact HCd|apply right_bound]].
    + exact HF.
    + eapply transitive;[apply (first_call _ Scope AppNode)|exact Hroot].
  - eapply ArithmeticModelCarrier.original_fact;[apply under;exact PC|apply under;exact PR|apply under;exact PU|exact HS].
Defined.
End ArithmeticWeakScopeSteps.
Print Assumptions ArithmeticWeakScopeSteps.beta_step.
Print Assumptions ArithmeticWeakScopeSteps.function_step.
