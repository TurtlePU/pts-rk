(** Atomic wrappers and expansions use strict subcertificates for original
    input/output scope. Expansions need no size decrease of the intermediate term. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticModelCarrier
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeConstructors ArithmeticStructuralCallBounds ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds.
Module ArithmeticReadbackScopeNormalSteps.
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
Definition atomic_step G out V B W R T U k t d v
  (HP:derives G (before (property V W T U) d))
  (HB:derives G (Le (invoke Scope [k;endpoint out t v]) W)) :
  branch read_atomic G V R (Succ B) T (Succ V) (query ReadN [k;t;d;v])
    (fact U (Succ W) Scope [k;endpoint out t v]).
Proof.
  pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 4 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;
    rewrite invoke_rename in PB;cbn [map] in PB;rewrite endpoint_rename in PB.
  unfold branch,raise;rewrite fact_rename;cbn [map];rewrite endpoint_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C read_atomic R (Succ B) T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_atomic R (Succ B) T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C read_atomic R (Succ B) T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 2 eq_refl (here _ _)) as HC;
    pose proof (argument C read_atomic R (Succ B) T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C read_atomic R (Succ B) T (Succ V) (query ReadN [k;t;d;v])
      0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HF
  end.
  cbn [nth] in Hscope,HI,HC,HO.
  match goal with |-derives ?C _=>
    assert (HE:derives C (Eq (endpoint out (Var 1) (Var 3)) (endpoint out (up 4 t) (up 4 v)))) by
      (eapply endpoint_equal;[exact HI|exact HO]);
    assert (Hroot:derives C (Le (invoke Scope [Var 0;endpoint out (Var 1) (Var 3)]) (up 4 W))) by
      (eapply equal_bound;[exact Hscope|exact HE|apply under;exact PB])
  end.
  eapply two_equal;[exact Hscope|exact HE|].
  eapply (use_one _ AtomicRead out).
  - eapply prior_one;[apply under;exact PP|eapply right_equality;[exact HC|apply right_bound]].
  - exact HF.
  - exact Hroot.
Defined.
Definition expansion_step G out V B W R T U k t d v
  (HP:derives G (before (property V W T U) d))
  (HB:derives G (Le (invoke Scope [k;endpoint out t v]) W)) :
  branch read_expand G V R (Succ B) T (Succ V) (query ReadN [k;t;d;v])
    (fact U (Succ W) Scope [k;endpoint out t v]).
Proof.
  pose proof (push 6 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 6 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;
    rewrite invoke_rename in PB;cbn [map] in PB;rewrite endpoint_rename in PB.
  unfold branch,raise;rewrite fact_rename;cbn [map];rewrite endpoint_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C read_expand R (Succ B) T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_expand R (Succ B) T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C read_expand R (Succ B) T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 2 eq_refl (here _ _)) as HC;
    pose proof (argument C read_expand R (Succ B) T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C read_expand R (Succ B) T (Succ V) (query ReadN [k;t;d;v])
      0 (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HF;
    pose proof (recursive_premise C read_expand R (Succ B) T (Succ V) (query ReadN [k;t;d;v])
      1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HR
  end.
  cbn [nth] in Hscope,HI,HC,HO.
  match goal with |-derives ?C _=>
    assert (HE:derives C (Eq (endpoint out (Var 1) (Var 4)) (endpoint out (up 6 t) (up 6 v)))) by
      (eapply endpoint_equal;[exact HI|exact HO]);
    assert (Hroot:derives C (Le (invoke Scope [Var 0;endpoint out (Var 1) (Var 4)]) (up 6 W))) by
      (eapply equal_bound;[exact Hscope|exact HE|apply under;exact PB])
  end.
  eapply two_equal;[exact Hscope|exact HE|].
  destruct out;cbn [endpoint] in Hroot |- *.
  - eapply (use_one _ NormalRead true).
    + eapply prior_one;[apply under;exact PP|eapply right_equality;[exact HC|apply second_bound]].
    + exact HR.
    + exact Hroot.
  - eapply (use_one _ WeakRead false).
    + eapply prior_one;[apply under;exact PP|eapply right_equality;[exact HC|apply first_bound]].
    + exact HF.
    + exact Hroot.
Defined.
End ArithmeticReadbackScopeNormalSteps.
Print Assumptions ArithmeticReadbackScopeNormalSteps.expansion_step.
