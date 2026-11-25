(** The two scopes of each annotated binary readback follow the same
    strict subcertificate induction, including the binder length increment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticModelCarrier
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeConstructors ArithmeticStructuralCallBounds ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases.
Module ArithmeticReadbackScopeNodes.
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
Import ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Definition node_step G q out V B W R T U k t d v (MU:derives G (model W U (Succ W)))
  (HP:derives G (before (property V W T U) d))
  (HB:derives G (Le (invoke Scope [k;endpoint out t v]) W)) :
  branch (clause q) G V R (Succ B) T (Succ V) (query (ArithmeticReadbackFunctionSyntax.op (normal q)) [k;t;d;v])
    (fact U (Succ W) Scope [k;endpoint out t v]).
Proof.
  pose proof (push 7 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
  pose proof (push 7 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 7 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;
    rewrite invoke_rename in PB;cbn [map] in PB;rewrite endpoint_rename in PB.
  unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map];rewrite endpoint_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause q) R (Succ B) T (Succ V) (slot (ArithmeticReadbackFunctionSyntax.op (normal q))) (arguments q)
      [k;t;d;v] 0 (head_exact q) (here _ _)) as Hscope;
    pose proof (argument C (clause q) R (Succ B) T (Succ V) (slot (ArithmeticReadbackFunctionSyntax.op (normal q))) (arguments q)
      [k;t;d;v] 1 (head_exact q) (here _ _)) as HI;
    pose proof (argument C (clause q) R (Succ B) T (Succ V) (slot (ArithmeticReadbackFunctionSyntax.op (normal q))) (arguments q)
      [k;t;d;v] 2 (head_exact q) (here _ _)) as HC;
    pose proof (argument C (clause q) R (Succ B) T (Succ V) (slot (ArithmeticReadbackFunctionSyntax.op (normal q))) (arguments q)
      [k;t;d;v] 3 (head_exact q) (here _ _)) as HO;
    pose proof (first_premise C q R (Succ B) T (Succ V) (query (ArithmeticReadbackFunctionSyntax.op (normal q)) [k;t;d;v]) (here _ _)) as HS1;
    pose proof (second_premise C q R (Succ B) T (Succ V) (query (ArithmeticReadbackFunctionSyntax.op (normal q)) [k;t;d;v]) (here _ _)) as HS2
  end.
  cbn [arguments nth] in Hscope,HI,HC,HO;rewrite local_size in Hscope,HI,HC,HO.
  match goal with |-derives ?C _=>
    assert (HE:derives C (Eq (binary (tag q) (endpoint out (Var 1) (Var 5)) (endpoint out (Var 2) (Var 6)))
      (endpoint out (up 7 t) (up 7 v)))) by (destruct out;[exact HO|exact HI]);
    assert (Hroot:derives C (Le (invoke Scope [Var 0;binary (tag q) (endpoint out (Var 1) (Var 5)) (endpoint out (Var 2) (Var 6))]) (up 7 W))) by
      (eapply equal_bound;[exact Hscope|exact HE|apply under;exact PB])
  end.
  eapply two_equal;[exact Hscope|exact HE|].
  eapply (ArithmeticScopeConstructors.node _ q);[apply under;exact PU| | |exact Hroot].
  - eapply (use_one _ (read_kind (first_normal q)) out).
    + eapply prior_one;[apply under;exact PP|eapply right_equality;[exact HC|apply first_bound]].
    + rewrite read_operation;exact HS1.
    + eapply transitive;[apply first_call|exact Hroot].
  - eapply (use_one _ NormalRead out).
    + eapply prior_one;[apply under;exact PP|eapply right_equality;[exact HC|apply second_bound]].
    + exact HS2.
    + eapply transitive;[apply second_call|exact Hroot].
Defined.
End ArithmeticReadbackScopeNodes.
Print Assumptions ArithmeticReadbackScopeNodes.node_step.
