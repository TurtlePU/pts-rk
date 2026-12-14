(** The original above-cutoff variable clause removes one index, with its
    actual input/output numeral witnesses and an internally derived scope bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerProgram
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticScopeViews
  ArithmeticScopeWeakeningSteps ArithmeticScopeCarrier.
Module ArithmeticSubstitutionScopeAbove.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeViews.ArithmeticScopeViews
  ArithmeticScopeWeakeningSteps.ArithmeticScopeWeakeningSteps ArithmeticScopeCarrier.ArithmeticScopeCarrier.
Definition above_step G B W R T n k v t u (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HS:derives G (fact R (Succ B) Scope [Succ n;t])) (HB:derives G (Le (invoke Scope [n;u]) W)) :
  branch subst_above G B R (Succ B) (invoke Substitute [k;v;t;u]) (fact T (Succ W) Scope [n;u]).
Proof.
  unfold branch;change (derives (matrix subst_above R (Succ B) (invoke Substitute [k;v;t;u])::context 5 B G)
    (raise 5 (fact T (Succ W) Scope [n;u]))).
  unfold raise;rewrite fact_rename;cbn [map].
  pose proof (push 5 B G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity.
  pose proof (push 5 B G _ HL) as Hsmall;unfold raise in Hsmall;rewrite model_rename in Hsmall.
  pose proof (push 5 B G _ HM) as Hlarge;unfold raise in Hlarge;rewrite model_rename in Hlarge.
  pose proof (push 5 B G _ HS) as Hscope;unfold raise in Hscope;rewrite fact_rename in Hscope;cbn [map] in Hscope.
  pose proof (push 5 B G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  match goal with |-derives ?C _ =>
    pose proof (argument C subst_above R (Succ B) Substitute
      [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [k;v;t;u] 2 eq_refl (here _ _)) as Hinput;
    pose proof (argument C subst_above R (Succ B) Substitute
      [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [k;v;t;u] 3 eq_refl (here _ _)) as Houtput;
    pose proof (premise C subst_above R (Succ B) (invoke Substitute [k;v;t;u])
      1 Natural [Var 2;Succ (Var 4)] ltac:(cbn;lia) eq_refl (here _ _)) as Hfirst;
    pose proof (premise C subst_above R (Succ B) (invoke Substitute [k;v;t;u])
      2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as Hsecond
  end.
  cbn [nth] in Hinput,Houtput.
  match goal with |-derives ?C _ =>
    assert (Hvar:derives C (fact (up 5 R) (Succ (up 5 B)) Scope [Succ (up 5 n);unary TVar (Var 2)])) by
      (eapply two_equal;[apply eq_reflexivity|apply symmetry;exact Hinput|apply under;exact Hscope]);
    assert (Hindex:derives C (Le (Succ (Var 4)) (up 5 n))) by
      (apply reflects;eapply variable_bound;[apply under;exact Hsmall|exact Hvar|exact Hfirst])
  end.
  eapply two_equal;[apply eq_reflexivity|exact Houtput|].
  eapply (leaf _ true);[apply under;exact Hlarge| |exact Hindex|eapply query_bound;[exact Houtput|apply under;exact Hbound]].
  eapply lift_fact;[apply under;exact Hcapacity|apply under;exact Hsmall|apply under;exact Hlarge|exact Hsecond].
Defined.
End ArithmeticSubstitutionScopeAbove.
Print Assumptions ArithmeticSubstitutionScopeAbove.above_step.
