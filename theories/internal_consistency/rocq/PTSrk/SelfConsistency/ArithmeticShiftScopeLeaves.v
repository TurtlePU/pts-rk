(** Original Shift leaves preserve scope. The unchanged leaves share one
    argument; the incremented variable uses the original output numeral fact. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticCheckerProgram
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticScopeConstructors ArithmeticScopeViews ArithmeticScopeWeakening ArithmeticScopeWeakeningSteps.
Module ArithmeticShiftScopeLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeViews.ArithmeticScopeViews
  ArithmeticScopeWeakening.ArithmeticScopeWeakening ArithmeticScopeWeakeningSteps.ArithmeticScopeWeakeningSteps.
Definition copy_step G c W T n k t u args (EH:head c=invoke Shift args)
  (EQ:nth 1 args Zero=nth 2 args Zero) (HL:derives G (model W T (Succ W)))
  (HS:derives G (fact T (Succ W) Scope [n;t])) (HB:derives G (Le (invoke Scope [Succ n;u]) W)) :
  branch c G W T (Succ W) (invoke Shift [k;t;u]) (fact T (Succ W) Scope [Succ n;u]).
Proof.
  unfold branch,raise;rewrite fact_rename;cbn [map].
  pose proof (push (local_count c) W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push (local_count c) W G _ HS) as Hscope;unfold raise in Hscope;rewrite fact_rename in Hscope;cbn [map] in Hscope.
  pose proof (push (local_count c) W G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  match goal with |-derives ?C _ =>pose proof (copied C c T (Succ W) Shift args [k;t;u] 1 2 EH EQ (here _ _)) as HE end.
  cbn [nth] in HE.
  eapply two_equal;[apply eq_reflexivity|exact HE|].
  eapply scope_weaken;[apply under;exact HM|apply successor_right,reflexive|apply under;exact Hscope|].
  eapply query_bound;[exact HE|apply under;exact Hbound].
Defined.
Definition above_step G W T n k t u (HL:derives G (model W T (Succ W)))
  (HS:derives G (fact T (Succ W) Scope [n;t])) (HB:derives G (Le (invoke Scope [Succ n;u]) W)) :
  branch shift_above G W T (Succ W) (invoke Shift [k;t;u]) (fact T (Succ W) Scope [Succ n;u]).
Proof.
  unfold branch;change (derives (matrix shift_above T (Succ W) (invoke Shift [k;t;u])::context 4 W G)
    (raise 4 (fact T (Succ W) Scope [Succ n;u]))).
  unfold raise;rewrite fact_rename;cbn [map].
  pose proof (push 4 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 4 W G _ HS) as Hscope;unfold raise in Hscope;rewrite fact_rename in Hscope;cbn [map] in Hscope.
  pose proof (push 4 W G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  match goal with |-derives ?C _ =>
    pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 1 eq_refl (here _ _)) as Hinput;
    pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 2 eq_refl (here _ _)) as Houtput;
    pose proof (premise C shift_above T (Succ W) (invoke Shift [k;t;u]) 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as Hfirst;
    pose proof (premise C shift_above T (Succ W) (invoke Shift [k;t;u]) 1 Natural [Var 3;Succ (Var 2)] ltac:(cbn;lia) eq_refl (here _ _)) as Hsecond
  end.
  cbn [nth] in Hinput,Houtput.
  match goal with |-derives ?C _ =>
    assert (Hvar:derives C (fact (up 4 T) (Succ (up 4 W)) Scope [up 4 n;unary TVar (Var 1)])) by
      (eapply two_equal;[apply eq_reflexivity|apply symmetry;exact Hinput|apply under;exact Hscope]);
    assert (Hindex:derives C (Le (Succ (Var 2)) (up 4 n))) by
      (eapply variable_bound;[apply under;exact HM|exact Hvar|exact Hfirst])
  end.
  eapply two_equal;[apply eq_reflexivity|exact Houtput|].
  eapply (leaf _ true);[apply under;exact HM|exact Hsecond|apply successor_monotone;exact Hindex|].
  eapply query_bound;[exact Houtput|apply under;exact Hbound].
Defined.
End ArithmeticShiftScopeLeaves.
Print Assumptions ArithmeticShiftScopeLeaves.copy_step.
Print Assumptions ArithmeticShiftScopeLeaves.above_step.
