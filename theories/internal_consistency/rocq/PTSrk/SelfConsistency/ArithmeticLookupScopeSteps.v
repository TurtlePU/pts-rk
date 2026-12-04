(** Both literal Lookup clauses preserve scope through the actual context
    extension and enclosing Shift, with parent induction only in the successor case. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticCheckerProgram
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticLookupCases
  ArithmeticScopeCarrier ArithmeticLookupScopeSyntax ArithmeticLookupScopeValues.
Module ArithmeticLookupScopeSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLookupCases.ArithmeticLookupCases
  ArithmeticScopeCarrier.ArithmeticScopeCarrier ArithmeticLookupScopeSyntax.ArithmeticLookupScopeSyntax
  ArithmeticLookupScopeValues.ArithmeticLookupScopeValues.
Definition clause_step G step B W R T n g i u (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HP:derives G (before (property B W R T) g)) (HG:derives G (fact R (Succ B) Context [n;g])) :
  branch (clause step) G B R (Succ B) (invoke Lookup [g;i;u]) (fact T (Succ W) Scope [n;u]).
Proof.
  unfold branch,raise;rewrite fact_rename;cbn [map].
  pose proof (push (local_count (clause step)) B G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity.
  pose proof (push (local_count (clause step)) B G _ HL) as Hsmall;unfold raise in Hsmall;rewrite model_rename in Hsmall.
  pose proof (push (local_count (clause step)) B G _ HM) as Hlarge;unfold raise in Hlarge;rewrite model_rename in Hlarge.
  pose proof (push (local_count (clause step)) B G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push (local_count (clause step)) B G _ HG) as Hcontext;unfold raise in Hcontext;rewrite fact_rename in Hcontext;cbn [map] in Hcontext.
  match goal with |-derives ?C _ =>
    pose proof (argument C (clause step) R (Succ B) Lookup [binary GExtend (Var 0) (Var 1);index step;output step]
      [g;i;u] 0 (head_exact step) (here _ _)) as Hinput;
    pose proof (argument C (clause step) R (Succ B) Lookup [binary GExtend (Var 0) (Var 1);index step;output step]
      [g;i;u] 2 (head_exact step) (here _ _)) as Houtput;
    pose proof (shift_premise C step R (Succ B) (invoke Lookup [g;i;u]) (here _ _)) as Hshift
  end.
  cbn [nth] in Hinput,Houtput.
  eapply two_equal;[apply eq_reflexivity|exact Houtput|].
  eapply after_extension;[apply under;exact Hcapacity|apply under;exact Hsmall|apply under;exact Hlarge| |exact Hshift|].
  - eapply two_equal;[apply eq_reflexivity|apply symmetry;exact Hinput|apply under;exact Hcontext].
  - destruct step.
    + eapply parent_successor.
      * eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact Hinput|apply first_bound]].
      * exact (lookup_premise _ R (Succ B) (invoke Lookup [g;i;u]) (here _ _)).
    + apply parent_zero;[apply under;exact Hcapacity|apply under;exact Hsmall|apply under;exact Hlarge].
Defined.
End ArithmeticLookupScopeSteps.
Print Assumptions ArithmeticLookupScopeSteps.clause_step.
