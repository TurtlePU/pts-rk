(** Binder/application substitution scope preservation across the source and
    target finite models. Shifted, possibly discarded replacements are covered. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeViews
  ArithmeticScopeWeakeningSteps ArithmeticScopeCarrier ArithmeticSubstitutionScopeSyntax.
Module ArithmeticSubstitutionScopeNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors
  ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeViews.ArithmeticScopeViews
  ArithmeticScopeWeakeningSteps.ArithmeticScopeWeakeningSteps ArithmeticScopeCarrier.ArithmeticScopeCarrier
  ArithmeticSubstitutionScopeSyntax.ArithmeticSubstitutionScopeSyntax.
Definition next_scope G q R B n t (H:derives G (fact R (Succ B) Scope [next q (Succ n);t])) :
  derives G (fact R (Succ B) Scope [Succ (next q n);t]).
Proof. destruct q;exact H. Defined.
Definition replacement_scope G q B W R T n v w (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HN:derives G (Le (Succ n) B)) (HV:derives G (fact T (Succ W) Scope [n;v]))
  (HF:derives G (link q R (Succ B) v w)) : derives G (fact T (Succ W) Scope [next q n;w]).
Proof. destruct q.
  - exact (lift_scope G B W R T n Zero v w HC HL HM HN HV HF).
  - exact (lift_scope G B W R T n Zero v w HC HL HM HN HV HF).
  - eapply two_equal;[apply eq_reflexivity|exact HF|exact HV].
Defined.
Definition node_step G q B W R T n k v t u (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HP:derives G (before (property B W R T) t)) (HK:derives G (Le k n))
  (HS:derives G (fact R (Succ B) Scope [Succ n;t])) (HV:derives G (fact T (Succ W) Scope [n;v]))
  (HB:derives G (Le (invoke Scope [n;u]) W)) :
  branch (clause q) G B R (Succ B) (invoke Substitute [k;v;t;u]) (fact T (Succ W) Scope [n;u]).
Proof.
  unfold branch;unfold raise;rewrite fact_rename;cbn [map].
  pose proof (push (local_count (clause q)) B G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity.
  pose proof (push (local_count (clause q)) B G _ HL) as Hsmall;unfold raise in Hsmall;rewrite model_rename in Hsmall.
  pose proof (push (local_count (clause q)) B G _ HM) as Hlarge;unfold raise in Hlarge;rewrite model_rename in Hlarge.
  pose proof (push (local_count (clause q)) B G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push (local_count (clause q)) B G _ HK) as Hcut;unfold raise in Hcut;cbn [rename_formula] in Hcut.
  pose proof (push (local_count (clause q)) B G _ HS) as Hscope;unfold raise in Hscope;rewrite fact_rename in Hscope;cbn [map] in Hscope.
  pose proof (push (local_count (clause q)) B G _ HV) as Hvalue;unfold raise in Hvalue;rewrite fact_rename in Hvalue;cbn [map] in Hvalue.
  pose proof (push (local_count (clause q)) B G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  match goal with |-derives ?C _ =>
    pose proof (argument C (clause q) R (Succ B) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;v;t;u] 0 (head_exact q) (here _ _)) as Hk;
    pose proof (argument C (clause q) R (Succ B) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;v;t;u] 1 (head_exact q) (here _ _)) as Hv;
    pose proof (argument C (clause q) R (Succ B) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;v;t;u] 2 (head_exact q) (here _ _)) as Hi;
    pose proof (argument C (clause q) R (Succ B) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;v;t;u] 3 (head_exact q) (here _ _)) as Ho;
    pose proof (first_premise C q R (Succ B) (invoke Substitute [k;v;t;u]) (here _ _)) as Hfirst;
    pose proof (second_premise C q R (Succ B) (invoke Substitute [k;v;t;u]) (here _ _)) as Hsecond;
    pose proof (link_premise C q R (Succ B) (invoke Substitute [k;v;t;u]) (here _ _)) as Hlink
  end.
  cbn [nth] in Hk,Hv,Hi,Ho.
  set (d:=local_count (clause q)) in *.
  match goal with |-derives ?C _ =>
    assert (Hnode:derives C (fact (up d R) (Succ (up d B)) Scope [Succ (up d n);binary (tag q) (Var 2) (Var 3)])) by
      (eapply two_equal;[apply eq_reflexivity|apply symmetry;exact Hi|apply under;exact Hscope]);
    pose proof (node_children C q (up d B) (up d R) (Succ (up d n)) (Var 2) (Var 3) (under _ _ _ Hsmall) Hnode) as Hchildren;
    assert (Hlocalvalue:derives C (fact (up d T) (Succ (up d W)) Scope [up d n;Var 1])) by
      (eapply two_equal;[apply eq_reflexivity|apply symmetry;exact Hv|apply under;exact Hvalue]);
    assert (Hkn:derives C (Le (Var 0) (up d n))) by
      (eapply left_equality;[apply symmetry;exact Hk|apply under;exact Hcut]);
    assert (Hlength:derives C (Le (Succ (up d n)) (up d B))) by
      (apply reflects;exact (field_bound C (up d R) (Succ (up d B)) Scope [Succ (up d n);binary (tag q) (Var 2) (Var 3)] 0 Hnode));
    assert (Hnext:derives C (fact (up d T) (Succ (up d W)) Scope [next q (up d n);replacement q])) by
      (eapply replacement_scope;[apply under;exact Hcapacity|apply under;exact Hsmall|apply under;exact Hlarge|exact Hlength|exact Hlocalvalue|exact Hlink]);
    assert (HU1:derives C (at_code (up d B) (up d W) (up d R) (up d T) (Var 2))) by
      (eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact Hi|apply first_bound]]);
    assert (HU2:derives C (at_code (up d B) (up d W) (up d R) (up d T) (Var 3))) by
      (eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact Hi|apply second_bound]])
  end.
  eapply two_equal;[apply eq_reflexivity|exact Ho|].
  eapply node;[apply under;exact Hlarge| | |eapply query_bound;[exact Ho|apply under;exact Hbound]].
  - eapply use_at;[exact HU1|exact Hkn|eapply and_left;exact Hchildren|exact Hlocalvalue|exact Hfirst].
  - eapply use_at;[exact HU2|apply next_monotone;exact Hkn| |exact Hnext|exact Hsecond].
    apply next_scope;eapply and_right;exact Hchildren.
Defined.
End ArithmeticSubstitutionScopeNodes.
Print Assumptions ArithmeticSubstitutionScopeNodes.replacement_scope.
Print Assumptions ArithmeticSubstitutionScopeNodes.node_step.
