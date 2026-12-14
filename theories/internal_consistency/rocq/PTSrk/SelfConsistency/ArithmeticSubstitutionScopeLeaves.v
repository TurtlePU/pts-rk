(** Sort, below-cutoff and selected-variable cases of original substitution
    scope preservation, using the actual source numeral facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticHornProofs
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors
  ArithmeticScopeWeakeningSteps ArithmeticScopeCarrier.
Module ArithmeticSubstitutionScopeLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeWeakeningSteps.ArithmeticScopeWeakeningSteps
  ArithmeticScopeCarrier.ArithmeticScopeCarrier.
Definition unmodified (variable:bool):=if variable then subst_below else subst_sort.
Lemma unmodified_size variable : local_count (unmodified variable)=4.
Proof. destruct variable;reflexivity. Qed.
Lemma unmodified_head variable : head (unmodified variable)=invoke Substitute
  [Var 0;Var 1;unary (leaf_tag variable) (Var 2);unary (leaf_tag variable) (Var 2)].
Proof. destruct variable;reflexivity. Qed.
Definition unmodified_natural G variable R n h (H:derives G (matrix (unmodified variable) R n h)) :
  derives G (fact (up 4 R) (up 4 n) Natural [Var 2;Var 3]).
Proof. destruct variable;match type of H with derives _ (matrix ?c _ _ _) =>
  exact (premise G c R n h 1 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl H) end. Defined.
Definition unmodified_guard G variable R n h (H:derives G (matrix (unmodified variable) R n h)) :
  derives G (condition variable (Var 0) (Var 3)).
Proof. destruct variable;[exact (and_left _ _ _ (tests G subst_below R n h H))|apply eq_reflexivity]. Defined.
Definition unmodified_step G variable B W R T n k v t u (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k n)) (HB:derives G (Le (invoke Scope [n;u]) W)) :
  branch (unmodified variable) G B R (Succ B) (invoke Substitute [k;v;t;u]) (fact T (Succ W) Scope [n;u]).
Proof.
  unfold branch;rewrite unmodified_size;unfold raise;rewrite fact_rename;cbn [map].
  pose proof (push 4 B G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity.
  pose proof (push 4 B G _ HL) as Hsmall;unfold raise in Hsmall;rewrite model_rename in Hsmall.
  pose proof (push 4 B G _ HM) as Hlarge;unfold raise in Hlarge;rewrite model_rename in Hlarge.
  pose proof (push 4 B G _ HK) as Hcut;unfold raise in Hcut;cbn [rename_formula] in Hcut.
  pose proof (push 4 B G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  match goal with |-derives ?C _ =>
    pose proof (argument C (unmodified variable) R (Succ B) Substitute
      [Var 0;Var 1;unary (leaf_tag variable) (Var 2);unary (leaf_tag variable) (Var 2)] [k;v;t;u] 0 (unmodified_head variable) (here _ _)) as Hindex;
    pose proof (argument C (unmodified variable) R (Succ B) Substitute
      [Var 0;Var 1;unary (leaf_tag variable) (Var 2);unary (leaf_tag variable) (Var 2)] [k;v;t;u] 3 (unmodified_head variable) (here _ _)) as Houtput;
    pose proof (unmodified_natural C variable R (Succ B) (invoke Substitute [k;v;t;u]) (here _ _)) as Hnum;
    pose proof (unmodified_guard C variable R (Succ B) (invoke Substitute [k;v;t;u]) (here _ _)) as Hguard
  end.
  rewrite unmodified_size in Hindex,Houtput;cbn [nth] in Hindex,Houtput.
  eapply two_equal;[apply eq_reflexivity|exact Houtput|].
  eapply leaf;[apply under;exact Hlarge| | |eapply query_bound;[exact Houtput|apply under;exact Hbound]].
  - eapply lift_fact;[apply under;exact Hcapacity|apply under;exact Hsmall|apply under;exact Hlarge|exact Hnum].
  - destruct variable;[|apply eq_reflexivity].
    eapply transitive;[eapply right_equality;[exact Hindex|exact Hguard]|apply under;exact Hcut].
Defined.
Definition selected_step G B W R T n k v t u (HV:derives G (fact T (Succ W) Scope [n;v])) :
  branch subst_selected G B R (Succ B) (invoke Substitute [k;v;t;u]) (fact T (Succ W) Scope [n;u]).
Proof.
  unfold branch;change (derives (matrix subst_selected R (Succ B) (invoke Substitute [k;v;t;u])::context 3 B G)
    (raise 3 (fact T (Succ W) Scope [n;u]))).
  unfold raise;rewrite fact_rename;cbn [map].
  pose proof (push 3 B G _ HV) as Hvalue;unfold raise in Hvalue;rewrite fact_rename in Hvalue;cbn [map] in Hvalue.
  eapply two_equal;[apply eq_reflexivity| |apply under;exact Hvalue].
  exact (copied _ subst_selected R (Succ B) Substitute [Var 0;Var 1;unary TVar (Var 2);Var 1]
    [k;v;t;u] 1 3 eq_refl eq_refl (here _ _)).
Defined.
End ArithmeticSubstitutionScopeLeaves.
Print Assumptions ArithmeticSubstitutionScopeLeaves.unmodified_step.
Print Assumptions ArithmeticSubstitutionScopeLeaves.selected_step.
