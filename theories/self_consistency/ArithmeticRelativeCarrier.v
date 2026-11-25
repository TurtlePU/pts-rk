(** Relative Horn instances are monotone in their local carrier and
    original external table. Recursive facts are retained literally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticBoundedClauseSyntax
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticHornInstanceSyntax
  ArithmeticPositiveSyntax ArithmeticPositiveMonotonicity ArithmeticPositiveCarrier ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions ArithmeticRelativeHornConstruction ArithmeticRelativeInstanceSyntax.
Module ArithmeticRelativeCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax.
Definition values_monotone G xs R m S p (HB:derives G (Le m p)) (HI:derives G (included R S m))
  (HF:derives G (values (predicate R m) xs)) : derives G (values (predicate S p) xs).
Proof.
  rewrite <-reference_values in HF;rewrite <-reference_values.
  eapply ArithmeticPositiveCarrier.monotone;[exact HB|].
  eapply ArithmeticPositiveMonotonicity.monotone;[exact HI|exact HF].
Defined.
Definition rule_monotone G r V W R m S p T n t (HV:derives G (Le V W))
  (HB:derives G (Le m p)) (HI:derives G (included R S m))
  (HF:derives G (rule_at r V R m T n t)) : derives G (rule_at r W S p T n t).
Proof.
  set (k:=local_count (body r)).
  pose proof (push k V G _ HV) as Hlocals;unfold raise in Hlocals;cbn [rename_formula] in Hlocals.
  pose proof (push k V G _ HB) as Hsize;unfold raise in Hsize;cbn [rename_formula] in Hsize.
  pose proof (push k V G _ HI) as Hinclude;unfold raise in Hinclude;rewrite included_rename in Hinclude.
  rewrite rule_exact in HF;eapply eliminate;[|exact HF].
  unfold raise;rewrite at_rename;fold k.
  eapply (rule_instance _ r _ _ _ _ _ Var).
  - intros i Ei;eapply transitive;[apply under;apply variable_bound;exact Ei|apply under;exact Hlocals].
  - rewrite assigned_fixed by apply head_bound;eapply and_left;apply here.
  - rewrite assigned_tests_fixed;eapply and_left;eapply and_right;apply here.
  - rewrite assigned_list_fixed by apply recursive_bounds.
    eapply and_left;eapply and_right;eapply and_right;apply here.
  - rewrite assigned_list_fixed by apply external_bounds.
    eapply values_monotone;[apply under;exact Hsize|apply under;exact Hinclude|].
    eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition program_monotone P : forall G V W R m S p T n t,derives G (Le V W)->
  derives G (Le m p)->derives G (included R S m)->derives G (program_at P V R m T n t)->
  derives G (program_at P W S p T n t).
Proof.
  induction P;intros G V W R m S p T n t HV HB HI HF;[exact HF|].
  change (derives G (Or (rule_at a V R m T n t) (program_at P V R m T n t))) in HF.
  eapply or_elim;[exact HF|apply or_left;eapply rule_monotone|apply or_right;eapply IHP];
    [apply under;exact HV|apply under;exact HB|apply under;exact HI|apply here|
     apply under;exact HV|apply under;exact HB|apply under;exact HI|apply here].
Defined.
Definition operator_monotone G P V W R m S p T n (HV:derives G (Le V W))
  (HB:derives G (Le m p)) (HI:derives G (included R S m))
  (HF:derives G (formula_of (operator P V R m) T n)) : derives G (formula_of (operator P W S p) T n).
Proof. rewrite <-program_self in HF;rewrite <-program_self.
  eapply program_monotone;[exact HV|exact HB|exact HI|exact HF]. Defined.
End ArithmeticRelativeCarrier.
Print Assumptions ArithmeticRelativeCarrier.rule_monotone.
Print Assumptions ArithmeticRelativeCarrier.operator_monotone.
