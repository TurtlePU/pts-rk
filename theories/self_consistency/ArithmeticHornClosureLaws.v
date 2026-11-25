(** Finite positive closure derives every bounded law of the ORIGINAL program.
    Closure is later supplied by the constructed least finite relation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
  ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
  ArithmeticClauseInvariant ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments ArithmeticPositiveSyntax
  ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax ArithmeticHornInstanceDeductions.
Module ArithmeticHornClosureLaws.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornOperatorActions.ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticHornInstanceDeductions.ArithmeticHornInstanceDeductions.
Lemma instance_formula p T n h : inst h (formula_of p (shift_term T) (shift_term n))=
  formula_of (substitute (replace_zero h) p) T n.
Proof. unfold inst;rewrite formula_subst,!instantiate_shift_term;reflexivity. Qed.
Definition select_clause k : forall P c V T n h G,nth_error P k=Some c->
  derives G (inst h (formula_of (clause_operator V c) T n))->
  derives G (inst h (formula_of (operator P V) T n)).
Proof.
  induction k;intros [|a P] c V T n h G E H;cbn [nth_error] in E;try discriminate.
  - inversion E;subst;apply or_left;exact H.
  - apply or_right;eapply IHk;[exact E|exact H].
Defined.
Definition clause_law_from_closed G P c k V T (E:nth_error P k=Some c)
  (HC:derives G (closed (operator P (shift_term V)) T (Succ V))) :
  derives G (clause_law (predicate T (Succ V)) V c).
Proof.
  pose proof (push (local_count c) V G _ HC) as Hmodel.
  unfold raise in Hmodel;rewrite closed_rename,operator_rename in Hmodel.
  apply ArithmeticBoundedQuantifierBlocks.introduce.
  unfold guarded_law,parameters;rewrite predicate_rename,predicate_inst.
  apply imp_intro,imp_intro,imp_intro,and_intro.
  - apply successor_monotone,here.
  - eapply imp_elim.
    + eapply use_closed;[relax Hmodel|apply successor_monotone,here].
    + rewrite <-instance_formula.
      eapply select_clause;[exact E|].
      apply clause_instance.
      * intros i Hi;pose proof (variable_bound (local_count c) V G i Hi) as B;relax B.
      * apply eq_reflexivity.
      * apply under,under,here.
      * apply under,here.
Defined.
Definition assemble P : forall G I V,
  (forall k c,nth_error P k=Some c->derives G (clause_law I V c))->
  derives G (program_law I V P).
Proof.
  induction P as [|c P IH];intros G I V H.
  - apply eq_reflexivity.
  - apply and_intro;[apply (H 0 c eq_refl)|].
    apply IH;intros k d E;exact (H (S k) d E).
Defined.
Definition program_laws G P V T (HC:derives G (closed (operator P (shift_term V)) T (Succ V))) :
  derives G (program_law (predicate T (Succ V)) V P).
Proof. apply assemble;intros k c E;eapply clause_law_from_closed;[exact E|exact HC]. Defined.
End ArithmeticHornClosureLaws.
Print Assumptions ArithmeticHornClosureLaws.clause_law_from_closed.
Print Assumptions ArithmeticHornClosureLaws.program_laws.
