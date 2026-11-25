(** The original checker matrix on the literal doubled tower domain. Every
    quantifier in the matrix, including computation-witness quantifiers, is
    relativized. This proves trace elimination in EA; it does not supply the
    still-required bounded soundness deduction refuting BottomPredicate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticFormulaScopes ArithmeticScopedRenaming ArithmeticDomainSyntax ArithmeticDomainDeductions
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticPredicateAbsoluteness
  ArithmeticDoubleTowerDomain ArithmeticCheckerArithmetization.
Module ArithmeticCutCheckerTrace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticFormulaScopes.ArithmeticFormulaScopes
  ArithmeticScopedRenaming.ArithmeticScopedRenaming ArithmeticDomainSyntax.ArithmeticDomainSyntax
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticPredicateAbsoluteness.ArithmeticPredicateAbsoluteness
  ArithmeticCheckerArithmetization.ArithmeticCheckerArithmetization.
Local Definition D:=ArithmeticDoubleTowerDomain.domain.
Definition matrix_equivalence G (W:derives G (domain_at D 0)) (P:derives G (domain_at D 1)) :
  derives G (Iff (embed A) (relativize D (embed A))).
Proof.
  apply (bounded_absolute D ArithmeticDoubleTowerDomain.downward A 2 A_scope G).
  intros [|[|i]] H;[exact W|exact P|lia].
Defined.
Definition restricted_trace G (W:derives G (domain_at D 0)) (P:derives G (domain_at D 1)) :
  derives G (Imp (relativize D (embed A)) (shift_formula BottomPredicate)).
Proof.
  apply imp_intro;eapply imp_elim.
  - apply ArithmeticOrderDeductions.closed;exact checker_trace_deduction.
  - eapply backward;[apply matrix_equivalence;apply under;assumption|apply here].
Defined.
Definition closed_trace : derives [] (All (Imp (domain_at D 0)
  (All (Imp (domain_at D 0) (Imp (relativize D (embed A)) (shift_formula BottomPredicate)))))).
Proof.
  apply all_intro,imp_intro,all_intro,imp_intro;apply restricted_trace;[apply here|].
  apply assumption;cbn [In map];right;left;unfold shift_formula;rewrite at_rename;reflexivity.
Defined.
Definition consistency:=relativize D C.
Theorem consistency_shape : consistency=All (Imp (domain_at D 0)
  (All (Imp (domain_at D 0) (Not (relativize D (embed A)))))).
Proof. reflexivity. Qed.
Lemma scope_mono A : forall n m,n<=m->formula_scope n A->formula_scope m A.
Proof.
  induction A;intros n m H HA;cbn [formula_scope] in *;try tauto;try lia.
  - split;[eapply IHA1|eapply IHA2];eauto;tauto.
  - split;[eapply IHA1|eapply IHA2];eauto;tauto.
  - split;[eapply IHA1|eapply IHA2];eauto;tauto.
  - apply (IHA (S n) (S m));[lia|exact HA].
  - apply (IHA (S n) (S m));[lia|exact HA].
Qed.
Lemma relativized_scope A : forall n,formula_scope n A->formula_scope n (relativize D A).
Proof.
  induction A;intros n H;cbn [formula_scope relativize] in *;try tauto.
  - split;[apply IHA1|apply IHA2];tauto.
  - split;[apply IHA1|apply IHA2];tauto.
  - split;[apply IHA1|apply IHA2];tauto.
  - split;[|apply IHA,H].
    rewrite (unary_zero D ArithmeticDoubleTowerDomain.domain_scope).
    apply (scope_mono D 1 (S n));[lia|exact ArithmeticDoubleTowerDomain.domain_scope].
  - split;[|apply IHA,H].
    rewrite (unary_zero D ArithmeticDoubleTowerDomain.domain_scope).
    apply (scope_mono D 1 (S n));[lia|exact ArithmeticDoubleTowerDomain.domain_scope].
Qed.
Theorem consistency_closed : formula_scope 0 consistency.
Proof. apply relativized_scope,C_closed. Qed.
End ArithmeticCutCheckerTrace.
Print Assumptions ArithmeticCutCheckerTrace.matrix_equivalence.
Print Assumptions ArithmeticCutCheckerTrace.closed_trace.
Print Assumptions ArithmeticCutCheckerTrace.consistency_closed.
