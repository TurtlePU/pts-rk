(** Literal bounded Horn instances at an arbitrary query. Local witnesses,
    arithmetic guards and carrier bounds are preserved by substitution. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality
  ArithmeticFormulaSubstitution ArithmeticFormulaActions ArithmeticDigitSubstitution
  ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticTraceSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax ArithmeticPositiveSyntax ArithmeticBoundedHornOperator
  ArithmeticHornInstanceSyntax ArithmeticFiniteSetActions.
Module ArithmeticGroundHornSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Fixpoint lifts k s := match k with 0=>s | S k=>lifts k (lift_subst s) end.
Lemma lifts_next k s i : lifts k (lift_subst s) i=lift_subst (lifts k s) i.
Proof. revert s i;induction k;intros;cbn [lifts];[reflexivity|rewrite IHk;reflexivity]. Qed.
Lemma lifts_before k : forall s i,i<k->lifts k s i=Var i.
Proof. induction k;intros s [|i] H;try lia;cbn [lifts];rewrite lifts_next;
  cbn [lift_subst];[reflexivity|rewrite IHk by lia;reflexivity]. Qed.
Lemma lifts_after k : forall s i,lifts k s (k+i)=up k (s i).
Proof.
  induction k;intros;cbn [lifts];[unfold up;rewrite term_identity;reflexivity|].
  rewrite lifts_next;cbn [lift_subst Nat.add];rewrite IHk.
  unfold up,shift_term;rewrite rename_term_comp;apply rename_term_ext;intro j;lia.
Qed.
Lemma lifted_fixed t : forall k s,term_bound t<=k->subst_term (lifts k s) t=t.
Proof.
  induction t;intros k s H;cbn [term_bound] in H;cbn [subst_term];f_equal;auto;
    try (apply lifts_before;lia);first [apply IHt1|apply IHt2];lia.
Qed.
Lemma lifted_up k s t : subst_term (lifts k s) (up k t)=up k (subst_term s t).
Proof. unfold up;rewrite subst_rename_term,rename_subst_term;
  apply subst_term_ext;intro i;apply lifts_after. Qed.
Lemma block_subst k : forall V A s,subst_formula s (exists_block k V A)=
  exists_block k (subst_term s V) (subst_formula (lifts k s) A).
Proof. induction k;intros;cbn [exists_block BEx subst_formula lifts];[reflexivity|].
  rewrite IHk,lift_shift;reflexivity. Qed.
Lemma guards_fixed gs k s : Forall (fun g=>constraint_bound g<=k) gs->
  subst_formula (lifts k s) (functional (conjunction (map constraint_formula gs)))=
  functional (conjunction (map constraint_formula gs)).
Proof. intro H;induction H;cbn [map conjunction functional subst_formula subst_term];[reflexivity|].
  rewrite IHForall;f_equal;destruct x;cbn [constraint_formula functional subst_formula constraint_bound] in *;
    rewrite !lifted_fixed by lia;reflexivity. Qed.
Lemma references_subst ts k s T n : Forall (fun t=>term_bound t<=k) ts->
  subst_formula (lifts k s) (formula_of (references ts) T n)=
  formula_of (references ts) (subst_term (lifts k s) T) (subst_term (lifts k s) n).
Proof. intro H;induction H;cbn [references formula_of subst_formula subst_term];[reflexivity|].
  rewrite member_subst,!(lifted_fixed x k s H),IHForall;reflexivity. Qed.
Definition matrix c T n t:=And (Eq (head c) (up (local_count c) t))
  (And (tests c) (values (predicate (up (local_count c) T) (up (local_count c) n)) (premises c))).
Definition clause_at c V T n t:=inst t
  (formula_of (clause_operator (shift_term V) c) (shift_term T) (shift_term n)).
Definition program_at P V T n t:=inst t
  (formula_of (operator P (shift_term V)) (shift_term T) (shift_term n)).
Lemma clause_exact c V T n t : clause_at c V T n t=exists_block (local_count c) V (matrix c T n t).
Proof.
  unfold clause_at,clause_operator,inst;rewrite witnesses_formula,block_subst,instantiate_shift_term.
  cbn [formula_of subst_formula subst_term].
  rewrite (lifted_fixed _ _ _ (head_bound c)).
  pose proof (lifts_after (local_count c) (replace_zero t) 0) as E.
  rewrite Nat.add_0_r in E;cbn [replace_zero] in E;rewrite E.
  unfold tests;rewrite guards_fixed by apply guard_bounds.
  rewrite references_subst by apply premise_bounds.
  rewrite !lifted_up,!instantiate_shift_term,reference_values;reflexivity.
Qed.
Lemma program_nil V T n t : program_at [] V T n t=Bot.
Proof. reflexivity. Qed.
Lemma program_cons c P V T n t : program_at (c::P) V T n t=
  Or (clause_at c V T n t) (program_at P V T n t).
Proof. reflexivity. Qed.
End ArithmeticGroundHornSyntax.
Print Assumptions ArithmeticGroundHornSyntax.clause_exact.
