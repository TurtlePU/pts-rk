(** Renaming the free invariant parameters leaves clause-local variables bound.
    This is a syntax theorem for the original finite clause laws. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality
  ArithmeticFormulaSubstitution ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticScopedRenaming
  ArithmeticTraceSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticClauseInvariant.
Module ArithmeticClauseRenaming.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticDomainSyntax.ArithmeticDomainSyntax
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticScopedRenaming.ArithmeticScopedRenaming
  ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Fixpoint lift_many n f:=match n with 0=>f|S n=>lift_rename (lift_many n f) end.
Lemma lift_many_next n f : lift_many n (lift_rename f)=lift_rename (lift_many n f).
Proof. induction n;cbn [lift_many];congruence. Qed.
Lemma lift_many_before n : forall f i,i<n->lift_many n f i=i.
Proof. induction n;intros f [|i] H;cbn [lift_many lift_rename];try lia;f_equal;apply IHn;lia. Qed.
Lemma lift_many_after n : forall f i,lift_many n f (n+i)=n+f i.
Proof. induction n;intros;cbn [lift_many lift_rename Nat.add];rewrite ?IHn;reflexivity. Qed.
Lemma alls_rename n A f : rename_formula f (alls n A)=alls n (rename_formula (lift_many n f) A).
Proof. revert f;induction n;intro f;cbn [alls rename_formula lift_many];rewrite ?IHn,?lift_many_next;reflexivity. Qed.
Lemma term_identity t : rename_term (fun i=>i) t=t.
Proof. induction t;cbn [rename_term];congruence. Qed.
Lemma local_term n t f : term_bound t<=n->rename_term (lift_many n f) t=t.
Proof. intro H;rewrite <-(term_identity t) at 2;apply term_local with (n:=n);[exact H|apply lift_many_before]. Qed.
Lemma renamed_instance A t f : rename_formula f (inst t A)=
  inst (rename_term f t) (rename_formula (lift_rename f) A).
Proof. unfold inst;rewrite rename_subst_formula,subst_rename_formula;
  apply subst_formula_ext;intros [|i];reflexivity. Qed.
Lemma parameters_rename n I f : rename_formula (lift_rename (lift_many n f)) (parameters n I)=
  parameters n (rename_formula (lift_rename f) I).
Proof. unfold parameters;rewrite !rename_formula_comp;apply rename_formula_ext;
  intros [|i];cbn [lift_rename];[reflexivity|rewrite lift_many_after;reflexivity]. Qed.
Lemma tests_fixed gs n f : Forall (fun g=>constraint_bound g<=n) gs ->
  rename_formula (lift_many n f) (functional (conjunction (map constraint_formula gs)))=
    functional (conjunction (map constraint_formula gs)).
Proof.
  intro H;induction H;cbn [map conjunction functional rename_formula rename_term];[reflexivity|].
  rewrite IHForall;f_equal;destruct x;cbn [constraint_formula functional rename_formula constraint_bound] in *;
    rewrite !local_term by lia;reflexivity.
Qed.
Lemma values_rename xs n I f : Forall (fun t=>term_bound t<=n) xs ->
  rename_formula (lift_many n f) (values (parameters n I) xs)=
    values (parameters n (rename_formula (lift_rename f) I)) xs.
Proof.
  intro H;induction H;cbn [values formulas map rename_formula rename_term];[reflexivity|].
  rewrite renamed_instance,local_term by exact H;rewrite parameters_rename.
  change (And (inst x (parameters n (rename_formula (lift_rename f) I)))
    (rename_formula (lift_many n f) (values (parameters n I) l))=
    And (inst x (parameters n (rename_formula (lift_rename f) I)))
      (values (parameters n (rename_formula (lift_rename f) I)) l)).
  rewrite IHForall;reflexivity.
Qed.
Lemma clause_rename I c f : rename_formula f (clause_law I c)=
  clause_law (rename_formula (lift_rename f) I) c.
Proof.
  unfold clause_law;rewrite alls_rename;unfold local_law;cbn [rename_formula].
  rewrite values_rename by (apply Forall_forall;intros t H;
    pose proof (maximum_member _ term_bound (premises c) t H);unfold local_count;lia).
  rewrite renamed_instance,parameters_rename,local_term by (unfold local_count;lia).
  unfold tests;rewrite tests_fixed;[reflexivity|].
  apply Forall_forall;intros g H;pose proof (maximum_member _ constraint_bound (guards c) g H);unfold local_count;lia.
Qed.
Lemma program_rename I P f : rename_formula f (program_law I P)=
  program_law (rename_formula (lift_rename f) I) P.
Proof. induction P;cbn [program_law formulas map rename_formula rename_term];[reflexivity|].
  rewrite clause_rename;f_equal;exact IHP. Qed.
End ArithmeticClauseRenaming.
Print Assumptions ArithmeticClauseRenaming.clause_rename.
Print Assumptions ArithmeticClauseRenaming.program_rename.
