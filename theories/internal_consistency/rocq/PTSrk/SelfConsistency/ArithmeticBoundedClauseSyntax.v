(** Bound the original clause locals without changing any head, guard, premise,
    or table reference. The head guard is discharged by the original digit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality ArithmeticFormulaActions
  ArithmeticTraceSyntax ArithmeticTableDigits ArithmeticDigitSubstitution ArithmeticHornProofs
  ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticClauseRenaming ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticClauseWitnessBounds ArithmeticInductionSyntax.
Module ArithmeticBoundedClauseSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTraceSyntax.ArithmeticTraceSyntax
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseWitnessBounds.ArithmeticClauseWitnessBounds ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Definition certificate c V T b i := exists_block (local_count c) V
  (functional (clause_body c (up (local_count c) T) (up (local_count c) b) (up (local_count c) i))).
Fixpoint certificates P V T b i := match P with
| []=>Bot | c::P=>Or (certificate c V T b i) (certificates P V T b i) end.
Definition guarded_law I V c := Imp (tests c) (Imp (values I (premises c))
  (Imp (Le (head c) V) (inst (head c) I))).
Definition clause_law I V c := alls (local_count c) V
  (guarded_law (parameters (local_count c) I) (up (local_count c) V) c).
Definition program_law I V P := formulas (map (clause_law I V) P).
Lemma head_bound c : term_bound (head c)<=local_count c.
Proof. unfold local_count;lia. Qed.
Lemma premise_bounds c : Forall (fun t=>term_bound t<=local_count c) (premises c).
Proof. apply Forall_forall;intros t H;pose proof (maximum_member _ term_bound (premises c) t H);unfold local_count;lia. Qed.
Lemma guard_bounds c : Forall (fun g=>constraint_bound g<=local_count c) (guards c).
Proof. apply Forall_forall;intros g H;pose proof (maximum_member _ constraint_bound (guards c) g H);unfold local_count;lia. Qed.
Lemma up_rename n t f : rename_term (lift_many n f) (up n t)=up n (rename_term f t).
Proof. unfold up;rewrite !rename_term_comp;apply rename_term_ext;intro j;apply lift_many_after. Qed.
Lemma block_rename k : forall V A f,rename_formula f (exists_block k V A)=
  exists_block k (rename_term f V) (rename_formula (lift_many k f) A).
Proof. induction k;intros;cbn [exists_block BEx rename_formula];[reflexivity|].
  rewrite IHk,rename_shift,lift_many_next;reflexivity. Qed.
Lemma all_block_rename k : forall V A f,rename_formula f (alls k V A)=
  alls k (rename_term f V) (rename_formula (lift_many k f) A).
Proof. induction k;intros;cbn [alls BAll rename_formula];[reflexivity|].
  rewrite IHk,rename_shift,lift_many_next;reflexivity. Qed.
Lemma earlier_rename T b i t f : rename_formula f (functional (earlier T b i t))=
  functional (earlier (rename_term f T) (rename_term f b) (rename_term f i) (rename_term f t)).
Proof. unfold earlier;cbn [functional rename_formula rename_term];rewrite digit_rename,!rename_shift;reflexivity. Qed.
Lemma premises_rename ts n T b i f : Forall (fun t=>term_bound t<=n) ts->
  rename_formula (lift_many n f) (functional (conjunction (map (earlier T b i) ts)))=
  functional (conjunction (map (earlier (rename_term (lift_many n f) T)
    (rename_term (lift_many n f) b) (rename_term (lift_many n f) i)) ts)).
Proof. intro H;induction H;cbn [map conjunction functional rename_formula rename_term];[reflexivity|].
  match goal with |- _ = ?R => change (And (rename_formula (lift_many n f) (functional (earlier T b i x)))
    (rename_formula (lift_many n f) (functional (conjunction (map (earlier T b i) l))))=R) end.
  rewrite earlier_rename,(local_term n x f H),IHForall;reflexivity. Qed.
Lemma body_rename c T b i f : rename_formula (lift_many (local_count c) f)
  (functional (clause_body c T b i))=
  functional (clause_body c (rename_term (lift_many (local_count c) f) T)
    (rename_term (lift_many (local_count c) f) b) (rename_term (lift_many (local_count c) f) i)).
Proof. unfold clause_body;cbn [functional rename_formula];rewrite digit_rename,(local_term _ _ f (head_bound c)).
  rewrite tests_fixed by apply guard_bounds;rewrite premises_rename by apply premise_bounds;reflexivity. Qed.
Lemma certificate_rename c V T b i f : rename_formula f (certificate c V T b i)=
  certificate c (rename_term f V) (rename_term f T) (rename_term f b) (rename_term f i).
Proof. unfold certificate;rewrite block_rename,body_rename,!up_rename;reflexivity. Qed.
Lemma certificate_exact w rho c T b i : clause_certificate w rho c T b i=
  certificate c (Var w) (rename_term rho T) (rename_term rho b) (rename_term rho i).
Proof. unfold clause_certificate,certificate;rewrite body_rename,!up_rename;reflexivity. Qed.
Lemma certificates_exact P w rho T b i : program_certificate P w rho T b i=
  certificates P (Var w) (rename_term rho T) (rename_term rho b) (rename_term rho i).
Proof. induction P;cbn [program_certificate certificates];rewrite ?certificate_exact,?IHP;reflexivity. Qed.
Lemma law_rename I V c f : rename_formula f (clause_law I V c)=
  clause_law (rename_formula (lift_rename f) I) (rename_term f V) c.
Proof. unfold clause_law;rewrite all_block_rename;unfold guarded_law;cbn [rename_formula].
  rewrite values_rename by apply premise_bounds.
  rewrite renamed_instance,parameters_rename,!(local_term _ _ f (head_bound c)).
  rewrite up_rename;unfold tests;rewrite tests_fixed by apply guard_bounds;reflexivity. Qed.
Lemma laws_rename I V P f : rename_formula f (program_law I V P)=
  program_law (rename_formula (lift_rename f) I) (rename_term f V) P.
Proof. induction P;cbn [program_law formulas map rename_formula rename_term];[reflexivity|].
  rewrite law_rename;f_equal;exact IHP. Qed.
End ArithmeticBoundedClauseSyntax.
Print Assumptions ArithmeticBoundedClauseSyntax.certificate_exact.
Print Assumptions ArithmeticBoundedClauseSyntax.laws_rename.
