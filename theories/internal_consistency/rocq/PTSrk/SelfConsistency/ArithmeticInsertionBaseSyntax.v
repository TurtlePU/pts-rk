(** Admissible insertion bases form an actual finite table. Each entry
    retains a well-formed extension, independent raw Context and original bounded
    fields; no typing or scope property is inferred from a table's existence. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors
  ArithmeticContextInsertionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions.
Module ArithmeticInsertionBaseSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition head n D A:=invoke (slot Wf) [Succ n;binary GExtend D A].
Definition matrix M Q X T h n D A:=And (Eq (head n D A) h)
  (And (fact T (Succ X) (slot Wf) [Succ n;binary GExtend D A])
    (fact Q (Succ M) Context [Succ n;binary GExtend D A])).
Definition entries seed M Q X T h:=exists_block 3 seed
  (matrix (up 3 M) (up 3 Q) (up 3 X) (up 3 T) (up 3 h) (Var 0) (Var 1) (Var 2)).
Definition property seed M Q X T:=entries (shift_term seed) (shift_term M) (shift_term Q)
  (shift_term X) (shift_term T) (Var 0).
Definition table seed M Q X T H:=realizes (property seed M Q X T) H (Succ X).
Lemma matrix_bounded M Q X T h n D A : bounded (matrix M Q X T h n D A).
Proof. unfold matrix;apply bounded_and;[constructor|apply bounded_and;apply fact_bounded]. Qed.
Lemma entries_bounded seed M Q X T h : bounded (entries seed M Q X T h).
Proof. apply exists_bounded,matrix_bounded. Qed.
Lemma property_bounded seed M Q X T : bounded (property seed M Q X T).
Proof. apply entries_bounded. Qed.
Lemma table_bounded seed M Q X T H : bounded (table seed M Q X T H).
Proof. apply realizes_bounded,property_bounded. Qed.
Lemma head_rename n D A f : rename_term f (head n D A)=head (rename_term f n) (rename_term f D) (rename_term f A).
Proof. unfold head;rewrite invoke_rename;cbn [map rename_term];rewrite binary_rename;reflexivity. Qed.
Lemma head_subst n D A f : subst_term f (head n D A)=head (subst_term f n) (subst_term f D) (subst_term f A).
Proof. unfold head;rewrite invoke_subst;cbn [map subst_term];rewrite ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma matrix_rename M Q X T h n D A f : rename_formula f (matrix M Q X T h n D A)=
  matrix (rename_term f M) (rename_term f Q) (rename_term f X) (rename_term f T) (rename_term f h)
    (rename_term f n) (rename_term f D) (rename_term f A).
Proof. unfold matrix;cbn [rename_formula];rewrite head_rename,!fact_rename;cbn [map rename_term];rewrite !binary_rename;reflexivity. Qed.
Lemma matrix_subst M Q X T h n D A f : subst_formula f (matrix M Q X T h n D A)=
  matrix (subst_term f M) (subst_term f Q) (subst_term f X) (subst_term f T) (subst_term f h)
    (subst_term f n) (subst_term f D) (subst_term f A).
Proof. unfold matrix;cbn [subst_formula];rewrite head_subst,!fact_subst;cbn [map subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma entries_rename seed M Q X T h f : rename_formula f (entries seed M Q X T h)=
  entries (rename_term f seed) (rename_term f M) (rename_term f Q) (rename_term f X) (rename_term f T) (rename_term f h).
Proof. unfold entries;rewrite block_rename,matrix_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma entries_subst seed M Q X T h f : subst_formula f (entries seed M Q X T h)=
  entries (subst_term f seed) (subst_term f M) (subst_term f Q) (subst_term f X) (subst_term f T) (subst_term f h).
Proof. unfold entries;rewrite block_subst,matrix_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst seed M Q X T h : inst h (property seed M Q X T)=entries seed M Q X T h.
Proof. unfold property,inst;rewrite entries_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename seed M Q X T f : rename_formula (lift_rename f) (property seed M Q X T)=
  property (rename_term f seed) (rename_term f M) (rename_term f Q) (rename_term f X) (rename_term f T).
Proof. unfold property;rewrite entries_rename,!rename_shift;reflexivity. Qed.
Lemma table_rename seed M Q X T H f : rename_formula f (table seed M Q X T H)=
  table (rename_term f seed) (rename_term f M) (rename_term f Q) (rename_term f X) (rename_term f T) (rename_term f H).
Proof. unfold table;rewrite realizes_rename,property_rename;reflexivity. Qed.
Definition exists_table G seed M Q X T :
  derives G (BEx (capacity (Succ X))
    (table (shift_term seed) (shift_term M) (shift_term Q) (shift_term X) (shift_term T) (Var 0))).
Proof.
  pose proof (separation G (property seed M Q X T) (Succ X) (property_bounded seed M Q X T)) as H.
  unfold subset,insert in H;rewrite property_rename in H;exact H.
Defined.
End ArithmeticInsertionBaseSyntax.
Print Assumptions ArithmeticInsertionBaseSyntax.exists_table.
