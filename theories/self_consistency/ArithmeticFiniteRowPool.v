(** A pool of source labels has one bounded digit per slot. To remove a
    selected slot, copy the last digit into it and shorten the pool by one. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
  ArithmeticFormulaActions ArithmeticFormulaSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticDiscreteOrder ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitCertificates
  ArithmeticDigitUniqueness ArithmeticFiniteComprehension ArithmeticFiniteChoiceSyntax ArithmeticFiniteChoiceRows
  ArithmeticFiniteChoiceActions ArithmeticFiniteChoice ArithmeticDigitSubstitution ArithmeticClauseFormula
  ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticClauseRenaming.
Module ArithmeticFiniteRowPool.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticFiniteChoiceSyntax.ArithmeticFiniteChoiceSyntax ArithmeticClauseFormula.ArithmeticClauseFormula.

Definition cell T n i y := digitF T (Succ n) i y.
Definition slot T n i := BEx n (cell (shift_term T) (shift_term n) (shift_term i) (Var 0)).
Definition filled T n k := before (slot (shift_term T) (shift_term n) (Var 0)) k.
Definition listed T n k x := BEx k (And (Le (Succ (Var 0)) (shift_term k))
  (cell (shift_term T) (shift_term n) (Var 0) (shift_term x))).
Definition storage n k := Exp (Mul (Succ n) k).

Lemma cell_ren T n i y f : rename_formula f (cell T n i y) =
  cell (rename_term f T) (rename_term f n) (rename_term f i) (rename_term f y).
Proof. apply ArithmeticBoundedDigitSubstitution.bounded_digit_rename. Qed.
Lemma cell_sub T n i y f : subst_formula f (cell T n i y) =
  cell (subst_term f T) (subst_term f n) (subst_term f i) (subst_term f y).
Proof. apply ArithmeticBoundedDigitSubstitution.bounded_digit_subst. Qed.
Lemma slot_ren T n i f : rename_formula f (slot T n i) =
  slot (rename_term f T) (rename_term f n) (rename_term f i).
Proof. unfold slot,BEx;cbn [rename_formula rename_term];rewrite cell_ren,!rename_shift;reflexivity. Qed.
Lemma slot_sub T n i f : subst_formula f (slot T n i) =
  slot (subst_term f T) (subst_term f n) (subst_term f i).
Proof. unfold slot,BEx;cbn [subst_formula subst_term];rewrite cell_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma filled_ren T n k f : rename_formula f (filled T n k) =
  filled (rename_term f T) (rename_term f n) (rename_term f k).
Proof. unfold filled;rewrite before_rename,slot_ren,!rename_shift;reflexivity. Qed.
Lemma listed_ren T n k x f : rename_formula f (listed T n k x) =
  listed (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f x).
Proof. unfold listed,BEx;cbn [rename_formula rename_term];rewrite cell_ren,!rename_shift;reflexivity. Qed.
Lemma listed_sub T n k x f : subst_formula f (listed T n k x) =
  listed (subst_term f T) (subst_term f n) (subst_term f k) (subst_term f x).
Proof. unfold listed,BEx;cbn [subst_formula subst_term];rewrite cell_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma listed_bounded T n k x : bounded (listed T n k x).
Proof. apply bounded_ex,bounded_and;[constructor|apply digit_bounded]. Qed.

Definition use_filled G T n k i (H : derives G (filled T n k)) (hi : derives G (Le (Succ i) k)) :
  derives G (slot T n i).
Proof. pose proof (use_row G _ _ _ H hi) as D;unfold inst in D.
  rewrite slot_sub,!instantiate_shift_term in D;exact D. Defined.
Definition list_at G T n k i x (hi : derives G (Le (Succ i) k)) (hx : derives G (cell T n i x)) :
  derives G (listed T n k x).
Proof. apply (ex_intro _ _ i);cbn [inst subst_formula subst_term replace_zero];
  rewrite cell_sub,!instantiate_shift_term. apply and_intro;[eapply transitive;[apply successor_right,reflexive|exact hi]|].
  apply and_intro;assumption. Defined.
Definition cell_unique G T n i x y (hx : derives G (cell T n i x)) (hy : derives G (cell T n i y)) :
  derives G (Eq x y).
Proof. apply (ArithmeticDigitUniqueness.unique G T (Succ n) i);apply ArithmeticDigitCertificates.forget_bounds;assumption. Defined.
Definition cell_index G T n i j x (eq : derives G (Eq i j)) (h : derives G (cell T n i x)) : derives G (cell T n j x).
Proof. pose proof (eq_subst G i j (cell (shift_term T) (shift_term n) (Var 0) (shift_term x))) as E;
  unfold inst in E;rewrite !cell_sub,!instantiate_shift_term in E;exact (E eq h). Defined.

(** Finite collection supplies both each digit and its defining relation. *)
Definition sample R T n i := BEx n (And (cell (shift_term T) (shift_term n) (shift_term i) (Var 0))
  (subst_formula (lift_subst (replace_zero i)) R)).
Definition sample_at G R T n k i (H : derives G (rows R T (Succ n) n k)) (hi : derives G (Le (Succ i) k)) :
  derives G (sample R T n i).
Proof. pose proof (use_row G _ _ _ H hi) as D.
  unfold inst, line, BEx in D;cbn [subst_formula subst_term replace_zero] in D.
  rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst in D.
  cbn [subst_term replace_zero lift_subst] in D.
  rewrite !ArithmeticDigitSubstitution.lift_shift,!instantiate_shift_term in D;exact D. Defined.
Definition filled_rows G R T n k (H : derives G (rows R T (Succ n) n k)) : derives G (filled T n k).
Proof. pose proof (fresh_all _ _ H) as D. apply all_intro,imp_intro,imp_intro.
  eapply ex_elim;[eapply imp_elim;[eapply imp_elim;[relax D|apply under,here]|apply here]|].
  apply fresh_exists,and_intro;[eapply and_left;apply here|eapply and_left;eapply and_right;apply here]. Defined.

Definition identity_matrix := Eq (Var 0) (Var 1).
Definition initial G n : derives G (collection identity_matrix n n).
Proof.
  apply ArithmeticFiniteChoice.total;[constructor|]. apply all_intro,imp_intro,imp_intro.
  apply (ex_intro _ _ (Var 0));cbn [inst subst_formula subst_term replace_zero]; rewrite instantiate_shift_term.
  apply and_intro;[apply under,here|apply eq_reflexivity].
Defined.
Definition identity_cell G T n i (H : derives G (rows identity_matrix T (Succ n) n n))
  (hi : derives G (Le (Succ i) n)) : derives G (cell T n i i).
Proof.
  eapply ex_elim;[exact (sample_at _ _ _ _ _ _ H hi)|].
  unfold shift_formula;rewrite cell_ren.
  eapply ArithmeticFiniteComprehension.value_equality;[eapply and_right;eapply and_right;apply here|
    eapply and_left;eapply and_right;apply here].
Defined.

Definition copy_at T n j last i y := Or (And (Eq i j) (cell T n last y))
  (And (Not (Eq i j)) (cell T n i y)).
Local Abbreviation twice t := (shift_term (shift_term t)).
Definition copy_matrix T n j last := copy_at (twice T) (twice n) (twice j) (twice last) (Var 1) (Var 0).
Lemma copy_ren T n j k i y f : rename_formula f (copy_at T n j k i y) =
  copy_at (rename_term f T) (rename_term f n) (rename_term f j) (rename_term f k) (rename_term f i) (rename_term f y).
Proof. unfold copy_at,Not;cbn [rename_formula];rewrite !cell_ren;reflexivity. Qed.
Lemma copy_sub T n j k i y f : subst_formula f (copy_at T n j k i y) =
  copy_at (subst_term f T) (subst_term f n) (subst_term f j) (subst_term f k) (subst_term f i) (subst_term f y).
Proof. unfold copy_at,Not;cbn [subst_formula];rewrite !cell_sub;reflexivity. Qed.
Lemma matrix_ren T n j k f : rename_formula (lift_rename (lift_rename f)) (copy_matrix T n j k) =
  copy_matrix (rename_term f T) (rename_term f n) (rename_term f j) (rename_term f k).
Proof. unfold copy_matrix;rewrite copy_ren,!rename_shift;reflexivity. Qed.
Lemma matrix_insert T n j k : insert2 (copy_matrix T n j k) =
  copy_matrix (shift_term T) (shift_term n) (shift_term j) (shift_term k).
Proof. apply matrix_ren. Qed.
Definition copy_offers G T n j k (H : derives G (filled T n (Succ k))) :
  derives G (offers (copy_matrix T n j k) n k).
Proof.
  pose proof (renaming _ _ S H) as old;rewrite filled_ren in old.
  apply all_intro,imp_intro,imp_intro.
  eapply or_elim;[apply classical with (A:=Eq (Var 0) (shift_term j))| |].
  - eapply ex_elim;[eapply use_filled;[relax old|apply reflexive]|].
    apply fresh_exists,and_intro;[eapply and_left;apply here|].
    apply or_left,and_intro;[apply under,here|eapply and_right;apply here].
  - eapply ex_elim;[eapply use_filled with (i:=Var 0);[relax old|apply successor_right,under,here]|].
    apply fresh_exists,and_intro;[eapply and_left;apply here|].
    apply or_right,and_intro;[apply under,here|eapply and_right;apply here].
Defined.
Definition swap_last G T n j k (H : derives G (filled T n (Succ k))) :
  derives G (collection (copy_matrix T n j k) n k).
Proof. apply ArithmeticFiniteChoice.total;[unfold copy_matrix,copy_at,Not;
  repeat first [apply digit_bounded|apply bounded_or|apply bounded_and|apply bounded_imp|constructor]|
  exact (copy_offers _ _ _ _ _ H)]. Defined.
Definition copy_unique G T n j k i x y (hx : derives G (copy_at T n j k i x))
  (hy : derives G (copy_at T n j k i y)) : derives G (Eq x y).
Proof.
  eapply or_elim;[exact hx| |];(eapply or_elim;[apply under;exact hy| |]).
  - eapply cell_unique;[eapply and_right;apply under,here|eapply and_right;apply here].
  - apply false_elim;eapply imp_elim;[eapply and_left;apply here|eapply and_left;apply under,here].
  - apply false_elim;eapply imp_elim;[eapply and_left;apply under,here|eapply and_left;apply here].
  - eapply cell_unique;[eapply and_right;apply under,here|eapply and_right;apply here].
Defined.
Definition copy_digit G T U n j k i y (rows_ok : derives G (rows (copy_matrix T n j k) U (Succ n) n k))
  (index_ok : derives G (Le (Succ i) k)) (old : derives G (copy_at T n j k i y)) : derives G (cell U n i y).
Proof.
  pose proof (renaming _ _ S old) as copied;rewrite copy_ren in copied.
  pose proof (sample_at G (copy_matrix T n j k) U n k i rows_ok index_ok) as sample0.
  unfold sample,copy_matrix in sample0;rewrite copy_sub in sample0.
  cbn [subst_term lift_subst replace_zero] in sample0.
  rewrite !ArithmeticDigitSubstitution.lift_shift,!instantiate_shift_term in sample0.
  eapply ex_elim;[exact sample0|]. unfold shift_formula;rewrite cell_ren.
  eapply ArithmeticFiniteComprehension.value_equality;
    [eapply copy_unique;[eapply and_right;eapply and_right;apply here|apply under;exact copied]
    |eapply and_left;eapply and_right;apply here].
Defined.

(** All labels of the old pool other than x still occur in the shorter one.
    A repeated label is harmless. Only uniqueness of the digit in a single
    slot is used. *)
Definition keep_slot G T U n j k x i y
  (rows_ok : derives G (rows (copy_matrix T n j k) U (Succ n) n k))
  (hj : derives G (Le (Succ j) (Succ k))) (hx : derives G (cell T n j x))
  (hi : derives G (Le (Succ i) (Succ k))) (hy : derives G (cell T n i y)) :
  derives G (Or (Eq y x) (listed U n k y)).
Proof.
  eapply or_elim;[apply classical with (A:=Eq i j)| |].
  - apply or_left;eapply cell_unique;[eapply cell_index;[apply here|apply under;exact hy]|apply under;exact hx].
  - apply or_right. eapply or_elim;[apply ArithmeticDiscreteOrder.discrete,ArithmeticDiscreteOrder.reflects;
      apply under;exact hi| |].
    + assert (different : derives (Eq i k :: Not (Eq i j) :: G) (Not (Eq j k))).
      { apply imp_intro;eapply imp_elim;[apply under,under,here|].
        eapply ArithmeticEquality.transitivity;[apply under,here|apply symmetry,here]. }
      assert (below : derives (Eq i k :: Not (Eq i j) :: G) (Le (Succ j) k)).
      { eapply or_elim;[apply ArithmeticDiscreteOrder.discrete,ArithmeticDiscreteOrder.reflects;apply under,under;exact hj| |apply here].
        apply false_elim;eapply imp_elim;[apply under;exact different|apply here]. }
      eapply list_at;[exact below|].
      eapply copy_digit;[apply under,under;exact rows_ok|exact below|].
      apply or_left,and_intro;[apply eq_reflexivity|eapply cell_index;[apply here|apply under,under;exact hy]].
    + eapply list_at;[apply here|]. eapply copy_digit;[apply under,under;exact rows_ok|apply here|].
      apply or_right,and_intro;[apply under,here|apply under,under;exact hy].
Defined.
Definition keep G T U n j k x y (rows_ok : derives G (rows (copy_matrix T n j k) U (Succ n) n k))
  (hj : derives G (Le (Succ j) (Succ k))) (hx : derives G (cell T n j x))
  (old : derives G (listed T n (Succ k) y)) : derives G (Or (Eq y x) (listed U n k y)).
Proof.
  pose proof (renaming _ _ S rows_ok) as pr;rewrite ArithmeticFiniteChoiceActions.rows_rename,matrix_ren in pr.
  pose proof (renaming _ _ S hj) as pj. pose proof (renaming _ _ S hx) as px;rewrite cell_ren in px.
  eapply ex_elim;[exact old|]. unfold shift_formula;cbn [rename_formula];rewrite listed_ren.
  eapply keep_slot;[apply under;exact pr|apply under;exact pj|apply under;exact px|
    eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticFiniteRowPool.
Print Assumptions ArithmeticFiniteRowPool.initial.
Print Assumptions ArithmeticFiniteRowPool.swap_last.
Print Assumptions ArithmeticFiniteRowPool.keep.
