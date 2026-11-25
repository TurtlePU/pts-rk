(** Carry a profile through an actual finite history of original steps, with
    one unit of height spent per row. All rows share one step table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
  ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticPartialWorkerProfile
  ArithmeticOriginalStepProgram ArithmeticQuantifierBlocks.

Module ArithmeticWorkerHistoryProfile.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
  ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax ArithmeticPartialWorkerProfile.ArithmeticPartialWorkerProfile.

Definition point M Q n L e h V i u := Imp (digitF L (width M) i u)
  (Imp (rows M Q n L i) (Imp (profile M Q n u (Add h i) V) (profile M Q n e h V))).
Definition level M Q n L e h V i := BAll M
  (point (shift_term M) (shift_term Q) (shift_term n) (shift_term L) (shift_term e)
    (shift_term h) (shift_term V) (shift_term i) (Var 0)).

Lemma point_rename M Q n L e h V i u f :
  rename_formula f (point M Q n L e h V i u) =
  point (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f L)
    (rename_term f e) (rename_term f h) (rename_term f V) (rename_term f i) (rename_term f u).
Proof. unfold point; cbn [rename_formula]; rewrite bounded_digit_rename,rows_rename,!profile_rename; reflexivity. Qed.
Lemma point_subst M Q n L e h V i u f :
  subst_formula f (point M Q n L e h V i u) =
  point (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f L)
    (subst_term f e) (subst_term f h) (subst_term f V) (subst_term f i) (subst_term f u).
Proof. unfold point; cbn [subst_formula]; rewrite bounded_digit_subst,rows_subst,!profile_subst; reflexivity. Qed.
Lemma level_rename M Q n L e h V i f :
  rename_formula f (level M Q n L e h V i) =
  level (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f L)
    (rename_term f e) (rename_term f h) (rename_term f V) (rename_term f i).
Proof. unfold level,BAll; cbn [rename_formula rename_term]; rewrite point_rename,!rename_shift; reflexivity. Qed.
Lemma level_subst M Q n L e h V i f :
  subst_formula f (level M Q n L e h V i) =
  level (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f L)
    (subst_term f e) (subst_term f h) (subst_term f V) (subst_term f i).
Proof. unfold level,BAll; cbn [subst_formula subst_term]; rewrite point_subst,!lift_shift; reflexivity. Qed.
Lemma level_bounded M Q n L e h V i : bounded (level M Q n L e h V i).
Proof.
  apply bounded_all,bounded_imp; [apply digit_bounded|]. apply bounded_imp; [apply rows_bounded|].
  apply bounded_imp; apply profile_bounded.
Qed.

Definition use_level G M Q n L e h V i u (IH:derives G (level M Q n L e h V i))
  (BU:derives G (Le u M)) (DU:derives G (digitF L (width M) i u))
  (RR:derives G (rows M Q n L i)) (HP:derives G (profile M Q n u (Add h i) V)) :
  derives G (profile M Q n e h V).
Proof.
  pose proof (all_elim _ _ u IH) as P. unfold inst in P.
  cbn [subst_formula subst_term replace_zero] in P. rewrite point_subst,!instantiate_shift_term in P.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ P BU) DU) RR) HP).
Defined.

Definition height_eq G M Q n t h j V (E:derives G (Eq h j)) (HP:derives G (profile M Q n t h V)) :
  derives G (profile M Q n t j V).
Proof.
  pose proof (eq_subst G h j (profile (shift_term M) (shift_term Q) (shift_term n) (shift_term t) (Var 0) (shift_term V))) as P.
  unfold inst in P; rewrite !profile_subst,!instantiate_shift_term in P. exact (P E HP).
Defined.
Definition source_eq G M Q n t u h V (E:derives G (Eq t u)) (HP:derives G (profile M Q n t h V)) :
  derives G (profile M Q n u h V).
Proof.
  pose proof (eq_subst G t u (profile (shift_term M) (shift_term Q) (shift_term n) (Var 0) (shift_term h) (shift_term V))) as P.
  unfold inst in P; rewrite !profile_subst,!instantiate_shift_term in P. exact (P E HP).
Defined.

Definition base G M Q n L e h V (DE:derives G (digitF L (width M) Zero e)) :
  derives G (level M Q n L e h V Zero).
Proof.
  pose proof (renaming _ _ S DE) as P; rewrite bounded_digit_rename,width_rename in P.
  apply all_intro; do 4 apply imp_intro.
  eapply source_eq; [eapply ArithmeticNormalHistoryTraversal.digit_unique; [do 2 apply under; apply here|do 4 apply under; exact P]|].
  eapply height_eq; [apply arithmetic,addition_zero|apply here].
Defined.

Definition successor_point G M Q n L e h V i u
  (IH:derives G (level M Q n L e h V i))
  (DU:derives G (digitF L (width M) (Succ i) u)) (RR:derives G (rows M Q n L (Succ i)))
  (HP:derives G (profile M Q n u (Add h (Succ i)) V)) : derives G (profile M Q n e h V).
Proof.
  pose proof (ArithmeticNormalHistoryTraversal.previous G M Q n L (Succ i) i u (eq_reflexivity _ _) DU RR) as E.
  pose proof (ArithmeticNormalHistoryTraversal.shorten G M Q n L (Succ i) i
    (successor_right _ _ _ (reflexive _ _)) RR) as R.
  pose proof (height_eq _ _ _ _ _ _ _ _ (arithmetic _ _ (addition_successor h i)) HP) as H.
  pose proof (renaming _ _ S H) as PH; rewrite profile_rename in PH.
  pose proof (renaming _ _ S R) as PR; rewrite rows_rename in PR.
  pose proof (renaming _ _ S IH) as PI; rewrite level_rename in PI.
  eapply ex_elim; [exact E|]. unfold shift_formula; rewrite profile_rename.
  eapply use_level; [apply under; exact PI | eapply and_left;apply here |
    eapply and_left;eapply and_right;apply here | apply under;exact PR |].
  eapply after_step; [apply under;exact PH | eapply and_right;eapply and_right;apply here].
Defined.

Definition successor G M Q n L e h V i (IH:derives G (level M Q n L e h V i)) :
  derives G (level M Q n L e h V (Succ i)).
Proof.
  pose proof (renaming _ _ S IH) as P; rewrite level_rename in P.
  apply all_intro;do 4 apply imp_intro.
  eapply successor_point; [do 4 apply under; exact P|do 2 apply under;apply here|apply under,here|apply here].
Defined.

Theorem along_history G M Q n t e h V l L
  (HH:derives G (history M Q n t e l L)) (HP:derives G (profile M Q n t (Add h l) V)) :
  derives G (profile M Q n e h V).
Proof.
  pose (A:=level (shift_term M) (shift_term Q) (shift_term n) (shift_term L)
    (shift_term e) (shift_term h) (shift_term V) (Var 0)).
  assert (levels:derives G (All A)).
  { apply induct; [apply level_bounded| |].
    - unfold A,inst;rewrite level_subst,!instantiate_shift_term. apply base;exact (initial _ _ _ _ _ _ _ _ HH).
    - apply all_intro,imp_intro;unfold A;rewrite level_subst,!next_shift. apply successor,here. }
  pose proof (all_elim _ _ l levels) as D. unfold A,inst in D;rewrite level_subst,!instantiate_shift_term in D.
  eapply use_level; [exact D|eapply and_left;eapply and_right;exact HP|exact (last _ _ _ _ _ _ _ _ HH)|
    exact (trace_rows _ _ _ _ _ _ _ _ HH)|exact HP].
Qed.

Definition sentence := ArithmeticQuantifierBlocks.alls 9
  (let M:=Var 8 in let Q:=Var 7 in let n:=Var 6 in let t:=Var 5 in let e:=Var 4 in
   let h:=Var 3 in let V:=Var 2 in let l:=Var 1 in let L:=Var 0 in
   Imp (history M Q n t e l L) (Imp (profile M Q n t (Add h l) V) (profile M Q n e h V))).
Theorem universal : derives [] sentence.
Proof. do 9 apply all_intro; do 2 apply imp_intro; eapply along_history; [apply under,here|apply here]. Qed.
End ArithmeticWorkerHistoryProfile.
Print Assumptions ArithmeticWorkerHistoryProfile.along_history.
Print Assumptions ArithmeticWorkerHistoryProfile.universal.
