(** Monotonicity at a variable offset in the actual supplied tower table.
    Bounded induction reads successive digits from the same table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds
  ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerRowValues ArithmeticExponentLaws.
Module ArithmeticWorkerBodyRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax.ArithmeticTowerSyntax
  ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax.

Definition above T b M i a:=BEx M (And (digitF (shift_term T) (shift_term b) (shift_term i) (Var 0))
  (Le (shift_term a) (Var 0))).
Lemma above_rename T b M i a f : rename_formula f (above T b M i a)=
  above (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f i) (rename_term f a).
Proof. unfold above,BEx;cbn [rename_formula rename_term lift_rename];rewrite bounded_digit_rename,!rename_shift;reflexivity. Qed.
Lemma above_subst T b M i a f : subst_formula f (above T b M i a)=
  above (subst_term f T) (subst_term f b) (subst_term f M) (subst_term f i) (subst_term f a).
Proof. unfold above,BEx;cbn [subst_formula subst_term lift_subst];rewrite bounded_digit_subst,!lift_shift;reflexivity. Qed.
Lemma above_bounded T b M i a : bounded (above T b M i a).
Proof. apply bounded_ex,bounded_and;[apply digit_bounded|constructor]. Qed.
Definition witness G T b M i a v (BV:derives G (Le v M)) (DV:derives G (digitF T b i v))
  (AV:derives G (Le a v)) : derives G (above T b M i a).
Proof. unfold above;apply (ex_intro _ _ v);unfold inst;cbn [subst_formula subst_term replace_zero];
 rewrite bounded_digit_subst,!instantiate_shift_term;cbn [subst_term replace_zero];apply and_intro;[exact BV|apply and_intro;assumption]. Defined.
Definition observed G T b M i a v (H:derives G (above T b M i a)) (D:derives G (digitF T b i v)) : derives G (Le a v).
Proof.
 pose proof (renaming _ _ S D) as P;rewrite bounded_digit_rename in P.
 eapply ex_elim;[exact H|];unfold shift_formula;cbn [rename_formula].
 eapply right_equality;[eapply digit_unique;[eapply and_left;eapply and_right;apply here|apply under;exact P]|
 eapply and_right;eapply and_right;apply here]. Defined.

Definition next_digit G h M b T i a u v (HS:derives G (segment h M b T))
  (HI:derives G (Le (Succ i) h)) (HU:derives G (digitF T b i u)) (AU:derives G (Le a u))
  (HV:derives G (digitF T b (Succ i) v)) : derives G (Le a v).
Proof. eapply right_equality;[apply symmetry;exact (ArithmeticTowerRowValues.successor G h M b T i v u HS HI HV HU)|].
 eapply transitive;[exact AU|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. Defined.
Definition next_above G h M b T i a (HS:derives G (segment h M b T)) (HI:derives G (Le (Succ i) h))
  (A:derives G (above T b M i a)) : derives G (above T b M (Succ i) a).
Proof.
 pose proof (renaming _ _ S HS) as P;rewrite segment_rename in P.
 pose proof (renaming _ _ S HI) as J;cbn [rename_formula rename_term] in J.
 pose proof (renaming _ _ S A) as PA;rewrite above_rename in PA.
 eapply ex_elim;[exact (node_digits G T b M (Succ i) (segment_node G h M b T _ HS HI))|].
 unfold shift_formula;rewrite above_rename;cbn [rename_term].
 eapply (witness _ _ _ _ _ _ (Var 0));[eapply and_left;apply here|eapply and_right;apply here|].
 pose proof (renaming _ _ S P) as PP;rewrite segment_rename in PP.
 pose proof (renaming _ _ S J) as JJ;cbn [rename_formula rename_term] in JJ.
 match goal with |-derives (?F::?C) _=>pose proof (renaming _ _ S (and_right _ _ _ (here C F))) as PV end.
 rewrite bounded_digit_rename in PV;cbn [rename_term] in PV.
 eapply ex_elim;[apply under;exact PA|];unfold shift_formula;cbn [rename_formula rename_term].
 eapply next_digit;[do 2 apply under;exact PP|do 2 apply under;exact JJ|
 eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|apply under;exact PV].
Defined.
Definition index_equal G T b M i j a (E:derives G (Eq i j)) (H:derives G (above T b M i a)) : derives G (above T b M j a).
Proof.
 pose proof (renaming _ _ S E) as PE;cbn [rename_formula] in PE.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite above_rename.
 eapply (witness _ _ _ _ _ _ (Var 0));[eapply and_left;apply here| |eapply and_right;eapply and_right;apply here].
 eapply digit_index;[apply under;exact PE|eapply and_left;eapply and_right;apply here]. Defined.
Definition row h M b T i a d:=Imp (Le (Add i d) h) (above T b M (Add i d) a).
Definition property h M b T i a:=row (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term i) (shift_term a) (Var 0).
Lemma row_subst h M b T i a d f : subst_formula f (row h M b T i a d)=
 row (subst_term f h) (subst_term f M) (subst_term f b) (subst_term f T) (subst_term f i) (subst_term f a) (subst_term f d).
Proof. unfold row;cbn [subst_formula subst_term];rewrite above_subst;reflexivity. Qed.
Lemma property_inst h M b T i a d : inst d (property h M b T i a)=row h M b T i a d.
Proof. unfold inst,property;rewrite row_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_next h M b T i a : subst_formula next_subst (property h M b T i a)=
 row (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term i) (shift_term a) (Succ (Var 0)).
Proof. unfold property;rewrite row_subst,!next_shift;reflexivity. Qed.
Lemma property_bounded h M b T i a : bounded (property h M b T i a).
Proof. unfold property,row;apply bounded_imp;[constructor|apply above_bounded]. Qed.
Definition start G h M b T i a (HS:derives G (segment h M b T)) (H:derives G (digitF T b i a)) : derives G (row h M b T i a Zero).
Proof.
 apply imp_intro;apply (index_equal _ _ _ _ i _ _ (symmetry _ _ _ (arithmetic _ _ (addition_zero i)))).
 assert (HR:derives (Le (Add i Zero) h::G) (Le i h)) by (eapply left_equality;[apply arithmetic,addition_zero|apply here]).
 eapply (witness _ _ _ _ _ _ a);[eapply and_left;eapply node_value;[eapply segment_node;[apply under;exact HS|exact HR]|apply under;exact H]|
 apply under;exact H|apply reflexive]. Defined.
Definition advance G h M b T i a d (HS:derives G (segment h M b T)) (H:derives G (row h M b T i a d)) : derives G (row h M b T i a (Succ d)).
Proof.
 apply imp_intro;eapply index_equal;[apply symmetry;apply arithmetic,addition_successor|].
 assert (J:derives (Le (Add i (Succ d)) h::G) (Le (Succ (Add i d)) h)) by
  (eapply left_equality;[apply arithmetic,addition_successor|apply here]).
 eapply next_above;[apply under;exact HS|exact J|].
 eapply imp_elim;[apply under;exact H|apply ArithmeticCallBounds.forget_successor;exact J]. Defined.
Definition offsets G h M b T i a (HS:derives G (segment h M b T)) (H:derives G (digitF T b i a)) :
 derives G (All (property h M b T i a)).
Proof.
 apply induct;[apply property_bounded|rewrite property_inst;exact (start G h M b T i a HS H)|].
 pose proof (renaming _ _ S HS) as PS;rewrite segment_rename in PS.
 apply all_intro,imp_intro;rewrite property_next;eapply advance;[apply under;exact PS|apply here]. Defined.
Theorem at_offset G h M b T i a d v (HS:derives G (segment h M b T)) (H:derives G (digitF T b i a))
 (HI:derives G (Le (Add i d) h)) (V:derives G (digitF T b (Add i d) v)) : derives G (Le a v).
Proof. pose proof (all_elim _ _ d (offsets G h M b T i a HS H)) as P;rewrite property_inst in P;
 exact (observed G T b M (Add i d) a v (imp_elim _ _ _ P HI) V). Qed.
End ArithmeticWorkerBodyRows.
Print Assumptions ArithmeticWorkerBodyRows.at_offset.
