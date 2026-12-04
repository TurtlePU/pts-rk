(** Action laws and value extraction for the literal supplied tower rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticTableDigits ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution ArithmeticDigitCertificates ArithmeticDigitUniqueness ArithmeticTowerSyntax.
Module ArithmeticTowerRowSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticTableDigits.ArithmeticTableDigits ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax.ArithmeticTowerSyntax.
Definition link T b M i v:=BEx i
  (And (Eq (shift_term i) (Succ (Var 0)))
    (BEx (shift_term M) (And
      (digitF (shift_term (shift_term T)) (shift_term (shift_term b)) (Var 1) (Var 0))
      (Eq (shift_term (shift_term v)) (Exp (Var 0)))))).
Definition value T b M i v:=Or (And (Eq i Zero) (Eq v two)) (link T b M i v).
Definition selected T b M i v:=And (digitF T b i v) (value T b M i v).
Definition checked T b M i v:=And (Le v M) (value T b M i v).
Lemma three_shifts t : shift_term (shift_term (shift_term t))=up3 t.
Proof. unfold shift_term,up3;rewrite !rename_term_comp;reflexivity. Qed.
Lemma node_exact T b M i : node T b M i=BEx M
  (selected (shift_term T) (shift_term b) (shift_term M) (shift_term i) (Var 0)).
Proof. unfold node,selected,value,link;rewrite !three_shifts;reflexivity. Qed.
Lemma link_rename T b M i v f : rename_formula f (link T b M i v)=
  link (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f i) (rename_term f v).
Proof. unfold link,BEx;cbn [rename_formula rename_term];rewrite bounded_digit_rename,!rename_shift;reflexivity. Qed.
Lemma link_subst T b M i v s : subst_formula s (link T b M i v)=
  link (subst_term s T) (subst_term s b) (subst_term s M) (subst_term s i) (subst_term s v).
Proof. unfold link,BEx;cbn [subst_formula subst_term];rewrite bounded_digit_subst,!lift_shift;reflexivity. Qed.
Lemma value_rename T b M i v f : rename_formula f (value T b M i v)=
  value (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f i) (rename_term f v).
Proof. unfold value;cbn [rename_formula rename_term two];rewrite link_rename;reflexivity. Qed.
Lemma value_subst T b M i v s : subst_formula s (value T b M i v)=
  value (subst_term s T) (subst_term s b) (subst_term s M) (subst_term s i) (subst_term s v).
Proof. unfold value;cbn [subst_formula subst_term two];rewrite link_subst;reflexivity. Qed.
Lemma selected_rename T b M i v f : rename_formula f (selected T b M i v)=
  selected (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f i) (rename_term f v).
Proof. unfold selected;cbn [rename_formula];rewrite bounded_digit_rename,value_rename;reflexivity. Qed.
Lemma selected_subst T b M i v s : subst_formula s (selected T b M i v)=
  selected (subst_term s T) (subst_term s b) (subst_term s M) (subst_term s i) (subst_term s v).
Proof. unfold selected;cbn [subst_formula];rewrite bounded_digit_subst,value_subst;reflexivity. Qed.
Lemma checked_rename T b M i v f : rename_formula f (checked T b M i v)=
  checked (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f i) (rename_term f v).
Proof. unfold checked;cbn [rename_formula];rewrite value_rename;reflexivity. Qed.
Lemma node_rename T b M i f : rename_formula f (node T b M i)=
  node (rename_term f T) (rename_term f b) (rename_term f M) (rename_term f i).
Proof. rewrite !node_exact;unfold BEx;cbn [rename_formula rename_term];rewrite selected_rename,!rename_shift;reflexivity. Qed.
Lemma node_subst T b M i s : subst_formula s (node T b M i)=
  node (subst_term s T) (subst_term s b) (subst_term s M) (subst_term s i).
Proof. rewrite !node_exact;unfold BEx;cbn [subst_formula subst_term];rewrite selected_subst,!lift_shift;reflexivity. Qed.
Lemma segment_rename h M b T f : rename_formula f (segment h M b T)=
  segment (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T).
Proof. unfold segment,BAll,workspace;cbn [rename_formula rename_term];rewrite node_rename,!rename_shift;reflexivity. Qed.
Lemma segment_subst h M b T s : subst_formula s (segment h M b T)=
  segment (subst_term s h) (subst_term s M) (subst_term s b) (subst_term s T).
Proof. unfold segment,BAll,workspace;cbn [subst_formula subst_term];rewrite node_subst,!lift_shift;reflexivity. Qed.
Definition digit_unique G T b i v w (HV:derives G (digitF T b i v)) (HW:derives G (digitF T b i w)) : derives G (Eq v w).
Proof. eapply ArithmeticDigitUniqueness.unique;apply ArithmeticDigitCertificates.forget_bounds;eassumption. Defined.
Definition digit_index G T b i j v (HE:derives G (Eq i j)) (HD:derives G (digitF T b i v)) : derives G (digitF T b j v).
Proof.
  pose proof (eq_subst G i j (digitF (shift_term T) (shift_term b) (Var 0) (shift_term v))) as D.
  unfold inst in D;rewrite !bounded_digit_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D HE HD).
Defined.
Definition value_equal G T b M i v w (HE:derives G (Eq v w)) (HV:derives G (value T b M i v)) : derives G (value T b M i w).
Proof.
  pose proof (eq_subst G v w (value (shift_term T) (shift_term b) (shift_term M) (shift_term i) (Var 0))) as D.
  unfold inst in D;rewrite !value_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D HE HV).
Defined.
Definition node_value G T b M i v (HN:derives G (node T b M i)) (HD:derives G (digitF T b i v)) : derives G (checked T b M i v).
Proof.
  pose proof (renaming _ _ S HD) as PD;rewrite bounded_digit_rename in PD.
  rewrite node_exact in HN;eapply ex_elim;[exact HN|].
  unfold shift_formula;rewrite checked_rename.
  match goal with |-derives ?C _=>assert (HE:derives C (Eq (Var 0) (shift_term v))) by
    (eapply digit_unique;[eapply and_left;eapply and_right;apply here|apply under;exact PD]) end.
  apply and_intro.
  - eapply left_equality;[exact HE|eapply and_left;apply here].
  - eapply value_equal;[exact HE|eapply and_right;eapply and_right;apply here].
Defined.
Definition node_digits G T b M i (HN:derives G (node T b M i)) :
  derives G (BEx M (digitF (shift_term T) (shift_term b) (shift_term i) (Var 0))).
Proof.
  rewrite node_exact in HN;eapply ex_elim;[exact HN|].
  apply (ex_intro _ _ (Var 0)).
  cbn [inst shift_formula rename_formula subst_formula subst_term replace_zero];
    rewrite bounded_digit_rename,bounded_digit_subst,!rename_shift,!instantiate_shift_term.
  apply and_intro;[eapply and_left;apply here|eapply and_left;eapply and_right;apply here].
Defined.
Definition segment_node G h M b T i (HS:derives G (segment h M b T)) (HI:derives G (Le i h)) : derives G (node T b M i).
Proof.
  pose proof (all_elim G _ i (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HS)))) as D.
  cbn [inst subst_formula subst_term replace_zero] in D;rewrite node_subst,!instantiate_shift_term in D.
  exact (imp_elim _ _ _ D HI).
Defined.
End ArithmeticTowerRowSyntax.
Print Assumptions ArithmeticTowerRowSyntax.node_value.
Print Assumptions ArithmeticTowerRowSyntax.segment_node.
