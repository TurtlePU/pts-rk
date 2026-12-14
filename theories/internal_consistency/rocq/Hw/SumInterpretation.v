(** A two-dimensional bounded interpretation of predicate arithmetic.
    Slot [2*i] is the first component of source variable i and [2*i+1]
    is its second component.  All witnesses in atomic translations have
    explicit variable bounds.  The two displayed SUM typos in the paper
    (order and the exponent predecessor) are corrected in the formulas. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories RelationalInterpretation ArithmeticGraphs TraceFormulas.
Import ListNotations.
Set Implicit Arguments.

Definition sum_lift_term (k : nat) (t : term) := ren_term (fun i => k + i) t.
Definition sum_zero_atom a := Rel1 0 a.
Definition sum_order_atom a b := Rel2 0 a b.
Definition sum_successor_atom a b := Rel2 1 a b.
Definition sum_exponent_atom a b := Rel2 2 a b.
Definition sum_addition_atom a b c := Rel3 0 a b c.
Definition sum_multiplication_atom a b c := Rel3 1 a b c.

(** The body is written beneath the new binder.  This is the original
    canonical bounded existential recognized by [boundedb]. *)
Definition sum_exists (b : term) (p : formula) : formula :=
  Not (All (Imp (sum_order_atom (Var 0) (ren_term S b)) (Not p))).

(** All bounds are given in the outside context.  The body already has
    [length bounds] additional slots, in reverse order of the bound list. *)
Fixpoint sum_exists_many_at (k : nat) (bounds : list term) (body : formula) : formula :=
  match bounds with
  | [] => body
  | b :: rest => sum_exists (sum_lift_term k b) (sum_exists_many_at (S k) rest body)
  end.
Definition sum_exists_many bounds body := sum_exists_many_at 0 bounds body.

Fixpoint sum_conjunction (ps : list formula) : formula :=
  match ps with
  | [] => Eq (Var 0) (Var 0)
  | p :: rest => And p (sum_conjunction rest)
  end.

(** A balanced sum of [2^k] entries.  Intermediate sums are bounded by
    their actual parent value.  Balanced trees keep quantifier depth linear
    in k instead of in the number of summands. *)
Fixpoint sum_block (k : nat) (xs : nat -> term) (out : term) : formula :=
  match k with
  | 0 => Eq (xs 0) out
  | S j => sum_exists out (sum_exists (ren_term S out)
      (And (sum_addition_atom (Var 1) (Var 0) (sum_lift_term 2 out))
        (And (sum_block j (fun i => sum_lift_term 2 (xs i)) (Var 1))
          (sum_block j (fun i => sum_lift_term 2 (xs (2 ^ j + i))) (Var 0)))))
  end.

Definition sum_equality_formula x1 x2 y1 y2 : formula :=
  Or
    (sum_exists y1
      (And (sum_addition_atom (ren_term S x1) (Var 0) (ren_term S y1))
        (sum_addition_atom (ren_term S y2) (Var 0) (ren_term S x2))))
    (sum_exists y2
      (And (sum_addition_atom (ren_term S x2) (Var 0) (ren_term S y2))
        (sum_addition_atom (ren_term S y1) (Var 0) (ren_term S x1)))).

(** A coordinatewise subpair of y represents exactly a value at most y's
    sum.  This also covers the missing case x1<=y1 and x2<=y2 in the printed
    order display (which fails already for (0,0)<=(1,1)). *)
Definition sum_order_formula x1 x2 y1 y2 : formula :=
  sum_exists y1 (sum_exists (ren_term S y2)
    (sum_equality_formula (sum_lift_term 2 x1) (sum_lift_term 2 x2) (Var 1) (Var 0))).

Definition sum_successor_branch x1 x2 y1 y2 : formula :=
  sum_exists y1 (sum_exists (ren_term S y1)
    (And (sum_successor_atom (Var 1) (Var 0))
      (And (sum_addition_atom (sum_lift_term 2 x1) (Var 0) (sum_lift_term 2 y1))
        (sum_addition_atom (sum_lift_term 2 y2) (Var 1) (sum_lift_term 2 x2))))).
Definition sum_successor_formula x1 x2 y1 y2 : formula :=
  Or (sum_successor_branch x1 x2 y1 y2) (sum_successor_branch x2 x1 y2 y1).

Definition sum_four_splits x1 x2 x3 x4 : formula :=
  sum_conjunction
    [sum_addition_atom (Var 7) (Var 6) (sum_lift_term 8 x1);
     sum_addition_atom (Var 5) (Var 4) (sum_lift_term 8 x2);
     sum_addition_atom (Var 3) (Var 2) (sum_lift_term 8 x3);
     sum_addition_atom (Var 1) (Var 0) (sum_lift_term 8 x4)].

Definition sum_addition_formula x1 x2 x3 x4 y1 y2 : formula :=
  sum_exists_many [x1; x1; x2; x2; x3; x3; x4; x4]
    (And (sum_four_splits x1 x2 x3 x4)
      (And (sum_block 2 (fun i => Var (7 - 2*i)) (sum_lift_term 8 y1))
        (sum_block 2 (fun i => Var (6 - 2*i)) (sum_lift_term 8 y2)))).

Definition sum_product_split a b w1 w2 y1 y2 : formula :=
  Or
    (sum_exists y1
      (And (sum_multiplication_atom (ren_term S a) (ren_term S b) (Var 0))
        (sum_addition_atom (ren_term S w1) (ren_term S w2) (Var 0))))
    (sum_exists y2
      (And (sum_multiplication_atom (ren_term S a) (ren_term S b) (Var 0))
        (sum_addition_atom (ren_term S w1) (ren_term S w2) (Var 0)))).

(** Four pieces from each factor give sixteen products.  Each product is
    bounded by one output component, and its two contributions are bounded
    by their respective output components.  Quantifier depth is at most48
    beyond the six free argument slots. *)
Definition sum_multiplication_formula x1 x2 x3 x4 y1 y2 : formula :=
  sum_exists_many [x1; x1; x2; x2; x3; x3; x4; x4]
    (And (sum_four_splits x1 x2 x3 x4)
      (sum_exists_many (concat (repeat [sum_lift_term 8 y1; sum_lift_term 8 y2] 16))
        (And (sum_conjunction
          (map (fun i => sum_product_split
            (Var (39 - i / 4)) (Var (35 - i mod 4))
            (Var (31 - 2*i)) (Var (30 - 2*i))
            (sum_lift_term 40 y1) (sum_lift_term 40 y2)) (seq 0 16)))
          (And (sum_block 4 (fun i => Var (31 - 2*i)) (sum_lift_term 40 y1))
            (sum_block 4 (fun i => Var (30 - 2*i)) (sum_lift_term 40 y2)))))).

Definition sum_one_formula y : formula :=
  sum_exists y (And (sum_zero_atom (Var 0)) (sum_successor_atom (Var 0) (ren_term S y))).

Definition sum_exponent_branch x1 x2 y1 y2 bound : formula :=
  sum_exists bound
    (And (sum_addition_atom (ren_term S x1) (ren_term S x2) (Var 0))
      (sum_exists (Var 0)
        (And (sum_successor_atom (Var 0) (Var 1))
          (sum_exists (sum_lift_term 2 bound)
            (And (sum_exponent_atom (Var 1) (Var 0))
              (sum_equality_formula (Var 0) (Var 0)
                (sum_lift_term 3 y1) (sum_lift_term 3 y2))))))).

Definition sum_exponent_formula x1 x2 y1 y2 : formula :=
  Or
    (And (And (sum_zero_atom x1) (sum_zero_atom x2))
      (Or (And (sum_zero_atom y1) (sum_one_formula y2))
        (And (sum_one_formula y1) (sum_zero_atom y2))))
    (And (Not (And (sum_zero_atom x1) (sum_zero_atom x2)))
      (Or (And (sum_order_atom y2 y1) (sum_exponent_branch x1 x2 y1 y2 y1))
        (And (sum_order_atom y1 y2) (sum_exponent_branch x1 x2 y1 y2 y2)))).

Definition sum_zero_template := And (sum_zero_atom (Var 0)) (sum_zero_atom (Var 1)).
Definition sum_equality_template := sum_equality_formula (Var 0) (Var 1) (Var 2) (Var 3).
Definition sum_order_template := sum_order_formula (Var 0) (Var 1) (Var 2) (Var 3).
Definition sum_successor_template := sum_successor_formula (Var 0) (Var 1) (Var 2) (Var 3).
Definition sum_exponent_template := sum_exponent_formula (Var 0) (Var 1) (Var 2) (Var 3).
Definition sum_addition_template :=
  sum_addition_formula (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5).
Definition sum_multiplication_template :=
  sum_multiplication_formula (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5).

Theorem sum_zero_template_delta0 : delta0b TPred sum_zero_template = true.
Proof. reflexivity. Qed.
Theorem sum_equality_template_delta0 : delta0b TPred sum_equality_template = true.
Proof. reflexivity. Qed.
Theorem sum_order_template_delta0 : delta0b TPred sum_order_template = true.
Proof. reflexivity. Qed.
Theorem sum_successor_template_delta0 : delta0b TPred sum_successor_template = true.
Proof. reflexivity. Qed.
Theorem sum_exponent_template_delta0 : delta0b TPred sum_exponent_template = true.
Proof. reflexivity. Qed.
Theorem sum_addition_template_delta0 : delta0b TPred sum_addition_template = true.
Proof. reflexivity. Qed.
Theorem sum_multiplication_template_delta0 : delta0b TPred sum_multiplication_template = true.
Proof. reflexivity. Qed.

Theorem sum_zero_template_scoped : scoped 2 sum_zero_template = true.
Proof. reflexivity. Qed.
Theorem sum_equality_template_scoped : scoped 4 sum_equality_template = true.
Proof. reflexivity. Qed.
Theorem sum_order_template_scoped : scoped 4 sum_order_template = true.
Proof. reflexivity. Qed.
Theorem sum_successor_template_scoped : scoped 4 sum_successor_template = true.
Proof. reflexivity. Qed.
Theorem sum_exponent_template_scoped : scoped 4 sum_exponent_template = true.
Proof. reflexivity. Qed.
Theorem sum_addition_template_scoped : scoped 6 sum_addition_template = true.
Proof. reflexivity. Qed.
Theorem sum_multiplication_template_scoped : scoped 6 sum_multiplication_template = true.
Proof. reflexivity. Qed.

Definition sum_slots (args : list term) (i : nat) := nth i args (Var 0).
Definition sum_instantiate (p : formula) (args : list term) := subst (sum_slots args) p.
Definition sum_pair_terms t :=
  match t with
  | Var i => [Var (2*i); Var (S (2*i))]
  | _ => [Var 0; Var 1]
  end.
Definition sum_binary_template r :=
  match r with 0 => sum_order_template | 1 => sum_successor_template | _ => sum_exponent_template end.
Definition sum_ternary_template r :=
  match r with 0 => sum_addition_template | _ => sum_multiplication_template end.

(** Invalid unbounded subformulas have a fixed fallback.  They cannot occur
    in a bounded input to the proved semantic interface.  Universal prefixes
    are handled separately below. *)
Fixpoint sum_matrix (p : formula) : formula :=
  match p with
  | Eq a b => sum_instantiate sum_equality_template (sum_pair_terms a ++ sum_pair_terms b)
  | Rel1 _ a => sum_instantiate sum_zero_template (sum_pair_terms a)
  | Rel2 r a b => sum_instantiate (sum_binary_template r) (sum_pair_terms a ++ sum_pair_terms b)
  | Rel3 r a b c => sum_instantiate (sum_ternary_template r)
      (sum_pair_terms a ++ sum_pair_terms b ++ sum_pair_terms c)
  | Imp p q => Imp (sum_matrix p) (sum_matrix q)
  | Not p => Not (sum_matrix p)
  | All (Imp (Rel2 0 (Var 0) (Var (S j))) p) =>
      All (Imp (sum_order_atom (Var 0) (Var (2 * S j)))
        (All (Imp (sum_order_atom (Var 0) (Var (2 * S j))) (sum_matrix p))))
  | All _ => Eq (Var 0) (Var 0)
  end.

Fixpoint sum_translation (p : formula) : formula :=
  if boundedb p then sum_matrix p else
  match p with
  | All q => All (All (sum_translation q))
  | _ => sum_matrix p
  end.

Definition sum_translation_checked (p : formula) : option formula :=
  if pi1_pred_sentenceb p then Some (sum_translation p) else None.

Lemma sum_slots_language T args :
  Forall (fun t => term_wf T t = true) args ->
  forall i, term_wf T (sum_slots args i) = true.
Proof.
  intro H. induction H; intros [|i]; cbn [sum_slots nth term_wf]; auto.
  apply IHForall.
Qed.

Lemma sum_instantiate_delta0 p args :
  delta0b TPred p = true -> Forall (fun t => term_wf TPred t = true) args ->
  delta0b TPred (sum_instantiate p args) = true.
Proof.
  intros Hp Ha. apply delta0b_correct in Hp as [Hw Hb].
  apply delta0b_correct. split.
  - apply formula_wf_subst; [now apply sum_slots_language|exact Hw].
  - now apply bounded_subst.
Qed.

Lemma sum_pair_terms_language t :
  Forall (fun t => term_wf TPred t = true) (sum_pair_terms t).
Proof. destruct t; repeat constructor; reflexivity. Qed.

Lemma sum_binary_template_delta0 r : delta0b TPred (sum_binary_template r) = true.
Proof. destruct r as [|[|r]]; reflexivity. Qed.
Lemma sum_ternary_template_delta0 r : delta0b TPred (sum_ternary_template r) = true.
Proof. destruct r; reflexivity. Qed.

Lemma sum_delta0_imp p q : delta0b TPred p = true -> delta0b TPred q = true ->
  delta0b TPred (Imp p q) = true.
Proof.
  intros Hp Hq. apply delta0b_correct in Hp as [Hpw Hpb].
  apply delta0b_correct in Hq as [Hqw Hqb]. apply delta0b_correct. split.
  - cbn [formula_wf]. now apply andb_true_iff.
  - now apply B_Imp.
Qed.

Theorem sum_matrix_delta0 p : delta0b TPred (sum_matrix p) = true.
Proof.
  revert p. fix IH 1. intro p.
  destruct p as [a b|r a|r a b|r a b c|p q|p|p]; cbn [sum_matrix].
  - apply sum_instantiate_delta0; [apply sum_equality_template_delta0|].
    apply Forall_app. split; apply sum_pair_terms_language.
  - apply sum_instantiate_delta0; [apply sum_zero_template_delta0|apply sum_pair_terms_language].
  - apply sum_instantiate_delta0; [apply sum_binary_template_delta0|].
    apply Forall_app. split; apply sum_pair_terms_language.
  - apply sum_instantiate_delta0; [apply sum_ternary_template_delta0|].
    apply Forall_app. split; [apply sum_pair_terms_language|].
    apply Forall_app. split; apply sum_pair_terms_language.
  - apply sum_delta0_imp; apply IH.
  - change (delta0b TPred (sum_matrix p) = true). apply IH.
  - destruct p as [a b|r a|r a b|r a b c|p q|p|p]; try reflexivity.
    destruct p as [a b|r a|r a b|r a b c|p q'|p|p]; try reflexivity.
    destruct r; try reflexivity.
    destruct a as [x|f|f a|f a b']; try reflexivity.
    destruct x; try reflexivity.
    destruct b as [y|f|f b|f b c]; try reflexivity.
    destruct y as [|j]; try reflexivity.
    change (delta0b TPred (sum_matrix q) = true). apply IH.
Qed.

Lemma sum_instantiate_scoped p args n :
  scoped (length args) p = true ->
  Forall (fun t => scoped_term n t = true) args ->
  scoped n (sum_instantiate p args) = true.
Proof.
  intros Hp Ha. apply scoped_subst with (n := length args); [|exact Hp].
  intros i Hi. unfold sum_slots. apply Forall_forall with (x := nth i args (Var 0)) in Ha.
  - exact Ha.
  - now apply nth_In.
Qed.

Lemma sum_pair_terms_length t : length (sum_pair_terms t) = 2.
Proof. destruct t; reflexivity. Qed.

Lemma sum_pair_terms_scoped n t : term_wf TPred t = true -> scoped_term n t = true ->
  Forall (fun t => scoped_term (2*n) t = true) (sum_pair_terms t).
Proof.
  destruct t; cbn [term_wf fn0_ok fn1_ok fn2_ok]; try discriminate.
  intros _ Hn. cbn [scoped_term] in Hn. apply Nat.ltb_lt in Hn.
  cbn [sum_pair_terms]. repeat constructor; cbn [scoped_term]; apply Nat.ltb_lt; lia.
Qed.

Lemma sum_binary_template_scoped r : scoped 4 (sum_binary_template r) = true.
Proof. destruct r as [|[|r]]; reflexivity. Qed.
Lemma sum_ternary_template_scoped r : scoped 6 (sum_ternary_template r) = true.
Proof. destruct r; reflexivity. Qed.

Theorem sum_matrix_scoped p n : bounded p -> formula_wf TPred p = true ->
  scoped n p = true -> scoped (2*n) (sum_matrix p) = true.
Proof.
  intro Hb. revert n. induction Hb; intros n Hw Hs.
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Ha Hb].
    cbn [scoped] in Hs. apply andb_true_iff in Hs as [Hsa Hsb].
    apply sum_instantiate_scoped.
    + rewrite length_app, !sum_pair_terms_length. apply sum_equality_template_scoped.
    + apply Forall_app. split; now apply sum_pair_terms_scoped.
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [_ Ha].
    apply sum_instantiate_scoped.
    + rewrite sum_pair_terms_length. apply sum_zero_template_scoped.
    + now apply sum_pair_terms_scoped.
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hra Hb].
    apply andb_true_iff in Hra as [_ Ha].
    cbn [scoped] in Hs. apply andb_true_iff in Hs as [Hsa Hsb].
    apply sum_instantiate_scoped.
    + rewrite length_app, !sum_pair_terms_length. apply sum_binary_template_scoped.
    + apply Forall_app. split; now apply sum_pair_terms_scoped.
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hrab Hc].
    apply andb_true_iff in Hrab as [Hra Hb]. apply andb_true_iff in Hra as [_ Ha].
    cbn [scoped] in Hs. apply andb_true_iff in Hs as [Hsab Hsc].
    apply andb_true_iff in Hsab as [Hsa Hsb].
    apply sum_instantiate_scoped.
    + rewrite !length_app, !sum_pair_terms_length. apply sum_ternary_template_scoped.
    + apply Forall_app. split; [now apply sum_pair_terms_scoped|].
      apply Forall_app. split; now apply sum_pair_terms_scoped.
  - cbn [formula_wf scoped sum_matrix] in *. now apply IHHb.
  - cbn [formula_wf scoped sum_matrix] in *.
    apply andb_true_iff in Hw as [Hwp Hwq]. apply andb_true_iff in Hs as [Hsp Hsq].
    apply andb_true_iff. split; [now apply IHHb1|now apply IHHb2].
  - change (term_wf TPred t && formula_wf TPred p = true) in Hw.
    apply andb_true_iff in Hw as [Ht Hp].
    destruct t as [i|f|f t|f t u]; cbn [term_wf fn0_ok fn1_ok fn2_ok] in Ht;
      try discriminate.
    destruct i as [|j]; [discriminate|].
    change ((S j <? S n) && scoped (S n) p = true) in Hs.
    apply andb_true_iff in Hs as [Hj Hsp]. apply Nat.ltb_lt in Hj.
    change ((2*S j <? S (2*n)) &&
      ((2*S j <? S (S (2*n))) && scoped (S (S (2*n))) (sum_matrix p)) = true).
    apply andb_true_iff. split; [apply Nat.ltb_lt; lia|].
    apply andb_true_iff. split; [apply Nat.ltb_lt; lia|].
    replace (S (S (2*n))) with (2*S n) by lia. now apply IHHb.
Qed.

Lemma sum_translation_unfold p :
  sum_translation p = if boundedb p then sum_matrix p else
    match p with All q => All (All (sum_translation q)) | _ => sum_matrix p end.
Proof. destruct p; reflexivity. Qed.

Lemma sum_pi1_matrixb_unfold p :
  pi1_matrixb p = boundedb p || match p with All q => pi1_matrixb q | _ => false end.
Proof. destruct p; reflexivity. Qed.

Theorem sum_translation_language p : formula_wf TPred (sum_translation p) = true.
Proof.
  revert p. fix IH 1. intro p. rewrite sum_translation_unfold.
  pose proof (sum_matrix_delta0 p) as Hm. apply delta0b_correct in Hm as [Hw _].
  destruct (boundedb p); [exact Hw|]. destruct p; try exact Hw.
  cbn [formula_wf]. apply IH.
Qed.

Theorem sum_translation_pi1_matrix p : pi1_matrixb (sum_translation p) = true.
Proof.
  revert p. fix IH 1. intro p. rewrite sum_translation_unfold.
  assert (Hm : pi1_matrixb (sum_matrix p) = true).
  { pose proof (sum_matrix_delta0 p) as Hd. apply delta0b_correct in Hd as [_ Hb].
    rewrite sum_pi1_matrixb_unfold.
    rewrite boundedb_complete by exact Hb. reflexivity. }
  destruct (boundedb p); [exact Hm|]. destruct p; try exact Hm.
  change (boundedb (All (All (sum_translation p))) ||
    (boundedb (All (sum_translation p)) || pi1_matrixb (sum_translation p)) = true).
  apply orb_true_iff. right. apply orb_true_iff. right. apply IH.
Qed.

Theorem sum_translation_scoped p n : formula_wf TPred p = true -> scoped n p = true ->
  pi1_matrixb p = true -> scoped (2*n) (sum_translation p) = true.
Proof.
  revert p n. fix IH 1. intros p n Hw Hs Hp. rewrite sum_translation_unfold.
  destruct (boundedb p) eqn:Hb.
  - apply sum_matrix_scoped; [now apply boundedb_sound|exact Hw|exact Hs].
  - assert (Ht : match p with All q => pi1_matrixb q | _ => false end = true).
    { rewrite sum_pi1_matrixb_unfold in Hp.
      now rewrite Hb in Hp. }
    destruct p; try discriminate.
    change (scoped (S (S (2*n))) (sum_translation p) = true).
    replace (S (S (2*n))) with (2*S n) by lia. now apply IH.
Qed.

Theorem sum_translation_preserves_pi1 p : pi1_pred_sentenceb p = true ->
  pi1_pred_sentenceb (sum_translation p) = true.
Proof.
  unfold pi1_pred_sentenceb. intro H.
  apply andb_true_iff in H as [Hws Hp]. apply andb_true_iff in Hws as [Hw Hs].
  rewrite sum_translation_language, sum_translation_pi1_matrix. cbn [andb].
  rewrite andb_true_r.
  unfold closed in *. change (scoped (2*0) (sum_translation p) = true).
  now apply sum_translation_scoped.
Qed.

Theorem sum_translation_checked_sound p q : sum_translation_checked p = Some q ->
  pi1_pred_sentenceb p = true /\ q = sum_translation p /\ pi1_pred_sentenceb q = true.
Proof.
  unfold sum_translation_checked. destruct (pi1_pred_sentenceb p) eqn:Hp; [|discriminate].
  intro H. inversion H; subst q. split; [reflexivity|]. split; [reflexivity|].
  now apply sum_translation_preserves_pi1.
Qed.

Print Assumptions sum_zero_template_delta0.
Print Assumptions sum_equality_template_delta0.
Print Assumptions sum_order_template_delta0.
Print Assumptions sum_successor_template_delta0.
Print Assumptions sum_exponent_template_delta0.
Print Assumptions sum_addition_template_delta0.
Print Assumptions sum_multiplication_template_delta0.
Print Assumptions sum_matrix_delta0.
Print Assumptions sum_matrix_scoped.
Print Assumptions sum_translation_language.
Print Assumptions sum_translation_scoped.
Print Assumptions sum_translation_preserves_pi1.
Print Assumptions sum_translation_checked_sound.
