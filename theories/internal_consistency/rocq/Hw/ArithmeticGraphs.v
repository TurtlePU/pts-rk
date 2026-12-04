(** Deep formula templates for the bounded arithmetic graphs used by M2.

    These formulas use the exact canonical bounded-existential spelling
    recognized by [Theories.boundedb]. Every external parameter is renamed
    when a binder is introduced. The results below certify syntax, language,
    scope, and capture avoidance. They do not assert an object-level EA
    derivation of graph correctness or a proved correspondence with the
    separate shallow MM0 derivations. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories.
Set Implicit Arguments.

(** [body] is already expressed under its new binder; [bound] is external. *)
Definition bounded_exists (bound : term) (body : formula) : formula :=
  Not (All (Imp (le (Var 0) (ren_term S bound)) (Not body))).

Definition diff_formula (c a r : term) : formula := Eq (add a r) c.
Definition quotient_formula (c d q : term) : formula :=
  And (le (mul q d) c) (Not (le (mul (succ q) d) c)).
Definition remainder_formula (c d r : term) : formula :=
  And (Not (le d r))
    (bounded_exists c
      (Eq (ren_term S c)
        (add (mul (Var 0) (ren_term S d)) (ren_term S r)))).
Definition shift_formula (c k q : term) : formula :=
  quotient_formula c (exp2 k) q.
Definition low_formula (c w r : term) : formula :=
  remainder_formula c (exp2 w) r.
Definition field_formula (c w i r : term) : formula :=
  bounded_exists c
    (And (shift_formula (ren_term S c)
            (mul (ren_term S w) (ren_term S i)) (Var 0))
         (low_formula (Var 0) (ren_term S w) (ren_term S r))).
Definition bit_formula (c i b : term) : formula :=
  field_formula c one i b.

Theorem bounded_exists_bound_fresh t :
  occurs_term 0 (ren_term S t) = false.
Proof. apply ren_term_avoids. intros x; discriminate. Qed.

Lemma arithmetic_bounded_and p q : bounded p -> bounded q -> bounded (And p q).
Proof. intros Hp Hq. apply B_Not, B_Imp; [exact Hp | now apply B_Not]. Qed.

Theorem bounded_exists_bounded t p : bounded p -> bounded (bounded_exists t p).
Proof.
  intro Hp. apply B_Not, B_All.
  - apply bounded_exists_bound_fresh.
  - now apply B_Not.
Qed.

Theorem diff_formula_bounded c a r : bounded (diff_formula c a r).
Proof. apply B_Eq. Qed.
Theorem quotient_formula_bounded c d q : bounded (quotient_formula c d q).
Proof. apply arithmetic_bounded_and; [apply B_Rel2 | apply B_Not, B_Rel2]. Qed.
Theorem remainder_formula_bounded c d r : bounded (remainder_formula c d r).
Proof.
  apply arithmetic_bounded_and; [apply B_Not, B_Rel2 |].
  apply bounded_exists_bounded, B_Eq.
Qed.
Theorem shift_formula_bounded c k q : bounded (shift_formula c k q).
Proof. apply quotient_formula_bounded. Qed.
Theorem low_formula_bounded c w r : bounded (low_formula c w r).
Proof. apply remainder_formula_bounded. Qed.
Theorem field_formula_bounded c w i r : bounded (field_formula c w i r).
Proof.
  apply bounded_exists_bounded, arithmetic_bounded_and.
  - apply shift_formula_bounded.
  - apply low_formula_bounded.
Qed.
Theorem bit_formula_bounded c i b : bounded (bit_formula c i b).
Proof. apply field_formula_bounded. Qed.

Theorem bounded_exists_language t p :
  term_wf TEA t = true -> formula_wf TEA p = true ->
  formula_wf TEA (bounded_exists t p) = true.
Proof.
  intros Ht Hp. unfold bounded_exists, le. cbn.
  rewrite term_wf_ren, Ht, Hp. reflexivity.
Qed.

Theorem diff_formula_language c a r :
  term_wf TEA c = true -> term_wf TEA a = true -> term_wf TEA r = true ->
  formula_wf TEA (diff_formula c a r) = true.
Proof. intros Hc Ha Hr. unfold diff_formula, add; cbn; now rewrite Hc, Ha, Hr. Qed.

Theorem quotient_formula_language c d q :
  term_wf TEA c = true -> term_wf TEA d = true -> term_wf TEA q = true ->
  formula_wf TEA (quotient_formula c d q) = true.
Proof.
  intros Hc Hd Hq. unfold quotient_formula, And, le, mul, succ; cbn.
  now rewrite Hc, Hd, Hq.
Qed.

Theorem remainder_formula_language c d r :
  term_wf TEA c = true -> term_wf TEA d = true -> term_wf TEA r = true ->
  formula_wf TEA (remainder_formula c d r) = true.
Proof.
  intros Hc Hd Hr. unfold remainder_formula, bounded_exists, And, le, add, mul; cbn.
  repeat rewrite term_wf_ren. now rewrite Hc, Hd, Hr.
Qed.

Theorem shift_formula_language c k q :
  term_wf TEA c = true -> term_wf TEA k = true -> term_wf TEA q = true ->
  formula_wf TEA (shift_formula c k q) = true.
Proof. intros Hc Hk Hq. apply quotient_formula_language; cbn; assumption. Qed.

Theorem low_formula_language c w r :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA r = true ->
  formula_wf TEA (low_formula c w r) = true.
Proof. intros Hc Hw Hr. apply remainder_formula_language; cbn; assumption. Qed.

Theorem field_formula_language c w i r :
  term_wf TEA c = true -> term_wf TEA w = true ->
  term_wf TEA i = true -> term_wf TEA r = true ->
  formula_wf TEA (field_formula c w i r) = true.
Proof.
  intros Hc Hw Hi Hr. apply bounded_exists_language; [exact Hc |].
  unfold And. cbn [formula_wf]. apply andb_true_iff; split.
  - apply shift_formula_language; cbn; repeat rewrite term_wf_ren;
      try rewrite Hw, Hi; auto.
  - apply low_formula_language; cbn; repeat rewrite term_wf_ren; auto.
Qed.

Theorem bit_formula_language c i b :
  term_wf TEA c = true -> term_wf TEA i = true -> term_wf TEA b = true ->
  formula_wf TEA (bit_formula c i b) = true.
Proof. intros Hc Hi Hb. apply field_formula_language; cbn; auto. Qed.

Theorem diff_formula_delta0 c a r :
  term_wf TEA c = true -> term_wf TEA a = true -> term_wf TEA r = true ->
  delta0b TEA (diff_formula c a r) = true.
Proof.
  intros Hc Ha Hr. apply delta0b_correct. split.
  - now apply diff_formula_language.
  - apply diff_formula_bounded.
Qed.
Theorem quotient_formula_delta0 c d q :
  term_wf TEA c = true -> term_wf TEA d = true -> term_wf TEA q = true ->
  delta0b TEA (quotient_formula c d q) = true.
Proof.
  intros Hc Hd Hq. apply delta0b_correct. split.
  - now apply quotient_formula_language.
  - apply quotient_formula_bounded.
Qed.
Theorem remainder_formula_delta0 c d r :
  term_wf TEA c = true -> term_wf TEA d = true -> term_wf TEA r = true ->
  delta0b TEA (remainder_formula c d r) = true.
Proof.
  intros Hc Hd Hr. apply delta0b_correct. split.
  - now apply remainder_formula_language.
  - apply remainder_formula_bounded.
Qed.
Theorem shift_formula_delta0 c k q :
  term_wf TEA c = true -> term_wf TEA k = true -> term_wf TEA q = true ->
  delta0b TEA (shift_formula c k q) = true.
Proof.
  intros Hc Hk Hq. apply delta0b_correct. split.
  - now apply shift_formula_language.
  - apply shift_formula_bounded.
Qed.
Theorem low_formula_delta0 c w r :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA r = true ->
  delta0b TEA (low_formula c w r) = true.
Proof.
  intros Hc Hw Hr. apply delta0b_correct. split.
  - now apply low_formula_language.
  - apply low_formula_bounded.
Qed.
Theorem field_formula_delta0 c w i r :
  term_wf TEA c = true -> term_wf TEA w = true ->
  term_wf TEA i = true -> term_wf TEA r = true ->
  delta0b TEA (field_formula c w i r) = true.
Proof.
  intros Hc Hw Hi Hr. apply delta0b_correct. split.
  - now apply field_formula_language.
  - apply field_formula_bounded.
Qed.
Theorem bit_formula_delta0 c i b :
  term_wf TEA c = true -> term_wf TEA i = true -> term_wf TEA b = true ->
  delta0b TEA (bit_formula c i b) = true.
Proof.
  intros Hc Hi Hb. apply delta0b_correct. split.
  - now apply bit_formula_language.
  - apply bit_formula_bounded.
Qed.

Lemma arithmetic_scoped_lift n t :
  scoped_term (S n) (ren_term S t) = scoped_term n t.
Proof. induction t; cbn; auto. now rewrite IHt1, IHt2. Qed.

Theorem bounded_exists_scoped n t p :
  scoped_term n t = true -> scoped (S n) p = true ->
  scoped n (bounded_exists t p) = true.
Proof.
  intros Ht Hp. unfold bounded_exists, le; cbn.
  rewrite arithmetic_scoped_lift, Ht, Hp. reflexivity.
Qed.

Theorem diff_formula_scoped n c a r :
  scoped_term n c = true -> scoped_term n a = true -> scoped_term n r = true ->
  scoped n (diff_formula c a r) = true.
Proof. intros Hc Ha Hr. unfold diff_formula, add; cbn; now rewrite Hc, Ha, Hr. Qed.
Theorem quotient_formula_scoped n c d q :
  scoped_term n c = true -> scoped_term n d = true -> scoped_term n q = true ->
  scoped n (quotient_formula c d q) = true.
Proof.
  intros Hc Hd Hq. unfold quotient_formula, And, le, mul, succ; cbn.
  now rewrite Hc, Hd, Hq.
Qed.
Theorem remainder_formula_scoped n c d r :
  scoped_term n c = true -> scoped_term n d = true -> scoped_term n r = true ->
  scoped n (remainder_formula c d r) = true.
Proof.
  intros Hc Hd Hr. unfold remainder_formula, bounded_exists, And, le, add, mul; cbn.
  repeat rewrite arithmetic_scoped_lift. now rewrite Hc, Hd, Hr.
Qed.
Theorem shift_formula_scoped n c k q :
  scoped_term n c = true -> scoped_term n k = true -> scoped_term n q = true ->
  scoped n (shift_formula c k q) = true.
Proof. intros Hc Hk Hq. apply quotient_formula_scoped; cbn; assumption. Qed.
Theorem low_formula_scoped n c w r :
  scoped_term n c = true -> scoped_term n w = true -> scoped_term n r = true ->
  scoped n (low_formula c w r) = true.
Proof. intros Hc Hw Hr. apply remainder_formula_scoped; cbn; assumption. Qed.
Theorem field_formula_scoped n c w i r :
  scoped_term n c = true -> scoped_term n w = true ->
  scoped_term n i = true -> scoped_term n r = true ->
  scoped n (field_formula c w i r) = true.
Proof.
  intros Hc Hw Hi Hr. apply bounded_exists_scoped; [exact Hc |].
  unfold And. cbn [scoped]. apply andb_true_iff; split.
  - apply shift_formula_scoped; cbn; repeat rewrite arithmetic_scoped_lift;
      try rewrite Hw, Hi; auto.
  - apply low_formula_scoped; cbn; repeat rewrite arithmetic_scoped_lift; auto.
Qed.
Theorem bit_formula_scoped n c i b :
  scoped_term n c = true -> scoped_term n i = true -> scoped_term n b = true ->
  scoped n (bit_formula c i b) = true.
Proof. intros Hc Hi Hb. apply field_formula_scoped; cbn; auto. Qed.

(** Naturality exposes the capture-avoiding behavior of every template. *)
Lemma arithmetic_ren_lift rho t :
  ren_term (up_ren rho) (ren_term S t) = ren_term S (ren_term rho t).
Proof. rewrite !ren_term_comp. apply ren_term_ext. intro x; reflexivity. Qed.
Lemma arithmetic_subst_lift sigma t :
  subst_term (up_subst sigma) (ren_term S t) = ren_term S (subst_term sigma t).
Proof.
  rewrite subst_term_ren, ren_term_subst.
  apply subst_term_ext. intro x; reflexivity.
Qed.

Theorem bounded_exists_ren rho t p :
  ren rho (bounded_exists t p) =
  bounded_exists (ren_term rho t) (ren (up_ren rho) p).
Proof.
  unfold bounded_exists, le. cbn.
  now rewrite arithmetic_ren_lift.
Qed.
Theorem bounded_exists_subst sigma t p :
  subst sigma (bounded_exists t p) =
  bounded_exists (subst_term sigma t) (subst (up_subst sigma) p).
Proof.
  unfold bounded_exists, le. cbn.
  now rewrite arithmetic_subst_lift.
Qed.

Theorem diff_formula_ren rho c a r :
  ren rho (diff_formula c a r) =
  diff_formula (ren_term rho c) (ren_term rho a) (ren_term rho r).
Proof. reflexivity. Qed.
Theorem quotient_formula_ren rho c d q :
  ren rho (quotient_formula c d q) =
  quotient_formula (ren_term rho c) (ren_term rho d) (ren_term rho q).
Proof. reflexivity. Qed.
Theorem remainder_formula_ren rho c d r :
  ren rho (remainder_formula c d r) =
  remainder_formula (ren_term rho c) (ren_term rho d) (ren_term rho r).
Proof.
  unfold remainder_formula. cbn [ren And]. rewrite bounded_exists_ren.
  cbn [ren ren_term add mul le]. repeat rewrite arithmetic_ren_lift.
  reflexivity.
Qed.
Theorem shift_formula_ren rho c k q :
  ren rho (shift_formula c k q) =
  shift_formula (ren_term rho c) (ren_term rho k) (ren_term rho q).
Proof. reflexivity. Qed.
Theorem low_formula_ren rho c w r :
  ren rho (low_formula c w r) =
  low_formula (ren_term rho c) (ren_term rho w) (ren_term rho r).
Proof. apply remainder_formula_ren. Qed.
Theorem field_formula_ren rho c w i r :
  ren rho (field_formula c w i r) =
  field_formula (ren_term rho c) (ren_term rho w) (ren_term rho i) (ren_term rho r).
Proof.
  unfold field_formula. rewrite bounded_exists_ren. cbn [ren And].
  rewrite shift_formula_ren, low_formula_ren.
  cbn [ren_term mul]. repeat rewrite arithmetic_ren_lift. reflexivity.
Qed.
Theorem bit_formula_ren rho c i b :
  ren rho (bit_formula c i b) =
  bit_formula (ren_term rho c) (ren_term rho i) (ren_term rho b).
Proof. apply field_formula_ren. Qed.

Theorem diff_formula_subst sigma c a r :
  subst sigma (diff_formula c a r) =
  diff_formula (subst_term sigma c) (subst_term sigma a) (subst_term sigma r).
Proof. reflexivity. Qed.
Theorem quotient_formula_subst sigma c d q :
  subst sigma (quotient_formula c d q) =
  quotient_formula (subst_term sigma c) (subst_term sigma d) (subst_term sigma q).
Proof. reflexivity. Qed.
Theorem remainder_formula_subst sigma c d r :
  subst sigma (remainder_formula c d r) =
  remainder_formula (subst_term sigma c) (subst_term sigma d) (subst_term sigma r).
Proof.
  unfold remainder_formula. cbn [subst And]. rewrite bounded_exists_subst.
  cbn [subst subst_term add mul le]. repeat rewrite arithmetic_subst_lift.
  reflexivity.
Qed.
Theorem shift_formula_subst sigma c k q :
  subst sigma (shift_formula c k q) =
  shift_formula (subst_term sigma c) (subst_term sigma k) (subst_term sigma q).
Proof. reflexivity. Qed.
Theorem low_formula_subst sigma c w r :
  subst sigma (low_formula c w r) =
  low_formula (subst_term sigma c) (subst_term sigma w) (subst_term sigma r).
Proof. apply remainder_formula_subst. Qed.
Theorem field_formula_subst sigma c w i r :
  subst sigma (field_formula c w i r) =
  field_formula (subst_term sigma c) (subst_term sigma w)
    (subst_term sigma i) (subst_term sigma r).
Proof.
  unfold field_formula. rewrite bounded_exists_subst. cbn [subst And].
  rewrite shift_formula_subst, low_formula_subst.
  cbn [subst_term mul]. repeat rewrite arithmetic_subst_lift. reflexivity.
Qed.
Theorem bit_formula_subst sigma c i b :
  subst sigma (bit_formula c i b) =
  bit_formula (subst_term sigma c) (subst_term sigma i) (subst_term sigma b).
Proof. apply field_formula_subst. Qed.

Theorem field_formula_no_extra_variables n c w i r x :
  n <= x -> scoped_term n c = true -> scoped_term n w = true ->
  scoped_term n i = true -> scoped_term n r = true ->
  occurs x (field_formula c w i r) = false.
Proof.
  intros Hx Hc Hw Hi Hr. apply scoped_no_occurs with (n := n); [exact Hx |].
  now apply field_formula_scoped.
Qed.

(** These are syntactic axiom-recognition results, not graph-correctness proofs. *)
Lemma arithmetic_induction_language p :
  formula_wf TEA p = true -> formula_wf TEA (induction_formula p) = true.
Proof.
  intro Hp.
  assert (Hz : formula_wf TEA (subst0 zero p) = true).
  { apply formula_wf_subst; [intros [|x]; reflexivity | exact Hp]. }
  assert (Hs : formula_wf TEA (subst succ_subst p) = true).
  { apply formula_wf_subst; [intros [|x]; reflexivity | exact Hp]. }
  cbn [induction_formula And formula_wf]. now rewrite Hz, Hs, Hp.
Qed.

Theorem delta0_induction_recognized p :
  delta0b TEA p = true ->
  axiom_formula TEA (EAInd p) = Some (induction_formula p).
Proof.
  intro Hd.
  assert (Hw : formula_wf TEA p = true).
  { unfold delta0b in Hd. now apply andb_true_iff in Hd as [Hw _]. }
  unfold axiom_formula. change ((match guard (delta0b TEA p) (induction_formula p) with
    | Some q => guard (formula_wf TEA q) q | None => None end) = Some (induction_formula p)).
  unfold guard at 1. rewrite Hd.
  change ((if formula_wf TEA (induction_formula p) then Some (induction_formula p) else None) =
    Some (induction_formula p)).
  now rewrite (arithmetic_induction_language p Hw).
Qed.

Theorem field_induction_recognized c w i r :
  term_wf TEA c = true -> term_wf TEA w = true ->
  term_wf TEA i = true -> term_wf TEA r = true ->
  axiom_formula TEA (EAInd (field_formula c w i r)) =
  Some (induction_formula (field_formula c w i r)).
Proof.
  intros Hc Hw Hi Hr. apply delta0_induction_recognized.
  now apply field_formula_delta0.
Qed.

Print Assumptions remainder_formula_delta0.
Print Assumptions field_formula_delta0.
Print Assumptions bit_formula_delta0.
Print Assumptions field_formula_scoped.
Print Assumptions field_formula_subst.
Print Assumptions field_formula_no_extra_variables.
Print Assumptions field_induction_recognized.
