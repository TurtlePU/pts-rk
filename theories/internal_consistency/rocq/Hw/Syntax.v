(** Shared finite first-order syntax for the Hw formalization.

    Variables are de Bruijn indices.  [All] binds index zero; passing under
    [All] shifts the images of all other variables.  Symbol numbers are local
    to a separately checked signature.  The syntax itself adds no theory
    axioms.  Everything below is constructive and uses no extensionality
    axiom. *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.

Inductive term : Set :=
| Var : nat -> term
| Fn0 : nat -> term
| Fn1 : nat -> term -> term
| Fn2 : nat -> term -> term -> term.

Inductive formula : Set :=
| Eq : term -> term -> formula
| Rel1 : nat -> term -> formula
| Rel2 : nat -> term -> term -> formula
| Rel3 : nat -> term -> term -> term -> formula
| Imp : formula -> formula -> formula
| Not : formula -> formula
| All : formula -> formula.

Definition And (p q : formula) : formula := Not (Imp p (Not q)).
Definition Or (p q : formula) : formula := Imp (Not p) q.
Definition Iff (p q : formula) : formula := And (Imp p q) (Imp q p).
Definition Ex (p : formula) : formula := Not (All (Not p)).

Definition term_eq_dec (t u : term) : {t = u} + {t <> u}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition formula_eq_dec (p q : formula) : {p = q} + {p <> q}.
Proof. decide equality; first [apply term_eq_dec | apply Nat.eq_dec]. Defined.

Definition term_eqb (t u : term) : bool :=
  if term_eq_dec t u then true else false.
Definition formula_eqb (p q : formula) : bool :=
  if formula_eq_dec p q then true else false.

Theorem term_eqb_eq t u : term_eqb t u = true <-> t = u.
Proof.
  unfold term_eqb. destruct (term_eq_dec t u); split; intro H;
    try reflexivity; try assumption; try discriminate; contradiction.
Qed.

Theorem formula_eqb_eq p q : formula_eqb p q = true <-> p = q.
Proof.
  unfold formula_eqb. destruct (formula_eq_dec p q); split; intro H;
    try reflexivity; try assumption; try discriminate; contradiction.
Qed.

Theorem term_eqb_refl t : term_eqb t t = true.
Proof. apply term_eqb_eq. reflexivity. Qed.
Theorem formula_eqb_refl p : formula_eqb p p = true.
Proof. apply formula_eqb_eq. reflexivity. Qed.

Definition up_ren (rho : nat -> nat) (x : nat) : nat :=
  match x with 0 => 0 | S y => S (rho y) end.

Fixpoint ren_term (rho : nat -> nat) (t : term) : term :=
  match t with
  | Var x => Var (rho x)
  | Fn0 f => Fn0 f
  | Fn1 f u => Fn1 f (ren_term rho u)
  | Fn2 f u v => Fn2 f (ren_term rho u) (ren_term rho v)
  end.

Fixpoint ren (rho : nat -> nat) (p : formula) : formula :=
  match p with
  | Eq t u => Eq (ren_term rho t) (ren_term rho u)
  | Rel1 r t => Rel1 r (ren_term rho t)
  | Rel2 r t u => Rel2 r (ren_term rho t) (ren_term rho u)
  | Rel3 r t u v => Rel3 r (ren_term rho t) (ren_term rho u) (ren_term rho v)
  | Imp q r => Imp (ren rho q) (ren rho r)
  | Not q => Not (ren rho q)
  | All q => All (ren (up_ren rho) q)
  end.

Definition up_subst (sigma : nat -> term) (x : nat) : term :=
  match x with 0 => Var 0 | S y => ren_term S (sigma y) end.

Fixpoint subst_term (sigma : nat -> term) (t : term) : term :=
  match t with
  | Var x => sigma x
  | Fn0 f => Fn0 f
  | Fn1 f u => Fn1 f (subst_term sigma u)
  | Fn2 f u v => Fn2 f (subst_term sigma u) (subst_term sigma v)
  end.

Fixpoint subst (sigma : nat -> term) (p : formula) : formula :=
  match p with
  | Eq t u => Eq (subst_term sigma t) (subst_term sigma u)
  | Rel1 r t => Rel1 r (subst_term sigma t)
  | Rel2 r t u => Rel2 r (subst_term sigma t) (subst_term sigma u)
  | Rel3 r t u v => Rel3 r (subst_term sigma t) (subst_term sigma u) (subst_term sigma v)
  | Imp q r => Imp (subst sigma q) (subst sigma r)
  | Not q => Not (subst sigma q)
  | All q => All (subst (up_subst sigma) q)
  end.

Definition single (t : term) (x : nat) : term :=
  match x with 0 => t | S y => Var y end.
Definition subst0 (t : term) (p : formula) : formula := subst (single t) p.

Fixpoint scoped_term (n : nat) (t : term) : bool :=
  match t with
  | Var x => x <? n
  | Fn0 _ => true
  | Fn1 _ u => scoped_term n u
  | Fn2 _ u v => scoped_term n u && scoped_term n v
  end.

Fixpoint scoped (n : nat) (p : formula) : bool :=
  match p with
  | Eq t u => scoped_term n t && scoped_term n u
  | Rel1 _ t => scoped_term n t
  | Rel2 _ t u => scoped_term n t && scoped_term n u
  | Rel3 _ t u v => scoped_term n t && scoped_term n u && scoped_term n v
  | Imp q r => scoped n q && scoped n r
  | Not q => scoped n q
  | All q => scoped (S n) q
  end.

Definition closed (p : formula) : bool := scoped 0 p.

Fixpoint occurs_term (x : nat) (t : term) : bool :=
  match t with
  | Var y => x =? y
  | Fn0 _ => false
  | Fn1 _ u => occurs_term x u
  | Fn2 _ u v => occurs_term x u || occurs_term x v
  end.

Fixpoint occurs (x : nat) (p : formula) : bool :=
  match p with
  | Eq t u => occurs_term x t || occurs_term x u
  | Rel1 _ t => occurs_term x t
  | Rel2 _ t u => occurs_term x t || occurs_term x u
  | Rel3 _ t u v => occurs_term x t || occurs_term x u || occurs_term x v
  | Imp q r => occurs x q || occurs x r
  | Not q => occurs x q
  | All q => occurs (S x) q
  end.

(** Pointwise extensionality is proved structurally, never postulated. *)
Lemma ren_term_ext rho tau t :
  (forall x, rho x = tau x) -> ren_term rho t = ren_term tau t.
Proof.
  intro H. induction t; simpl; f_equal; auto.
Qed.

Lemma ren_ext rho tau p :
  (forall x, rho x = tau x) -> ren rho p = ren tau p.
Proof.
  revert rho tau. induction p; intros rho tau H; simpl; f_equal;
    try (apply ren_term_ext; exact H); auto.
  apply IHp. intros [|x]; simpl; auto.
Qed.

Lemma subst_term_ext sigma tau t :
  (forall x, sigma x = tau x) -> subst_term sigma t = subst_term tau t.
Proof.
  intro H. induction t; simpl; f_equal; auto.
Qed.

Lemma subst_ext sigma tau p :
  (forall x, sigma x = tau x) -> subst sigma p = subst tau p.
Proof.
  revert sigma tau. induction p; intros sigma tau H; simpl; f_equal;
    try (apply subst_term_ext; exact H); auto.
  apply IHp. intros [|x]; simpl; [reflexivity | now rewrite H].
Qed.

Lemma ren_term_id t : ren_term (fun x => x) t = t.
Proof. induction t; simpl; f_equal; auto. Qed.

Theorem ren_id p : ren (fun x => x) p = p.
Proof.
  induction p; simpl; f_equal; try apply ren_term_id; auto.
  rewrite <- IHp at 2. apply ren_ext. intros [|x]; reflexivity.
Qed.

Lemma ren_term_comp rho tau t :
  ren_term rho (ren_term tau t) = ren_term (fun x => rho (tau x)) t.
Proof. induction t; simpl; f_equal; auto. Qed.

Theorem ren_comp rho tau p :
  ren rho (ren tau p) = ren (fun x => rho (tau x)) p.
Proof.
  revert rho tau. induction p; intros rho tau; simpl; f_equal;
    try apply ren_term_comp; auto.
  rewrite IHp. apply ren_ext. intros [|x]; reflexivity.
Qed.

Lemma subst_term_id t : subst_term Var t = t.
Proof. induction t; simpl; f_equal; auto. Qed.

Theorem subst_id p : subst Var p = p.
Proof.
  induction p; simpl; f_equal; try apply subst_term_id; auto.
  rewrite <- IHp at 2. apply subst_ext. intros [|x]; reflexivity.
Qed.

Lemma subst_term_ren sigma rho t :
  subst_term sigma (ren_term rho t) =
  subst_term (fun x => sigma (rho x)) t.
Proof. induction t; simpl; f_equal; auto. Qed.

Theorem subst_ren sigma rho p :
  subst sigma (ren rho p) = subst (fun x => sigma (rho x)) p.
Proof.
  revert sigma rho. induction p; intros sigma rho; simpl; f_equal;
    try apply subst_term_ren; auto.
  rewrite IHp. apply subst_ext. intros [|x]; reflexivity.
Qed.

Lemma ren_term_subst rho sigma t :
  ren_term rho (subst_term sigma t) =
  subst_term (fun x => ren_term rho (sigma x)) t.
Proof. induction t; simpl; f_equal; auto. Qed.

Theorem ren_subst rho sigma p :
  ren rho (subst sigma p) =
  subst (fun x => ren_term rho (sigma x)) p.
Proof.
  revert rho sigma. induction p; intros rho sigma; simpl; f_equal;
    try apply ren_term_subst; auto.
  rewrite IHp. apply subst_ext. intros [|x]; simpl; [reflexivity|].
  rewrite !ren_term_comp. apply ren_term_ext. reflexivity.
Qed.

Lemma subst_term_comp sigma tau t :
  subst_term sigma (subst_term tau t) =
  subst_term (fun x => subst_term sigma (tau x)) t.
Proof. induction t; simpl; f_equal; auto. Qed.

Theorem subst_comp sigma tau p :
  subst sigma (subst tau p) =
  subst (fun x => subst_term sigma (tau x)) p.
Proof.
  revert sigma tau. induction p; intros sigma tau; simpl; f_equal;
    try apply subst_term_comp; auto.
  rewrite IHp. apply subst_ext. intros [|x]; simpl; [reflexivity|].
  rewrite subst_term_ren, ren_term_subst. apply subst_term_ext. reflexivity.
Qed.

Lemma ren_term_as_subst rho t :
  ren_term rho t = subst_term (fun x => Var (rho x)) t.
Proof. induction t; simpl; f_equal; auto. Qed.

Theorem ren_as_subst rho p :
  ren rho p = subst (fun x => Var (rho x)) p.
Proof.
  revert rho. induction p; intro rho; simpl; f_equal;
    try apply ren_term_as_subst; auto.
  rewrite IHp. apply subst_ext. intros [|x]; reflexivity.
Qed.

(** Capture avoidance and the equations most useful at quantifier rules. *)
Lemma up_ren_zero rho : up_ren rho 0 = 0.
Proof. reflexivity. Qed.
Lemma up_ren_succ rho x : up_ren rho (S x) = S (rho x).
Proof. reflexivity. Qed.
Lemma up_subst_zero sigma : up_subst sigma 0 = Var 0.
Proof. reflexivity. Qed.
Lemma up_subst_succ sigma x : up_subst sigma (S x) = ren_term S (sigma x).
Proof. reflexivity. Qed.

Lemma subst0_ren_S t p : subst0 t (ren S p) = p.
Proof.
  unfold subst0. rewrite subst_ren.
  transitivity (subst Var p); [apply subst_ext; reflexivity | apply subst_id].
Qed.

Lemma ren_subst0 rho t p :
  ren rho (subst0 t p) = subst0 (ren_term rho t) (ren (up_ren rho) p).
Proof.
  unfold subst0. rewrite ren_subst, subst_ren.
  apply subst_ext. intros [|x]; reflexivity.
Qed.

Lemma subst_subst0 sigma t p :
  subst sigma (subst0 t p) =
  subst0 (subst_term sigma t) (subst (up_subst sigma) p).
Proof.
  unfold subst0. rewrite !subst_comp. apply subst_ext. intros [|x]; simpl.
  - reflexivity.
  - rewrite subst_term_ren.
    transitivity (subst_term Var (sigma x));
      [symmetry; apply subst_term_id | apply subst_term_ext; reflexivity].
Qed.

(** Scoping is an executable bound on free variable indices. *)
Theorem scoped_term_ren n m rho t :
  (forall x, x < n -> rho x < m) ->
  scoped_term n t = true -> scoped_term m (ren_term rho t) = true.
Proof.
  intros Hr. induction t; simpl; intro H.
  - apply Nat.ltb_lt. apply Hr. now apply Nat.ltb_lt.
  - reflexivity.
  - now apply IHt.
  - apply andb_true_iff in H as [H1 H2]. apply andb_true_iff.
    split; auto.
Qed.

Theorem scoped_ren n m rho p :
  (forall x, x < n -> rho x < m) ->
  scoped n p = true -> scoped m (ren rho p) = true.
Proof.
  revert n m rho.
  induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intros n m rho Hr H; simpl in *.
  - apply andb_true_iff in H as [H1 H2]. apply andb_true_iff.
    split; eapply scoped_term_ren; eauto.
  - eapply scoped_term_ren; eauto.
  - apply andb_true_iff in H as [H1 H2]. apply andb_true_iff.
    split; eapply scoped_term_ren; eauto.
  - apply andb_true_iff in H as [H12 H3].
    apply andb_true_iff in H12 as [H1 H2].
    apply andb_true_iff. split.
    + apply andb_true_iff. split; eapply scoped_term_ren; eauto.
    + eapply scoped_term_ren; eauto.
  - apply andb_true_iff in H as [H1 H2]. apply andb_true_iff.
    split; [eapply IHp | eapply IHq]; eauto.
  - eapply IHp; eauto.
  - eapply IHp with (n := S n); [|exact H]. intros [|x] Hx; simpl; [lia|].
    assert (rho x < m) by (apply Hr; lia). lia.
Qed.

Theorem scoped_term_subst n m sigma t :
  (forall x, x < n -> scoped_term m (sigma x) = true) ->
  scoped_term n t = true -> scoped_term m (subst_term sigma t) = true.
Proof.
  intro Hs. induction t; simpl; intro H.
  - apply Hs. now apply Nat.ltb_lt.
  - reflexivity.
  - now apply IHt.
  - apply andb_true_iff in H as [H1 H2]. apply andb_true_iff.
    split; auto.
Qed.

Theorem scoped_subst n m sigma p :
  (forall x, x < n -> scoped_term m (sigma x) = true) ->
  scoped n p = true -> scoped m (subst sigma p) = true.
Proof.
  revert n m sigma.
  induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intros n m sigma Hs H; simpl in *.
  - apply andb_true_iff in H as [H1 H2]. apply andb_true_iff.
    split; eapply scoped_term_subst; eauto.
  - eapply scoped_term_subst; eauto.
  - apply andb_true_iff in H as [H1 H2]. apply andb_true_iff.
    split; eapply scoped_term_subst; eauto.
  - apply andb_true_iff in H as [H12 H3].
    apply andb_true_iff in H12 as [H1 H2].
    apply andb_true_iff. split.
    + apply andb_true_iff. split; eapply scoped_term_subst; eauto.
    + eapply scoped_term_subst; eauto.
  - apply andb_true_iff in H as [H1 H2]. apply andb_true_iff.
    split; [eapply IHp | eapply IHq]; eauto.
  - eapply IHp; eauto.
  - eapply IHp with (n := S n); [|exact H]. intros [|x] Hx; simpl.
    + reflexivity.
    + eapply scoped_term_ren with (n := m); [|apply Hs; lia].
      intros y Hy. lia.
Qed.

Theorem scoped_subst0 n t p :
  scoped_term n t = true -> scoped (S n) p = true ->
  scoped n (subst0 t p) = true.
Proof.
  intros Ht Hp. unfold subst0. eapply scoped_subst with (n := S n); [|exact Hp].
  intros [|x] Hx; simpl; [exact Ht|]. apply Nat.ltb_lt. lia.
Qed.

Theorem scoped_term_mono n m t :
  n <= m -> scoped_term n t = true -> scoped_term m t = true.
Proof.
  intros Hnm Ht. rewrite <- (ren_term_id t).
  eapply scoped_term_ren with (n := n); [intros x Hx; simpl; lia | exact Ht].
Qed.

Theorem scoped_mono n m p :
  n <= m -> scoped n p = true -> scoped m p = true.
Proof.
  intros Hnm Hp. rewrite <- (ren_id p).
  eapply scoped_ren with (n := n); [intros x Hx; simpl; lia | exact Hp].
Qed.

Lemma subst_term_ext_scoped n sigma tau t :
  (forall x, x < n -> sigma x = tau x) ->
  scoped_term n t = true -> subst_term sigma t = subst_term tau t.
Proof.
  intro Hst. induction t; simpl; intro H.
  - apply Hst. now apply Nat.ltb_lt.
  - reflexivity.
  - f_equal. now apply IHt.
  - apply andb_true_iff in H as [H1 H2]. f_equal; auto.
Qed.

Theorem subst_ext_scoped n sigma tau p :
  (forall x, x < n -> sigma x = tau x) ->
  scoped n p = true -> subst sigma p = subst tau p.
Proof.
  revert n sigma tau.
  induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intros n sigma tau Hst H; simpl in *.
  - apply andb_true_iff in H as [H1 H2].
    f_equal; eapply subst_term_ext_scoped; eauto.
  - f_equal. eapply subst_term_ext_scoped; eauto.
  - apply andb_true_iff in H as [H1 H2].
    f_equal; eapply subst_term_ext_scoped; eauto.
  - apply andb_true_iff in H as [H12 H3].
    apply andb_true_iff in H12 as [H1 H2].
    f_equal; eapply subst_term_ext_scoped; eauto.
  - apply andb_true_iff in H as [H1 H2].
    f_equal; [eapply IHp | eapply IHq]; eauto.
  - f_equal. eapply IHp; eauto.
  - f_equal. eapply IHp with (n := S n); [|exact H]. intros [|x] Hx; simpl.
    + reflexivity.
    + rewrite Hst; [reflexivity | lia].
Qed.

Theorem closed_subst sigma p : closed p = true -> subst sigma p = p.
Proof.
  intro Hp. transitivity (subst Var p); [|apply subst_id].
  eapply subst_ext_scoped with (n := 0); [intros x Hx; lia | exact Hp].
Qed.

Theorem closed_ren rho p : closed p = true -> ren rho p = p.
Proof. intro Hp. rewrite ren_as_subst. now apply closed_subst. Qed.

Lemma occurs_term_ren_S t : occurs_term 0 (ren_term S t) = false.
Proof. induction t; simpl; auto. now rewrite IHt1, IHt2. Qed.

Theorem scoped_term_no_occurs n x t :
  n <= x -> scoped_term n t = true -> occurs_term x t = false.
Proof.
  intros Hnx. induction t; simpl; intro H.
  - apply Nat.eqb_neq. apply Nat.ltb_lt in H. lia.
  - reflexivity.
  - now apply IHt.
  - apply andb_true_iff in H as [H1 H2]. rewrite IHt1, IHt2; auto.
Qed.

Theorem scoped_no_occurs n x p :
  n <= x -> scoped n p = true -> occurs x p = false.
Proof.
  revert n x.
  induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intros n x Hnx H; simpl in *.
  - apply andb_true_iff in H as [H1 H2].
    rewrite (scoped_term_no_occurs n x t Hnx H1),
      (scoped_term_no_occurs n x u Hnx H2). reflexivity.
  - eapply scoped_term_no_occurs; eauto.
  - apply andb_true_iff in H as [H1 H2].
    rewrite (scoped_term_no_occurs n x t Hnx H1),
      (scoped_term_no_occurs n x u Hnx H2). reflexivity.
  - apply andb_true_iff in H as [H12 H3].
    apply andb_true_iff in H12 as [H1 H2].
    rewrite (scoped_term_no_occurs n x t Hnx H1),
      (scoped_term_no_occurs n x u Hnx H2),
      (scoped_term_no_occurs n x v Hnx H3). reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    rewrite (IHp n x Hnx H1), (IHq n x Hnx H2). reflexivity.
  - eapply IHp; eauto.
  - eapply IHp with (n := S n); [lia | exact H].
Qed.
