(** Scoped syntax of the analysis calculus. Only products carry written rank
    tags. The existing PTS raw beta relation hosts the untyped erasure:
    inert constants are sorts, and all untyped lambdas have a dummy annotation. *)
From Stdlib Require Import Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.FiniteObservations Require CheckedEquality.
From ManuscriptWeakHead Require Export CheckedEquations.

Inductive expr (n : nat) : Type :=
| sort : nat -> expr n
| product : nat -> nat -> expr n -> expr (S n) -> expr n
| variable : Fin n -> expr n
| abstraction : expr n -> expr (S n) -> expr n
| application : expr n -> expr n -> expr n.
Arguments sort {n}.
Arguments product {n}.
Arguments variable {n}.
Arguments abstraction {n}.
Arguments application {n}.

Fixpoint ren {m n} (f : Fin m -> Fin n) (t : expr m) : expr n :=
  match t with
  | sort i => sort i
  | product a b A B => product a b (ren f A) (ren (weak f) B)
  | variable i => variable (f i)
  | abstraction A s => abstraction (ren f A) (ren (weak f) s)
  | application u v => application (ren f u) (ren f v)
  end.

Definition lift {m n} (f : Fin m -> expr n) : Fin (S m) -> expr (S n) :=
  fin_match (variable fzero) (fun i => ren fsucc (f i)).

Fixpoint sub {m n} (f : Fin m -> expr n) (t : expr m) : expr n :=
  match t with
  | sort i => sort i
  | product a b A B => product a b (sub f A) (sub (lift f) B)
  | variable i => f i
  | abstraction A s => abstraction (sub f A) (sub (lift f) s)
  | application u v => application (sub f u) (sub f v)
  end.

Definition single {n} (s : expr (S n)) (u : expr n) :=
  sub (fin_match u (@variable n)) s.

Lemma ren_ext m (s : expr m) : forall n (f g : Fin m -> Fin n),
  (forall i, f i = g i) -> ren f s = ren g s.
Proof.
  induction s; intros k h g E; simpl; f_equal; auto;
    apply IHs2; intro j; dependent elimination j; simpl; auto using f_equal.
Qed.

Lemma sub_ext m (s : expr m) : forall n (f g : Fin m -> expr n),
  (forall i, f i = g i) -> sub f s = sub g s.
Proof.
  induction s; intros k h g E; simpl; auto; f_equal; auto;
    apply IHs2; intro j; dependent elimination j; simpl; auto using f_equal.
Qed.

Lemma ren_ren m (s : expr m) : forall k n (f : Fin k -> Fin n) (g : Fin m -> Fin k),
  ren f (ren g s) = ren (fun i => f (g i)) s.
Proof.
  induction s; intros; simpl; f_equal; auto; rewrite IHs2;
    apply ren_ext; intro j; dependent elimination j; reflexivity.
Qed.

Lemma ren_sub m (s : expr m) : forall k n (f : Fin k -> Fin n) (g : Fin m -> expr k),
  ren f (sub g s) = sub (fun i => ren f (g i)) s.
Proof.
  induction s; intros; simpl; f_equal; auto; rewrite IHs2;
    apply sub_ext; intro j; dependent elimination j; simpl; auto; now rewrite !ren_ren.
Qed.

Lemma sub_ren m (s : expr m) : forall k n (f : Fin k -> expr n) (g : Fin m -> Fin k),
  sub f (ren g s) = sub (fun i => f (g i)) s.
Proof.
  induction s; intros; simpl; f_equal; auto; rewrite IHs2;
    apply sub_ext; intro j; dependent elimination j; reflexivity.
Qed.

Lemma sub_sub m (s : expr m) : forall k n (f : Fin k -> expr n) (g : Fin m -> expr k),
  sub f (sub g s) = sub (fun i => sub f (g i)) s.
Proof.
  induction s; intros; simpl; f_equal; auto; rewrite IHs2;
    apply sub_ext; intro j; dependent elimination j; simpl; auto; now rewrite sub_ren, ren_sub.
Qed.

Lemma sub_vars m (s : expr m) : sub variable s = s.
Proof.
  induction s; simpl; f_equal; auto; rewrite <- IHs2 at 2;
    apply sub_ext; intro j; dependent elimination j; reflexivity.
Qed.

Lemma ren_single m n (s : expr (S m)) u (f : Fin m -> Fin n) :
  ren f (single s u) = single (ren (weak f) s) (ren f u).
Proof.
  unfold single; rewrite ren_sub, sub_ren; apply sub_ext;
    intro j; dependent elimination j; reflexivity.
Qed.

Lemma sub_single m n (s : expr (S m)) u (f : Fin m -> expr n) :
  sub f (single s u) = single (sub (lift f) s) (sub f u).
Proof.
  unfold single; rewrite !sub_sub; apply sub_ext; intro j; dependent elimination j;
    simpl; auto; now rewrite sub_ren, sub_vars.
Qed.

Definition pi_mark := 0.
Definition sort_mark := 1.
Definition dummy := 2.
Definition index (i : nat) := S (S (S i)).
Local Abbreviation raw := (Term nat).
Definition abs {n} (s : raw (S n)) : raw n := lam (𝓤 dummy) s.
Definition tuple {n} (u v w x y : raw n) : raw n :=
  abs (app (app (app (app (app (var fzero) (shift u)) (shift v))
                      (shift w)) (shift x)) (shift y)).
Definition universe {n} i : raw n :=
  tuple (𝓤 sort_mark) (𝓤 (index i)) (𝓤 (index 0)) (𝓤 dummy) (𝓤 dummy).
Definition pi_code {n} a b (A : raw n) (B : raw (S n)) :=
  tuple (𝓤 pi_mark) (𝓤 (index a)) (𝓤 (index b)) A (abs B).

Fixpoint erase {n} (t : expr n) : raw n :=
  match t with
  | sort i => universe i
  | product a b A B => pi_code a b (erase A) (erase B)
  | variable i => var i
  | abstraction _ s => abs (erase s)
  | application f u => app (erase f) (erase u)
  end.

Lemma ren_tuple m n (f : Fin m -> Fin n) u v w x y :
  rename f (tuple u v w x y) =
  tuple (rename f u) (rename f v) (rename f w) (rename f x) (rename f y).
Proof. unfold tuple, abs, shift; simpl; now rewrite !rename_comp. Qed.
Lemma sub_tuple m n (f : Fin m -> raw n) u v w x y :
  replace f (tuple u v w x y) =
  tuple (replace f u) (replace f v) (replace f w) (replace f x) (replace f y).
Proof. unfold tuple, abs, shift; simpl; now rewrite !replace_rename, !rename_replace. Qed.

Lemma erase_ren m (s : expr m) : forall n (f : Fin m -> Fin n),
  erase (ren f s) = rename f (erase s).
Proof.
  induction s; intros; cbn [ren erase]; unfold pi_code, universe; rewrite ?ren_tuple;
    rewrite ?IHs1, ?IHs2; reflexivity.
Qed.

Lemma erase_sub m (s : expr m) : forall n (f : Fin m -> expr n),
  erase (sub f s) = replace (fun i => erase (f i)) (erase s).
Proof.
  induction s; intros; cbn [sub erase]; unfold pi_code, universe; rewrite ?sub_tuple;
    cbn [replace abs]; rewrite ?IHs1, ?IHs2; try reflexivity;
    unfold abs; repeat match goal with
    | |- replace _ _ = replace _ _ => apply replace_ext; intro i; dependent elimination i; simpl; auto using erase_ren
    | |- _ => f_equal
    end.
Qed.

Lemma erase_single n (s : expr (S n)) u :
  erase (single s u) = subst (erase s) (erase u).
Proof.
  unfold single, subst; rewrite erase_sub; apply replace_ext;
    intro i; dependent elimination i; reflexivity.
Qed.

Definition conv {n} (s t : expr n) := equation (erase s) (erase t).

(** A fixed Church selector computes on arbitrary open fields. Each
    application discards its binder by the ordinary scoped substitution. *)
Definition select_type n := Fin (S (S (S (S (S n))))) .
Definition selector {n} (i : select_type n) : raw n :=
  abs (abs (abs (abs (abs (var i))))).
Definition field1 n : select_type n := fsucc (fsucc (fsucc fzero)).
Definition field2 n : select_type n := fsucc (fsucc fzero).
Definition field3 n : select_type n := fsucc fzero.
Definition field4 n : select_type n := fzero.

Lemma tuple_open n (u v w x y k : raw n) :
  equation (app (tuple u v w x y) k) (app (app (app (app (app k u) v) w) x) y).
Proof.
  eapply compose; [apply contract |].
  unfold subst, shift; simpl; rewrite !replace_rename; cbn [fin_match];
    rewrite !replace_var; apply identical.
Defined.

Local Ltac head_beta :=
  first [apply contract | eapply operator; head_beta].
Local Ltac select_field :=
  eapply compose; [apply tuple_open |];
  unfold selector, field1, field2, field3, field4, abs;
  do 5 (eapply compose; [head_beta |]; cbn [subst replace rename transpose fin_match eq_rect]);
  repeat first [progress cbn [subst replace rename transpose fin_match eq_rect]
               | progress unfold shift
               | rewrite replace_rename | rewrite replace_var | rewrite rename_comp
               | rewrite replace_replace]; apply identical.

Lemma project1 n (u v w x y : raw n) :
  equation (app (tuple u v w x y) (selector (field1 n))) v.
Proof. select_field. Defined.
Lemma project2 n (u v w x y : raw n) :
  equation (app (tuple u v w x y) (selector (field2 n))) w.
Proof. select_field. Defined.
Lemma project3 n (u v w x y : raw n) :
  equation (app (tuple u v w x y) (selector (field3 n))) x.
Proof. select_field. Defined.
Lemma project4 n (u v w x y : raw n) :
  equation (app (tuple u v w x y) (selector (field4 n))) y.
Proof. select_field. Defined.

Lemma open_abs_target n (u : raw (S n)) :
  subst (rename (weak (@fsucc n)) u) (var fzero) = u.
Proof.
  unfold subst; rewrite replace_rename.
  transitivity (replace (@var nat (S n)) u).
  - apply replace_ext; intro i; dependent elimination i; reflexivity.
  - apply replace_var.
Qed.

Lemma open_abs n (u : raw (S n)) :
  equation (app (shift (abs u)) (var fzero)) u.
Proof.
  eapply compose; [apply contract|].
  exact (eq_rect_r (fun s => equation s u) (identical u) (open_abs_target n u)).
Defined.

Definition abs_injective n (s t : raw (S n)) (E : equation (abs s) (abs t)) : equation s t :=
  compose (reverse (open_abs n s))
    (compose (operator (var fzero) (renamed fsucc E)) (open_abs n t)).

(** The only observation used is discrimination of two literal inert indices
    by their checked raw equation. The sibling proof accepts every scope. *)
Definition constant_separation := forall n i j, equation (@𝓤 nat n i) (𝓤 j) -> i = j.

Lemma observed_constants : constant_separation.
Proof.
  intros n i j [e [checked [src dst]]].
  exact (CheckedEquality.constant_separation e i j src dst checked).
Qed.

Lemma index_separation (separate : constant_separation) n i j :
  equation (@𝓤 nat n (index i)) (𝓤 (index j)) -> i = j.
Proof. intro E; pose proof (separate _ _ _ E); unfold index in *; lia. Qed.

Lemma product_fields_using (separate : constant_separation) n a b c d
  (A C : expr n) (B D : expr (S n)) :
  conv (product a b A B) (product c d C D) ->
  ((a = c) * (b = d) * conv A C * conv B D)%type.
Proof.
  intro E; unfold conv in *; cbn [erase] in E; unfold pi_code in E.
  pose (project := fun (k x y : raw n)
    (l : equation (app (tuple (𝓤 pi_mark) (𝓤 (index a)) (𝓤 (index b)) (erase A) (abs (erase B))) k) x)
    (r : equation (app (tuple (𝓤 pi_mark) (𝓤 (index c)) (𝓤 (index d)) (erase C) (abs (erase D))) k) y) =>
    compose (reverse l) (compose (operator k E) r)).
  repeat split.
  - apply (index_separation separate n); eapply project; apply project1.
  - apply (index_separation separate n); eapply project; apply project2.
  - eapply project; apply project3.
  - apply abs_injective; eapply project; apply project4.
Defined.

Lemma sort_not_variable_using (separate : constant_separation) n i (x : Fin n) :
  conv (sort i) (variable x) -> False.
Proof.
  intro E. pose proof (substituted (fun _ => @universe 0 (S i)) E) as H.
  cbn [erase replace] in H; unfold universe in H; rewrite sub_tuple in H.
  pose (P := project1 0 (𝓤 sort_mark) (𝓤 (index i)) (𝓤 (index 0)) (𝓤 dummy) (𝓤 dummy)).
  pose (Q := project1 0 (𝓤 sort_mark) (𝓤 (index (S i))) (𝓤 (index 0)) (𝓤 dummy) (𝓤 dummy)).
  pose proof (compose (reverse P) (compose (operator (selector (field1 0)) H) Q)) as K.
  pose proof (index_separation separate _ _ _ K); lia.
Qed.

Definition product_fields := product_fields_using observed_constants.
Definition sort_not_variable := sort_not_variable_using observed_constants.

Definition family_equation n (B : raw (S n)) (s t : raw n) (E : equation s t) :
  equation (subst B s) (subst B t) :=
  compose (reverse (contract (𝓤 dummy) B s))
    (compose (operand (abs B) E) (contract (𝓤 dummy) B t)).
