From Stdlib Require Import Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Congruence Reduction Typing Ranks AbstractRewriting.
From PTSrk.ExplicitPTS Require Import Paths Judgment Demands TheoremFile FileCosts.

(** Source operation f : A -> A -> A. Every shared operand in this family
    is a variable in the body of a let. The compiler emits the ordinary
    application and lambda instructions for that let. *)
Definition arr {n} (A B : Term nat n) := Π A (shift B).
Definition dup_type {n} (A : Term nat n) := arr A (arr A A).

Lemma shift_arr {n} (A B : Term nat n) : shift (arr A B) = arr (shift A) (shift B).
Proof.
  unfold arr, shift. simpl. f_equal.
  rewrite !rename_comp. apply rename_ext. reflexivity.
Qed.
Lemma cancel {n} (T u : Term nat n) : shift T ◁ u = T.
Proof. unfold subst, shift. rewrite replace_rename. apply replace_var. Qed.

Definition duplicate {n} (a f x : Fin n) : explicit n :=
  let A := var a : Term nat n in
  application A (shift A)
    (application A (shift (arr A A)) (variable f) (variable x)) (variable x).

Fixpoint shared (k : nat) {n} (a f x : Fin n) : explicit n :=
  match k with
  | O => variable x
  | S k' => match k' with
    | O => duplicate a f x
    | S _ => application (var a) (var (fsucc a))
        (abstraction (variable a) (var (fsucc a))
           (duplicate (fsucc a) (fsucc f) fzero)) (shared k' a f x)
    end
  end.

Lemma duplicate_checks {n} (G : Ctx nat n) a f x :
  G !! f = dup_type (var a) -> G !! x = var a ->
  checks (duplicate a f x) G (var a).
Proof.
  intros F X. unfold duplicate. cbn [checks]. fold (@shift nat n (var a)).
  split. { split. { symmetry. exact F. } split; [symmetry; exact X |].
           now rewrite cancel. }
  split; [symmetry; exact X | now rewrite cancel].
Qed.

Theorem shared_checks k {n} (G : Ctx nat n) a f x s :
  G !! a = 𝓤 s -> G !! f = dup_type (var a) -> G !! x = var a ->
  checks (shared k a f x) G (var a).
Proof.
  revert n G a f x s. induction k as [|k IH]; intros n G a f x s A F X.
  - cbn. symmetry. exact X.
  - destruct k as [|j]. { apply duplicate_checks; assumption. }
    cbn [shared checks]. split.
    + split. { exists s. now symmetry. }
      split; [|reflexivity].
      apply duplicate_checks.
      * change (shift (G !! f) = dup_type (var (fsucc a))). rewrite F. unfold dup_type. now rewrite !shift_arr.
      * reflexivity.
    + split; [now apply (IH _ _ _ _ _ s) | reflexivity].
Qed.

Lemma duplicate_words {n} (a f x : Fin n) : words (duplicate a f x) = 11.
Proof. reflexivity. Qed.

(** These count the actual literal fields of the explicit derivation. *)
Theorem shared_linear k {n} (a f x : Fin n) :
  words (shared k a f x) <= 17 * k + 1 /\ tokens (erase (shared k a f x)) <= 8*k+1.
Proof.
  revert n a f x. induction k as [|k IH]; intros n a f x.
  - cbn. auto.
  - destruct k as [|j]. { split; cbv; lia. }
    specialize (IH _ a f x).
    cbn [shared words tokens erase duplicate arr shift rename] in *. lia.
Qed.

Fixpoint source_tree k {n} (f x : Term nat n) : Term nat n :=
  match k with O => x | S j => let v := source_tree j f x in app (app f v) v end.

Lemma open_let {n m} (rho : Fin n -> Term nat m) b v :
  replace (transpose rho) b ◁ v = replace (fin_match v rho) b.
Proof.
  unfold subst. rewrite replace_replace. apply replace_ext.
  intros i. dependent elimination i; [reflexivity | apply cancel].
Qed.

Theorem sharing_erases k {n m} a f x (rho : Fin n -> Term nat m) :
  RTC (step nat m) (replace rho (erase (shared k a f x))) (source_tree k (rho f) (rho x)).
Proof.
  revert n m a f x rho. induction k as [|k IH]; intros n m a f x rho.
  - constructor.
  - destruct k as [|j]. { constructor. }
    cbn [shared erase replace]. eapply rtc_step; [apply step_beta |].
    rewrite open_let. cbn [duplicate erase replace fin_match source_tree].
    specialize (IH _ _ a f x rho).
    apply (app_cong_par nat (fun n => RTC (step nat n))); [|exact IH].
    apply (app_cong_par nat (fun n => RTC (step nat n))); [reflexivity | exact IH].
Qed.

(** The public MM0 declaration has one sort W, its proof family P, the binary
    operation f, an argument x and one hypothesis P(e_k). *)
Local Abbreviation i0 := fzero.
Local Abbreviation i1 := (fsucc i0).
Local Abbreviation i2 := (fsucc i1).
Local Abbreviation i3 := (fsucc i2).

Definition family_domain : explicit 1 := product (variable i0) (universe 0).
Definition operator_domain : explicit 2 :=
  product (variable i1) (product (variable i2) (variable i3)).
Definition argument_domain : explicit 3 := variable i2.
Definition prop_at k : explicit 4 := application (var i3) (𝓤 0) (variable i2) (shared k i3 i1 i0).

Record derived n := derive { code : explicit n; result : Term nat n }.
Arguments derive {n} _ _.
Arguments code {n} _.
Arguments result {n} _.
Definition abstract {n} (d : explicit n) (b : derived (S n)) : derived n :=
  derive (abstraction d (result b) (code b)) (Π (erase d) (result b)).
Lemma abstract_checks {n} (G : Ctx nat n) d b s :
  checks d G (𝓤 s) -> checks (code b) (G & erase d) (result b) ->
  checks (code (abstract d b)) G (result (abstract d b)).
Proof. intros D B. cbn. split; [now exists s | auto]. Qed.

Definition form_context : Ctx nat 4 :=
  ε & 𝓤 0 & erase family_domain & erase operator_domain & erase argument_domain.
Lemma prop_checks k : checks (prop_at k) form_context (𝓤 0).
Proof.
  cbn [prop_at checks]. split; [reflexivity|]. split; [|reflexivity].
  apply (shared_checks k _ _ _ _ 0); reflexivity.
Qed.

Definition projected k :=
  let d := prop_at k in
  abstract (universe 0) (abstract family_domain (abstract operator_domain
    (abstract argument_domain (abstract d (derive (variable i0) (shift (erase d))))))).
Definition public_file k := entry empty_file (inline (code (projected k))) (result (projected k)).

Theorem public_checked k : checked_file (public_file k).
Proof.
  split; [exact I|]. exists (code (projected k)). split; [apply expand_inline|].
  unfold projected.
  eapply abstract_checks with (s:=0); [reflexivity|].
  eapply abstract_checks with (s:=1); [cbn; eauto 6 |].
  eapply abstract_checks with (s:=1); [cbn; eauto 9 |].
  eapply abstract_checks with (s:=0); [reflexivity|].
  eapply abstract_checks with (s:=0); [apply prop_checks|]. reflexivity.
Qed.

Lemma inline_size {n g} (e : explicit n) : inline_words (@inline g _ e) = words e.
Proof. induction e; cbn; try destruct c; cbn; congruence. Qed.

Theorem public_sizes k :
  file_words (public_file k) <= 256 * (k+1) /\
  longest (signature (public_file k)) <= 64 * (k+1).
Proof.
  pose proof (@shared_linear k 4 i3 i1 i0) as [W T].
  unfold public_file. cbn [file_words]. rewrite inline_size.
  cbn [signature longest projected abstract code result prop_at family_domain operator_domain
       argument_domain words tokens erase file_words] in *.
  unfold shift. rewrite !rename_tokens. cbn [tokens]. lia.
Qed.

Print Assumptions sharing_erases.
Print Assumptions public_checked.
Print Assumptions public_sizes.
