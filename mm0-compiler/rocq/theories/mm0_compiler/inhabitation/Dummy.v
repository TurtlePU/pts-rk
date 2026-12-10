From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRCheck.
From PTSrk.Combinatory Require Import NativeCanonicity.
Import ListNotations CommonCodes.

(** The signature of the MM0 dummy example, with its sort [D] abstract.
    Names 0 through 6 stand for W, Pr, D, atom, truth, point and discharge.
    Name 7 is the extra dummy, and 8 is local to the two axiom types. *)
Local Abbreviation W := (NVar 0).
Local Abbreviation Pr := (NApp (NVar 1)).
Local Abbreviation D := (NVar 2).
Local Abbreviation atom := (NApp (NVar 3)).
Local Abbreviation truth := (NVar 4).
Local Abbreviation x := (NVar 8).

Definition signature : list (nat * named) :=
  [(0, NSort 0); (1, NArrow W (NSort 0)); (2, NSort 0);
   (3, NArrow D W); (4, W);
   (5, NPi 8 D (Pr (atom x)));
   (6, NPi 8 D (NArrow (Pr (atom x)) (Pr truth)))].

Definition K := close (npis signature (Pr truth)) eq_refl.
Definition with_dummy := signature ++ [(7, D)].
Definition K_with_dummy := close (npis with_dummy (Pr truth)) eq_refl.

(** Discharge the premise with the very same dummy used by [point]. *)
Definition witness := close
  (nlams with_dummy (napps (NVar 6) [NVar 7; NApp (NVar 5) (NVar 7)]))
  eq_refl.

Theorem K_formed : @typ nat RankSorts 0 ε K (𝓤 2).
Proof. apply (RkCheck.run_check_sound 48). vm_compute. reflexivity. Qed.

Theorem witness_typed : @typ nat RankSorts 0 ε witness K_with_dummy.
Proof. apply (RkCheck.run_check_sound 48). vm_compute. reflexivity. Qed.

(** Under [λ E : U0], instantiate all seven parameters in source order.
    At [atom], the reference to E crosses the binder of its argument. *)
Definition specialize {n} (t : Term nat n) : Term nat n :=
  let E : Term nat (S n) := var fzero in
  lam (𝓤 0) (fold_left (@app nat (S n))
    [𝓤 0; lam (𝓤 0) (var fzero); E; lam E (shift E); E;
     lam E (var fzero); lam E (lam (shift E) (var fzero))]
    (shift t)).

Local Lemma specialize_replace {m n} (s : Fin m -> Term nat n) (t : Term nat m) :
  replace s (specialize t) = specialize (replace s t).
Proof.
  unfold specialize. cbn [fold_left replace].
  assert (lift : replace (transpose s) (shift t) = shift (replace s t)).
  { unfold shift. rewrite replace_rename, rename_replace. reflexivity. }
  now rewrite lift.
Qed.

Local Lemma open_specialization :
  @typ nat RankSorts 1 (cons ε K) (specialize (var fzero)) (shift Bottom).
Proof. apply (RkCheck.run_check_sound 48). vm_compute. reflexivity. Qed.

Theorem specialize_typed (t : Term nat 0) :
  @typ nat RankSorts 0 ε t K -> @typ nat RankSorts 0 ε (specialize t) Bottom.
Proof.
  intro typed.
  pose proof (substitution_lemma RankSorts t K _ _ open_specialization typed) as closed.
  unfold subst in closed. rewrite specialize_replace in closed. exact closed.
Qed.

Theorem K_empty (t : Term nat 0) : ~ @typ nat RankSorts 0 ε t K.
Proof. intro typed. exact (NativeCanonicity.void_empty _ (specialize_typed t typed)). Qed.

Print Assumptions K_formed.
Print Assumptions witness_typed.
Print Assumptions specialize_typed.
Print Assumptions K_empty.
