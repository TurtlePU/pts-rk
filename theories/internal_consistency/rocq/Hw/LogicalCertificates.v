(** Executable certificates used by the domain-relativized translation.

    Every constructor returns ordinary Hilbert proof data; its correctness
    theorem uses the existing checker and its reference-shifting builders.
    There are no additional object axioms or trusted proof shortcuts. *)
From Stdlib Require Import Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories.
Import ListNotations.
Set Implicit Arguments.

Definition logical_k p q : proof_data axiom_tag :=
  ax_certificate (LK p q) (Imp p (Imp q p)).
Definition logical_s p q r : proof_data axiom_tag :=
  ax_certificate (LS p q r)
    (Imp (Imp p (Imp q r)) (Imp (Imp p q) (Imp p r))).
Definition logical_c p q : proof_data axiom_tag :=
  ax_certificate (LC p q) (Imp (Imp (Not p) (Not q)) (Imp q p)).
Definition logical_all_dist p q : proof_data axiom_tag :=
  ax_certificate (LAllDist p q)
    (Imp (All (Imp p q)) (Imp (All p) (All q))).
Definition logical_vacuous p : proof_data axiom_tag :=
  ax_certificate (LVacuous p) (Imp p (All (ren S p))).
Definition logical_refl a : proof_data axiom_tag :=
  ax_certificate (LEqRefl a) (Eq a a).
Definition logical_euclid a b c : proof_data axiom_tag :=
  ax_certificate (LEqEuclid a b c)
    (Imp (Eq a b) (Imp (Eq a c) (Eq b c))).

Lemma check_logical_k T p q :
  formula_wf T p = true -> formula_wf T q = true ->
  check_proof T (logical_k p q) (Imp p (Imp q p)) = true.
Proof.
  intros Hp Hq. apply check_ax. unfold axiom_formula, raw_axiom, guard.
  cbn [formula_wf]. now rewrite Hp, Hq.
Qed.

Lemma check_logical_s T p q r :
  formula_wf T p = true -> formula_wf T q = true ->
  formula_wf T r = true ->
  check_proof T (logical_s p q r)
    (Imp (Imp p (Imp q r)) (Imp (Imp p q) (Imp p r))) = true.
Proof.
  intros Hp Hq Hr. apply check_ax. unfold axiom_formula, raw_axiom, guard.
  cbn [formula_wf]. now rewrite Hp, Hq, Hr.
Qed.

Lemma check_logical_c T p q :
  formula_wf T p = true -> formula_wf T q = true ->
  check_proof T (logical_c p q)
    (Imp (Imp (Not p) (Not q)) (Imp q p)) = true.
Proof.
  intros Hp Hq. apply check_ax. unfold axiom_formula, raw_axiom, guard.
  cbn [formula_wf]. now rewrite Hp, Hq.
Qed.

Lemma check_logical_all_dist T p q :
  formula_wf T p = true -> formula_wf T q = true ->
  check_proof T (logical_all_dist p q)
    (Imp (All (Imp p q)) (Imp (All p) (All q))) = true.
Proof.
  intros Hp Hq. apply check_ax. unfold axiom_formula, raw_axiom, guard.
  cbn [formula_wf]. now rewrite Hp, Hq.
Qed.

Lemma check_logical_vacuous T p : formula_wf T p = true ->
  check_proof T (logical_vacuous p) (Imp p (All (ren S p))) = true.
Proof.
  intro Hp. apply check_ax. unfold axiom_formula, raw_axiom, guard.
  cbn [formula_wf]. now rewrite formula_wf_ren, Hp.
Qed.

Lemma check_logical_refl T a : term_wf T a = true ->
  check_proof T (logical_refl a) (Eq a a) = true.
Proof.
  intro Ha. apply check_ax. unfold axiom_formula, raw_axiom, guard.
  cbn [formula_wf]. now rewrite Ha.
Qed.

Lemma check_logical_euclid T a b c :
  term_wf T a = true -> term_wf T b = true -> term_wf T c = true ->
  check_proof T (logical_euclid a b c)
    (Imp (Eq a b) (Imp (Eq a c) (Eq b c))) = true.
Proof.
  intros Ha Hb Hc. apply check_ax. unfold axiom_formula, raw_axiom, guard.
  cbn [formula_wf]. now rewrite Ha, Hb, Hc.
Qed.

Definition logical_identity p : proof_data axiom_tag :=
  mp_certificate
    (mp_certificate (logical_s p (Imp p p) p)
      (logical_k p (Imp p p))
      (Imp (Imp p (Imp p p)) (Imp p p)))
    (logical_k p p) (Imp p p).

Theorem check_logical_identity T p : formula_wf T p = true ->
  check_proof T (logical_identity p) (Imp p p) = true.
Proof.
  intro Hp. unfold logical_identity. eapply check_mp.
  - eapply check_mp.
    + apply check_logical_s; cbn; now rewrite Hp.
    + apply check_logical_k; cbn; now rewrite Hp.
  - now apply check_logical_k.
Qed.

Definition logical_weaken p q (cp : proof_data axiom_tag) :=
  mp_certificate (logical_k p q) cp (Imp q p).

Theorem check_logical_weaken T p q cp :
  formula_wf T q = true -> check_proof T cp p = true ->
  check_proof T (logical_weaken p q cp) (Imp q p) = true.
Proof.
  intros Hq Hp. unfold logical_weaken. eapply check_mp; [|exact Hp].
  apply check_logical_k; [eapply accepted_proof_language; exact Hp|exact Hq].
Qed.

Definition logical_compose p q r
    (cpq cqr : proof_data axiom_tag) : proof_data axiom_tag :=
  mp_certificate
    (mp_certificate (logical_s p q r)
      (logical_weaken (Imp q r) p cqr) (Imp (Imp p q) (Imp p r)))
    cpq (Imp p r).

Theorem check_logical_compose T p q r cpq cqr :
  check_proof T cpq (Imp p q) = true ->
  check_proof T cqr (Imp q r) = true ->
  check_proof T (logical_compose p q r cpq cqr) (Imp p r) = true.
Proof.
  intros Hpq Hqr.
  pose proof (@accepted_proof_language T cpq (Imp p q) Hpq) as Hwpq.
  pose proof (@accepted_proof_language T cqr (Imp q r) Hqr) as Hwqr.
  cbn [formula_wf] in Hwpq, Hwqr.
  apply andb_true_iff in Hwpq as [Hp Hq].
  apply andb_true_iff in Hwqr as [_ Hr].
  unfold logical_compose. eapply check_mp; [|exact Hpq].
  eapply check_mp.
  - now apply check_logical_s.
  - now apply check_logical_weaken.
Qed.

Definition logical_all_map p q (cpq : proof_data axiom_tag) :=
  mp_certificate (logical_all_dist p q)
    (gen_certificate cpq (Imp p q)) (Imp (All p) (All q)).

Theorem check_logical_all_map T p q cpq :
  check_proof T cpq (Imp p q) = true ->
  check_proof T (logical_all_map p q cpq) (Imp (All p) (All q)) = true.
Proof.
  intro H. pose proof (@accepted_proof_language T cpq (Imp p q) H) as Hw.
  cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hp Hq].
  unfold logical_all_map. eapply check_mp.
  - now apply check_logical_all_dist.
  - now apply check_gen.
Qed.

Definition relativized_all_dist domain p q : proof_data axiom_tag :=
  logical_compose
    (All (Imp domain (Imp p q)))
    (All (Imp (Imp domain p) (Imp domain q)))
    (Imp (All (Imp domain p)) (All (Imp domain q)))
    (logical_all_map (Imp domain (Imp p q))
      (Imp (Imp domain p) (Imp domain q)) (logical_s domain p q))
    (logical_all_dist (Imp domain p) (Imp domain q)).

Theorem check_relativized_all_dist T domain p q :
  formula_wf T domain = true -> formula_wf T p = true ->
  formula_wf T q = true ->
  check_proof T (relativized_all_dist domain p q)
    (Imp (All (Imp domain (Imp p q)))
      (Imp (All (Imp domain p)) (All (Imp domain q)))) = true.
Proof.
  intros Hd Hp Hq. unfold relativized_all_dist.
  eapply check_logical_compose.
  - apply check_logical_all_map. now apply check_logical_s.
  - apply check_logical_all_dist; cbn; now rewrite Hd, ?Hp, ?Hq.
Qed.

Definition relativized_vacuous domain p : proof_data axiom_tag :=
  logical_compose p (All (ren S p)) (All (Imp domain (ren S p)))
    (logical_vacuous p)
    (logical_all_map (ren S p) (Imp domain (ren S p))
      (logical_k (ren S p) domain)).

Theorem check_relativized_vacuous T domain p :
  formula_wf T domain = true -> formula_wf T p = true ->
  check_proof T (relativized_vacuous domain p)
    (Imp p (All (Imp domain (ren S p)))) = true.
Proof.
  intros Hd Hp. unfold relativized_vacuous.
  eapply check_logical_compose.
  - now apply check_logical_vacuous.
  - apply check_logical_all_map. apply check_logical_k; [|exact Hd].
    now rewrite formula_wf_ren.
Qed.

Print Assumptions check_logical_identity.
Print Assumptions check_logical_weaken.
Print Assumptions check_logical_compose.
Print Assumptions check_logical_all_map.
Print Assumptions check_relativized_all_dist.
Print Assumptions check_relativized_vacuous.
