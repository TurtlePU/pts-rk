(** Natural-deduction reasoning inside the original Hw Hilbert calculus. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories Hilbert LogicalCertificates TheoryHilbertContext
  EAHilbertSubstitution EAHilbertMM0Bridge EAMM0LogicalRules.
From PTSHw Require Import HWArithmetic.
Import ListNotations.
Local Abbreviation ctx := (theory_context_derives TEA).
Local Abbreviation wf p := (formula_wf TEA p = true).
Set Implicit Arguments.

Lemma monotone G p (h : ctx G p) : forall D, incl G D -> ctx D p.
Proof.
  induction h; intros D inc; [now apply TC_theorem | apply TC_assumption; auto | eapply TC_mp; eauto |].
  apply TC_generalize, IHh. intros a ha; apply in_map_iff in ha as [b [<- hb]]; apply in_map, inc, hb.
Qed.

Lemma under G p q : ctx G q -> ctx (p :: G) q.
Proof. intro h; eapply monotone; [exact h|apply incl_tl, incl_refl]. Qed.

Lemma first G p : wf p -> ctx (p :: G) p.
Proof. intro hp; apply TC_assumption; [now left|exact hp]. Qed.

Lemma rename G p (h : ctx G p) f : ctx (map (Syntax.ren f) G) (Syntax.ren f p).
Proof.
  revert f; induction h; intro f.
  - apply TC_theorem, ea_provable_renaming; assumption.
  - apply TC_assumption; [now apply in_map|now rewrite formula_wf_ren].
  - eapply TC_mp; [apply (IHh1 f)|apply IHh2].
  - apply TC_generalize. specialize (IHh (up_ren f)). rewrite !map_map in *.
    replace (map (fun x => ren S (ren f x)) Gamma) with
      (map (fun x => ren (up_ren f) (ren S x)) Gamma) by
      (apply map_ext; intro a; rewrite !ren_comp; reflexivity). exact IHh.
Qed.

Lemma clash G p q (hp : ctx G p) (hn : ctx G (Not p)) (hq : wf q) : ctx G q.
Proof.
  eapply TC_mp; [|exact hp]. eapply TC_mp.
  - eapply TC_theorem, object_checker_sound, check_logical_c; [exact hq|exact (theory_context_language hp)].
  - apply theory_context_weaken; [exact hq|exact hn].
Qed.

Lemma zero_reflexive G : ctx G (Eq zero zero).
Proof. apply TC_theorem; apply (eamm_axiom (LEqRefl zero)); reflexivity. Qed.

Lemma absurd G p : ctx G falsum -> wf p -> ctx G p.
Proof. intros h hp; exact (clash p (zero_reflexive G) h hp). Qed.

Lemma reductio G p : wf p -> ctx (Not p :: G) falsum -> ctx G p.
Proof.
  intros hp h. eapply TC_mp; [|apply zero_reflexive]. eapply TC_mp.
  - eapply TC_theorem, object_checker_sound, check_logical_c; [exact hp|reflexivity].
  - now apply theory_context_deduction.
Qed.

Lemma negative G p : wf p -> ctx (p :: G) falsum -> ctx G (Not p).
Proof.
  intros hp h; apply reductio; [exact hp|].
  eapply TC_mp; [apply under, theory_context_deduction; [exact hp|exact h]|].
  eapply TC_mp; [apply TC_theorem, ea_logic_double_negation_elim; exact hp|now apply first].
Qed.

Lemma conjunction G p q : ctx G p -> ctx G q -> ctx G (And p q).
Proof.
  intros a b; apply negative.
  - cbn; rewrite (theory_context_language a), (theory_context_language b); reflexivity.
  - apply (clash falsum (under _ b)); [eapply TC_mp; [apply first; cbn; rewrite (theory_context_language a), (theory_context_language b); reflexivity|now apply under]|reflexivity].
Qed.

Lemma conjunct_left G p q : ctx G (And p q) -> ctx G p.
Proof.
  intro h; pose proof (theory_context_language h) as w; cbn in w.
  apply andb_true_iff in w as [hp hq]. apply reductio; [exact hp|].
  eapply clash; [|now apply under; exact h|reflexivity].
  apply theory_context_deduction; [exact hp|]. eapply clash; [now apply first|apply under, first; exact hp|exact hq].
Qed.

Lemma conjunct_right G p q : ctx G (And p q) -> ctx G q.
Proof.
  intro h; pose proof (theory_context_language h) as w; cbn in w.
  apply andb_true_iff in w as [hp hq]. apply reductio; [exact hq|].
  eapply clash; [|apply under; exact h|reflexivity].
  apply theory_context_weaken; [exact hp|apply first; exact hq].
Qed.

Lemma disjunction_left G p q : ctx G p -> wf q -> ctx G (Or p q).
Proof.
  intros h hq; apply theory_context_deduction; [exact (theory_context_language h)|].
  eapply clash; [apply under; exact h|apply first; exact (theory_context_language h)|exact hq].
Qed.

Lemma disjunction_cases G p q r :
  ctx G (Or p q) -> ctx (p :: G) r -> ctx (q :: G) r -> ctx G r.
Proof.
  intros disj left right. pose proof (theory_context_language disj) as w; cbn in w.
  apply andb_true_iff in w as [hp hq]. pose proof (theory_context_language left) as hr.
  apply reductio; [exact hr|]. eapply clash; [|now apply first|reflexivity].
  eapply TC_mp; [apply under, theory_context_deduction; [exact hq|exact right]|].
  eapply TC_mp; [apply under; exact disj|]. apply negative; [exact hp|].
  eapply clash; [|apply under, first; exact hr|reflexivity].
  eapply TC_mp; [apply under, under, theory_context_deduction; [exact hp|exact left]|now apply first].
Qed.

Lemma existential_intro G p t : wf p -> term_wf TEA t = true ->
  ctx G (subst0 t p) -> ctx G (Ex p).
Proof.
  intros hp ht h. apply negative; [exact hp|].
  eapply clash; [apply under; exact h| |reflexivity].
  change (ctx (All (Not p) :: G) (subst0 t (Not p))). apply theory_context_all_elim; [apply first; exact hp|exact ht].
Qed.

Lemma existential_elim G p q : wf p -> wf q ->
  ctx G (Ex p) -> ctx (p :: map (ren S) G) (ren S q) -> ctx G q.
Proof.
  intros hp hq hex body. apply reductio; [exact hq|].
  eapply clash; [|apply under; exact hex|reflexivity].
  apply TC_generalize, negative; [exact hp|]. cbn.
  eapply clash; [|apply under, first; change (wf (ren S q)); now rewrite formula_wf_ren|reflexivity].
  eapply TC_mp; [apply under, under, theory_context_deduction; [exact hp|exact body]|now apply first].
Qed.
