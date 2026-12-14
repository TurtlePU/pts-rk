(** Equality replacement in the original Hw EA context calculus. *)
From Stdlib Require Import Bool.Bool Lists.List.
From Hw Require Import Syntax Theories TheoryHilbertContext LogicalCertificates
  EAHilbertMM0Bridge generated.EAMM0LogicalProofs.
From PTSHw Require Import HWArithmetic HWContext.
Set Implicit Arguments.
Local Abbreviation ctx := (theory_context_derives TEA).
Local Abbreviation wf := (term_wf TEA).

Local Lemma eq_language G a b : ctx G (Eq a b) -> wf a = true /\ wf b = true.
Proof. intro h; apply andb_true_iff; exact (theory_context_language h). Qed.

Local Lemma refl G a : wf a = true -> ctx G (Eq a a).
Proof. intro w; apply TC_theorem; eapply object_checker_sound, check_logical_refl; exact w. Qed.

Local Lemma euclid G a b c : ctx G (Eq a b) -> ctx G (Eq a c) -> ctx G (Eq b c).
Proof.
  intros ab ac; destruct (eq_language ab) as [wa wb], (eq_language ac) as [_ wc].
  eapply TC_mp; [eapply TC_mp; [apply TC_theorem, (eamm_axiom (LEqEuclid a b c))|exact ab]|exact ac].
  - reflexivity.
  - cbn [formula_wf]; now rewrite wa, wb, wc.
Qed.

Local Lemma sym G a b : ctx G (Eq a b) -> ctx G (Eq b a).
Proof. intro ab; exact (euclid ab (refl G a (proj1 (eq_language ab)))). Qed.

Local Definition equal_env G (f g : nat -> term) := forall i, ctx G (Eq (f i) (g i)).

Local Lemma term_congruence G f g (same : equal_env G f g) a :
  wf a = true -> ctx G (Eq (subst_term f a) (subst_term g a)).
Proof.
  induction a as [i|k|k a IHa|k a IHa b IHb]; cbn [subst_term term_wf]; intro w.
  - apply same.
  - now apply refl.
  - apply andb_true_iff in w as [wk wa]; specialize (IHa wa).
    destruct (eq_language IHa) as [wa1 wa2].
    eapply TC_mp; [apply TC_theorem, (eamm_axiom (LFn1 k (subst_term f a) (subst_term g a)))|exact IHa].
    + reflexivity.
    + cbn [formula_wf term_wf]; now rewrite wk, wa1, wa2.
  - apply andb_true_iff in w as [wka wb]; apply andb_true_iff in wka as [wk wa].
    specialize (IHa wa); specialize (IHb wb).
    destruct (eq_language IHa) as [wa1 wa2], (eq_language IHb) as [wb1 wb2].
    eapply TC_mp; [eapply TC_mp; [apply TC_theorem, (eamm_axiom (LFn2 k (subst_term f a) (subst_term g a) (subst_term f b) (subst_term g b)))|exact IHa]|exact IHb].
    + reflexivity.
    + cbn [formula_wf term_wf]; now rewrite wk, wa1, wa2, wb1, wb2.
Qed.

Local Lemma eq_atom G a a' b b' : ctx G (Eq a a') -> ctx G (Eq b b') ->
  ctx G (Imp (Eq a b) (Eq a' b')).
Proof.
  intros aa bb; destruct (eq_language aa) as [wa _], (eq_language bb) as [wb _].
  assert (wab : formula_wf TEA (Eq a b) = true) by (cbn; now rewrite wa, wb).
  apply theory_context_deduction; [exact wab|].
  exact (euclid (sym (euclid (under _ aa) (first G (Eq a b) wab))) (under _ bb)).
Qed.

Local Lemma rel_atom G r a a' b b' : rel2_ok TEA r = true ->
  ctx G (Eq a a') -> ctx G (Eq b b') -> ctx G (Imp (Rel2 r a b) (Rel2 r a' b')).
Proof.
  intros wr aa bb; destruct (eq_language aa) as [wa wa'], (eq_language bb) as [wb wb'].
  apply conjunct_left with (q := Imp (Rel2 r a' b') (Rel2 r a b)).
  eapply TC_mp; [eapply TC_mp; [apply TC_theorem, (eamm_axiom (LRel2 r a a' b b'))|exact aa]|exact bb].
  - reflexivity.
  - cbn [Iff And formula_wf]; now rewrite wr, wa, wa', wb, wb'.
Qed.

(** Reversing the environments handles negative positions. Under a quantifier
    index zero stays fixed and both the context and the old images shift. *)
Local Lemma formula_congruence p : formula_wf TEA p = true ->
  forall G f g, equal_env G f g -> ctx G (Imp (subst f p) (subst g p)).
Proof.
  induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros w G f g same; cbn [subst]; cbn [formula_wf] in w.
  - apply andb_true_iff in w as [wa wb].
    apply eq_atom; now apply term_congruence.
  - discriminate.
  - apply andb_true_iff in w as [wra wb]; apply andb_true_iff in wra as [wr wa].
    apply rel_atom; [exact wr|now apply term_congruence|now apply term_congruence].
  - discriminate.
  - apply andb_true_iff in w as [wp wq].
    pose proof (IHp wp G g f (fun i => sym (same i))) as hp.
    pose proof (IHq wq G f g same) as hq.
    pose proof (theory_context_language hp) as wp_pair; apply andb_true_iff in wp_pair as [wp' wp0].
    pose proof (theory_context_language hq) as wq_pair; apply andb_true_iff in wq_pair as [wq0 wq'].
    exact (TC_mp (TC_mp (TC_theorem G (@eamm_imim _ _ _ _ wp' wp0 wq0 wq')) hp) hq).
  - pose proof (IHp w G g f (fun i => sym (same i))) as hp.
    pose proof (theory_context_language hp) as wp_pair; apply andb_true_iff in wp_pair as [wp' wp0].
    exact (TC_mp (TC_theorem G (@eamm_con3 _ _ wp' wp0)) hp).
  - apply theory_context_all_map, IHp; [exact w|].
    intros [|i]; [apply refl; reflexivity|exact (HWContext.rename (same i) S)].
Qed.

Theorem replacement G s t p :
  ctx G (Syntax.Eq (encode_term s) (encode_term t)) ->
  ctx G (encode (Source.inst s p)) -> ctx G (encode (Source.inst t p)).
Proof.
  intros eq_st; rewrite !instance_formula; unfold subst0.
  apply TC_mp, formula_congruence; [apply language|].
  intros [|i]; [exact eq_st|apply refl; reflexivity].
Qed.
Print Assumptions replacement.
