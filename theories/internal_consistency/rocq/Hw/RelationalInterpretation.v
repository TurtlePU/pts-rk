(** Capture-avoiding, one-dimensional interpretation of predicate arithmetic.

    This is the syntactic interpretation layer, not an assertion that EA's
    axioms hold in H.  In particular, arithmetic graph templates remain
    explicit input data.  The checked entry point rejects function symbols
    and relation symbols outside TPred before returning an H formula.

    Template slots are in argument order: slot 0 is the first argument,
    slot 1 the second, and slot 2 the third.  Each template has no other
    free variables.  Substitution, including its existing binder lifting,
    performs every atomic instantiation. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories.
Set Implicit Arguments.

Record relational_interpretation : Set := {
  interp_domain : formula;
  interp_zero : formula;
  interp_order : formula;
  interp_succ : formula;
  interp_exp : formula;
  interp_add : formula;
  interp_mul : formula
}.

Definition interpretation_scopedb (I : relational_interpretation) : bool :=
  scoped 1 (interp_domain I) && scoped 1 (interp_zero I) &&
  scoped 2 (interp_order I) && scoped 2 (interp_succ I) &&
  scoped 2 (interp_exp I) && scoped 3 (interp_add I) &&
  scoped 3 (interp_mul I).

Definition interpretation_languageb (I : relational_interpretation) : bool :=
  formula_wf TH (interp_domain I) && formula_wf TH (interp_zero I) &&
  formula_wf TH (interp_order I) && formula_wf TH (interp_succ I) &&
  formula_wf TH (interp_exp I) && formula_wf TH (interp_add I) &&
  formula_wf TH (interp_mul I).

Definition interpretation_validb (I : relational_interpretation) : bool :=
  interpretation_scopedb I && interpretation_languageb I.

Definition slots1 (a : term) (x : nat) : term :=
  match x with 0 => a | _ => Var 0 end.
Definition slots2 (a b : term) (x : nat) : term :=
  match x with 0 => a | 1 => b | _ => Var 0 end.
Definition slots3 (a b c : term) (x : nat) : term :=
  match x with 0 => a | 1 => b | 2 => c | _ => Var 0 end.

Definition instantiate1 (p : formula) (a : term) : formula := subst (slots1 a) p.
Definition instantiate2 (p : formula) (a b : term) : formula := subst (slots2 a b) p.
Definition instantiate3 (p : formula) (a b c : term) : formula := subst (slots3 a b c) p.

(** These dispatch functions are total.  Their fallback cases are unreachable
    at the checked entry point for out-of-signature source symbols. *)
Definition binary_template (I : relational_interpretation) (r : nat) : formula :=
  match r with 0 => interp_order I | 1 => interp_succ I | _ => interp_exp I end.
Definition ternary_template (I : relational_interpretation) (r : nat) : formula :=
  match r with 0 => interp_add I | _ => interp_mul I end.

Fixpoint translate (I : relational_interpretation) (p : formula) : formula :=
  match p with
  | Eq a b => Eq a b
  | Rel1 _ a => instantiate1 (interp_zero I) a
  | Rel2 r a b => instantiate2 (binary_template I r) a b
  | Rel3 r a b c => instantiate3 (ternary_template I r) a b c
  | Imp p q => Imp (translate I p) (translate I q)
  | Not p => Not (translate I p)
  | All p => All (Imp (interp_domain I) (translate I p))
  end.

Theorem translate_imp I p q :
  translate I (Imp p q) = Imp (translate I p) (translate I q).
Proof. reflexivity. Qed.
Theorem translate_not I p : translate I (Not p) = Not (translate I p).
Proof. reflexivity. Qed.
Theorem translate_all I p :
  translate I (All p) = All (Imp (interp_domain I) (translate I p)).
Proof. reflexivity. Qed.
Theorem translate_and I p q :
  translate I (And p q) = And (translate I p) (translate I q).
Proof. reflexivity. Qed.
Theorem translate_or I p q :
  translate I (Or p q) = Or (translate I p) (translate I q).
Proof. reflexivity. Qed.
Theorem translate_iff I p q :
  translate I (Iff p q) = Iff (translate I p) (translate I q).
Proof. reflexivity. Qed.
Theorem translate_ex I p :
  translate I (Ex p) = Not (All (Imp (interp_domain I) (Not (translate I p)))).
Proof. reflexivity. Qed.

Lemma interpretation_scopes I : interpretation_scopedb I = true ->
  scoped 1 (interp_domain I) = true /\ scoped 1 (interp_zero I) = true /\
  scoped 2 (interp_order I) = true /\ scoped 2 (interp_succ I) = true /\
  scoped 2 (interp_exp I) = true /\ scoped 3 (interp_add I) = true /\
  scoped 3 (interp_mul I) = true.
Proof. unfold interpretation_scopedb. repeat rewrite andb_true_iff. tauto. Qed.

Lemma interpretation_languages I : interpretation_languageb I = true ->
  formula_wf TH (interp_domain I) = true /\ formula_wf TH (interp_zero I) = true /\
  formula_wf TH (interp_order I) = true /\ formula_wf TH (interp_succ I) = true /\
  formula_wf TH (interp_exp I) = true /\ formula_wf TH (interp_add I) = true /\
  formula_wf TH (interp_mul I) = true.
Proof. unfold interpretation_languageb. repeat rewrite andb_true_iff. tauto. Qed.

Lemma binary_template_scoped I r : interpretation_scopedb I = true ->
  scoped 2 (binary_template I r) = true.
Proof.
  intro H. apply interpretation_scopes in H.
  destruct r as [|[|r]]; cbn [binary_template]; tauto.
Qed.
Lemma ternary_template_scoped I r : interpretation_scopedb I = true ->
  scoped 3 (ternary_template I r) = true.
Proof.
  intro H. apply interpretation_scopes in H.
  destruct r; cbn [ternary_template]; tauto.
Qed.
Lemma binary_template_language I r : interpretation_languageb I = true ->
  formula_wf TH (binary_template I r) = true.
Proof.
  intro H. apply interpretation_languages in H.
  destruct r as [|[|r]]; cbn [binary_template]; tauto.
Qed.
Lemma ternary_template_language I r : interpretation_languageb I = true ->
  formula_wf TH (ternary_template I r) = true.
Proof.
  intro H. apply interpretation_languages in H.
  destruct r; cbn [ternary_template]; tauto.
Qed.

Lemma subst_instantiate1 sigma p a : scoped 1 p = true ->
  subst sigma (instantiate1 p a) = instantiate1 p (subst_term sigma a).
Proof.
  intro Hp. unfold instantiate1. rewrite subst_comp.
  eapply subst_ext_scoped with (n := 1); [|exact Hp].
  intros [|x] Hx; [reflexivity|lia].
Qed.
Lemma subst_instantiate2 sigma p a b : scoped 2 p = true ->
  subst sigma (instantiate2 p a b) =
  instantiate2 p (subst_term sigma a) (subst_term sigma b).
Proof.
  intro Hp. unfold instantiate2. rewrite subst_comp.
  eapply subst_ext_scoped with (n := 2); [|exact Hp].
  intros [|[|x]] Hx; try reflexivity; lia.
Qed.
Lemma subst_instantiate3 sigma p a b c : scoped 3 p = true ->
  subst sigma (instantiate3 p a b c) =
  instantiate3 p (subst_term sigma a) (subst_term sigma b) (subst_term sigma c).
Proof.
  intro Hp. unfold instantiate3. rewrite subst_comp.
  eapply subst_ext_scoped with (n := 3); [|exact Hp].
  intros [|[|[|x]]] Hx; try reflexivity; lia.
Qed.

(** A domain template has only its distinguished free variable.  An outer
    substitution lifted under the interpreted quantifier fixes that slot. *)
Lemma domain_up_subst I sigma : interpretation_scopedb I = true ->
  subst (up_subst sigma) (interp_domain I) = interp_domain I.
Proof.
  intro HI. apply interpretation_scopes in HI.
  transitivity (subst Var (interp_domain I)); [|apply subst_id].
  eapply subst_ext_scoped with (n := 1); [|tauto].
  intros [|x] Hx; [reflexivity|lia].
Qed.

Theorem translate_subst I sigma p : interpretation_scopedb I = true ->
  translate I (subst sigma p) = subst sigma (translate I p).
Proof.
  intro HI. revert sigma.
  induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intro sigma; cbn [translate subst].
  - reflexivity.
  - symmetry. apply subst_instantiate1. apply interpretation_scopes in HI. tauto.
  - symmetry. apply subst_instantiate2. now apply binary_template_scoped.
  - symmetry. apply subst_instantiate3. now apply ternary_template_scoped.
  - now rewrite IHp, IHq.
  - now rewrite IHp.
  - now rewrite IHp, domain_up_subst.
Qed.

Theorem translate_ren I rho p : interpretation_scopedb I = true ->
  translate I (ren rho p) = ren rho (translate I p).
Proof.
  intro HI. rewrite !ren_as_subst. now apply translate_subst.
Qed.

Theorem translate_subst0 I t p : interpretation_scopedb I = true ->
  translate I (subst0 t p) = subst0 t (translate I p).
Proof. unfold subst0. apply translate_subst. Qed.

Lemma scoped_instantiate1 n p a :
  scoped 1 p = true -> scoped_term n a = true ->
  scoped n (instantiate1 p a) = true.
Proof.
  intros Hp Ha. unfold instantiate1.
  eapply scoped_subst with (n := 1); [|exact Hp].
  intros [|x] Hx; [exact Ha|lia].
Qed.
Lemma scoped_instantiate2 n p a b :
  scoped 2 p = true -> scoped_term n a = true -> scoped_term n b = true ->
  scoped n (instantiate2 p a b) = true.
Proof.
  intros Hp Ha Hb. unfold instantiate2.
  eapply scoped_subst with (n := 2); [|exact Hp].
  intros [|[|x]] Hx; [exact Ha|exact Hb|lia].
Qed.
Lemma scoped_instantiate3 n p a b c :
  scoped 3 p = true -> scoped_term n a = true -> scoped_term n b = true ->
  scoped_term n c = true -> scoped n (instantiate3 p a b c) = true.
Proof.
  intros Hp Ha Hb Hc. unfold instantiate3.
  eapply scoped_subst with (n := 3); [|exact Hp].
  intros [|[|[|x]]] Hx; [exact Ha|exact Hb|exact Hc|lia].
Qed.

Theorem translate_scoped I n p : interpretation_scopedb I = true ->
  scoped n p = true -> scoped n (translate I p) = true.
Proof.
  intro HI. revert n.
  induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros n Hp; cbn [translate scoped] in *.
  - exact Hp.
  - eapply scoped_instantiate1; [|exact Hp]. apply interpretation_scopes in HI. tauto.
  - apply andb_true_iff in Hp as [Ha Hb].
    eapply scoped_instantiate2; eauto using binary_template_scoped.
  - apply andb_true_iff in Hp as [Hab Hc].
    apply andb_true_iff in Hab as [Ha Hb].
    eapply scoped_instantiate3; eauto using ternary_template_scoped.
  - apply andb_true_iff in Hp as [Hp Hq]. apply andb_true_iff. split; auto.
  - now apply IHp.
  - apply andb_true_iff. split; [|now apply IHp].
    eapply scoped_mono with (n := 1); [lia|]. apply interpretation_scopes in HI. tauto.
Qed.

Theorem translate_closed I p : interpretation_scopedb I = true ->
  closed p = true -> closed (translate I p) = true.
Proof. apply translate_scoped. Qed.

Lemma predicate_term_is_variable t : term_wf TPred t = true ->
  exists x, t = Var x.
Proof. destruct t; cbn; intro H; try discriminate. now exists n. Qed.

Lemma predicate_term_language T t : term_wf TPred t = true -> term_wf T t = true.
Proof. destruct t; cbn; intro H; try discriminate; reflexivity. Qed.

Lemma language_instantiate1 T p a : formula_wf T p = true -> term_wf T a = true ->
  formula_wf T (instantiate1 p a) = true.
Proof.
  intros Hp Ha. unfold instantiate1. apply formula_wf_subst; [|exact Hp].
  intros [|x]; [exact Ha|reflexivity].
Qed.
Lemma language_instantiate2 T p a b :
  formula_wf T p = true -> term_wf T a = true -> term_wf T b = true ->
  formula_wf T (instantiate2 p a b) = true.
Proof.
  intros Hp Ha Hb. unfold instantiate2. apply formula_wf_subst; [|exact Hp].
  intros [|[|x]]; [exact Ha|exact Hb|reflexivity].
Qed.
Lemma language_instantiate3 T p a b c :
  formula_wf T p = true -> term_wf T a = true -> term_wf T b = true ->
  term_wf T c = true -> formula_wf T (instantiate3 p a b c) = true.
Proof.
  intros Hp Ha Hb Hc. unfold instantiate3. apply formula_wf_subst; [|exact Hp].
  intros [|[|[|x]]]; [exact Ha|exact Hb|exact Hc|reflexivity].
Qed.

Theorem translate_language I p : interpretation_languageb I = true ->
  formula_wf TPred p = true -> formula_wf TH (translate I p) = true.
Proof.
  intro HI.
  induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intro Hp; cbn [translate formula_wf] in *.
  - apply andb_true_iff in Hp as [Ha Hb]. apply andb_true_iff.
    split; now apply predicate_term_language.
  - apply andb_true_iff in Hp as [Hr Ha]. eapply language_instantiate1.
    + apply interpretation_languages in HI. tauto.
    + now apply predicate_term_language.
  - apply andb_true_iff in Hp as [Hra Hb]. apply andb_true_iff in Hra as [Hr Ha].
    eapply language_instantiate2; eauto using binary_template_language, predicate_term_language.
  - apply andb_true_iff in Hp as [Hrab Hc]. apply andb_true_iff in Hrab as [Hra Hb].
    apply andb_true_iff in Hra as [Hr Ha].
    eapply language_instantiate3; eauto using ternary_template_language, predicate_term_language.
  - apply andb_true_iff in Hp as [Hp Hq]. apply andb_true_iff. split; auto.
  - now apply IHp.
  - apply andb_true_iff. split; [|now apply IHp]. apply interpretation_languages in HI. tauto.
Qed.

(** Public computational entry points.  Template validation and the source
    language guard are checked before the translated syntax is returned. *)
Definition translate_checked (I : relational_interpretation) (p : formula)
  : option formula :=
  if interpretation_validb I && formula_wf TPred p then Some (translate I p) else None.

Definition translate_sentence_checked (I : relational_interpretation) (p : formula)
  : option formula :=
  if closed p then translate_checked I p else None.

Theorem translate_checked_sound I p q : translate_checked I p = Some q ->
  interpretation_validb I = true /\ formula_wf TPred p = true /\
  q = translate I p /\ formula_wf TH q = true.
Proof.
  unfold translate_checked. destruct (interpretation_validb I && formula_wf TPred p)
    eqn:Hcheck; [|discriminate]. intro Hq. inversion Hq; subst q.
  apply andb_true_iff in Hcheck as [HI Hp].
  split; [exact HI|]. split; [exact Hp|]. split; [reflexivity|].
  apply andb_true_iff in HI as [Hs Hl]. now apply translate_language.
Qed.

Theorem translate_checked_complete I p : interpretation_validb I = true ->
  formula_wf TPred p = true -> translate_checked I p = Some (translate I p).
Proof. intros HI Hp. unfold translate_checked. now rewrite HI, Hp. Qed.

Theorem translate_checked_rejects_foreign I p : formula_wf TPred p = false ->
  translate_checked I p = None.
Proof. intro Hp. unfold translate_checked. rewrite Hp, andb_false_r. reflexivity. Qed.

Theorem translate_sentence_checked_sound I p q :
  translate_sentence_checked I p = Some q ->
  formula_wf TPred p = true /\ closed p = true /\
  formula_wf TH q = true /\ closed q = true /\ q = translate I p.
Proof.
  unfold translate_sentence_checked. destruct (closed p) eqn:Hclosed; [|discriminate].
  intro H. apply translate_checked_sound in H as [HI [Hp [Hq Hlang]]].
  subst q. repeat split; try assumption.
  apply translate_closed; [|exact Hclosed]. now apply andb_true_iff in HI as [HI _].
Qed.

Theorem translate_sentence_checked_complete I p : interpretation_validb I = true ->
  formula_wf TPred p = true -> closed p = true ->
  translate_sentence_checked I p = Some (translate I p).
Proof.
  intros HI Hp Hclosed. unfold translate_sentence_checked.
  rewrite Hclosed. now apply translate_checked_complete.
Qed.
