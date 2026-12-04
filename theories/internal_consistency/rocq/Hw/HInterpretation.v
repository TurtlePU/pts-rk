(** Concrete first-order H formulas for the domain of ordinal arithmetic.

    These definitions follow Pakhomov, arXiv:1907.00877v2, Sections 2.2 and 5:
    transitive sets; transitive sets of transitive sets (ordinals); natural
    ordinals; and the finite membership margins V^{-n}.

    This module defines syntax and proves its scope and H-language bounds.
    It does not assert existence/uniqueness or totality of arithmetic in H.
    In particular, the partial exponentiation/addition/multiplication graph
    formulas are explicit inputs, with no default arithmetic interpretation.
    The convention for every graph is input arguments first, output last. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories RelationalInterpretation.
Set Implicit Arguments.

(** Each unary template has the distinguished free variable at slot 0. *)
Definition h_transitive_template : formula :=
  All (Imp (mem (Var 0) (Var 1)) (subset (Var 0) (Var 1))).

Definition h_ordinal_template : formula :=
  And h_transitive_template
    (All (Imp (mem (Var 0) (Var 1)) h_transitive_template)).

Definition h_successor_ordinal_template : formula :=
  Ex (And h_ordinal_template (successor (Var 0) (Var 1))).

(** Nat(x): x is an ordinal and each ordinal y <= x is either zero or a
    successor ordinal.  The explicit ordinal conjunct makes the intended
    domain restriction independent of informal Greek-variable conventions. *)
Definition h_nat_template : formula :=
  And h_ordinal_template
    (All (Imp (Or (mem (Var 0) (Var 1)) (Eq (Var 0) (Var 1)))
      (Or h_successor_ordinal_template (empty (Var 0))))).

(** D_0(x) is true.  D_{n+1}(x) says that x belongs to some y satisfying
    D_n(y).  The previous x is shifted to slot 1 under the existential. *)
Fixpoint h_rank_margin_template (n : nat) : formula :=
  match n with
  | 0 => Eq (Var 0) (Var 0)
  | S k => Ex (And (mem (Var 1) (Var 0)) (h_rank_margin_template k))
  end.

Definition h_nat_minus_template (n : nat) : formula :=
  And h_nat_template (h_rank_margin_template n).

Definition h_zero_template : formula := empty (Var 0).
Definition h_order_template : formula := Or (mem (Var 0) (Var 1)) (Eq (Var 0) (Var 1)).
Definition h_succ_template : formula := successor (Var 0) (Var 1).

Theorem h_transitive_template_scoped : scoped 1 h_transitive_template = true.
Proof. reflexivity. Qed.
Theorem h_ordinal_template_scoped : scoped 1 h_ordinal_template = true.
Proof. reflexivity. Qed.
Theorem h_successor_ordinal_template_scoped : scoped 1 h_successor_ordinal_template = true.
Proof. reflexivity. Qed.
Theorem h_nat_template_scoped : scoped 1 h_nat_template = true.
Proof. reflexivity. Qed.

Theorem h_transitive_template_language : formula_wf TH h_transitive_template = true.
Proof. reflexivity. Qed.
Theorem h_ordinal_template_language : formula_wf TH h_ordinal_template = true.
Proof. reflexivity. Qed.
Theorem h_successor_ordinal_template_language : formula_wf TH h_successor_ordinal_template = true.
Proof. reflexivity. Qed.
Theorem h_nat_template_language : formula_wf TH h_nat_template = true.
Proof. reflexivity. Qed.

Theorem h_rank_margin_template_scoped n : scoped 1 (h_rank_margin_template n) = true.
Proof.
  induction n; [reflexivity|].
  change (scoped 2 (h_rank_margin_template n) = true).
  eapply scoped_mono with (n := 1); [lia|exact IHn].
Qed.

Theorem h_rank_margin_template_language n : formula_wf TH (h_rank_margin_template n) = true.
Proof.
  induction n; cbn [h_rank_margin_template Ex And mem formula_wf term_wf rel2_ok];
    [reflexivity|now rewrite IHn].
Qed.

Theorem h_nat_minus_template_scoped n : scoped 1 (h_nat_minus_template n) = true.
Proof.
  unfold h_nat_minus_template. cbn [And scoped].
  now rewrite h_nat_template_scoped, h_rank_margin_template_scoped.
Qed.

Theorem h_nat_minus_template_language n : formula_wf TH (h_nat_minus_template n) = true.
Proof.
  unfold h_nat_minus_template. cbn [And formula_wf].
  now rewrite h_nat_template_language, h_rank_margin_template_language.
Qed.

Theorem h_elementary_templates_scoped :
  scoped 1 h_zero_template = true /\ scoped 2 h_order_template = true /\
  scoped 2 h_succ_template = true.
Proof. repeat split; reflexivity. Qed.

Theorem h_elementary_templates_language :
  formula_wf TH h_zero_template = true /\ formula_wf TH h_order_template = true /\
  formula_wf TH h_succ_template = true.
Proof. repeat split; reflexivity. Qed.

Definition h_nat_interpretation (n : nat) (exp_graph add_graph mul_graph : formula)
  : relational_interpretation :=
  {| interp_domain := h_nat_minus_template n;
     interp_zero := h_zero_template;
     interp_order := h_order_template;
     interp_succ := h_succ_template;
     interp_exp := exp_graph;
     interp_add := add_graph;
     interp_mul := mul_graph |}.

Theorem h_nat_interpretation_scoped n exp_graph add_graph mul_graph :
  scoped 2 exp_graph = true -> scoped 3 add_graph = true -> scoped 3 mul_graph = true ->
  interpretation_scopedb (h_nat_interpretation n exp_graph add_graph mul_graph) = true.
Proof.
  intros He Ha Hm. unfold interpretation_scopedb, h_nat_interpretation.
  cbn [interp_domain interp_zero interp_order interp_succ interp_exp interp_add interp_mul].
  rewrite h_nat_minus_template_scoped, He, Ha, Hm. reflexivity.
Qed.

Theorem h_nat_interpretation_language n exp_graph add_graph mul_graph :
  formula_wf TH exp_graph = true -> formula_wf TH add_graph = true ->
  formula_wf TH mul_graph = true ->
  interpretation_languageb (h_nat_interpretation n exp_graph add_graph mul_graph) = true.
Proof.
  intros He Ha Hm. unfold interpretation_languageb, h_nat_interpretation.
  cbn [interp_domain interp_zero interp_order interp_succ interp_exp interp_add interp_mul].
  rewrite h_nat_minus_template_language, He, Ha, Hm. reflexivity.
Qed.

Theorem h_nat_interpretation_valid n exp_graph add_graph mul_graph :
  scoped 2 exp_graph = true -> scoped 3 add_graph = true -> scoped 3 mul_graph = true ->
  formula_wf TH exp_graph = true -> formula_wf TH add_graph = true ->
  formula_wf TH mul_graph = true ->
  interpretation_validb (h_nat_interpretation n exp_graph add_graph mul_graph) = true.
Proof.
  intros Hse Hsa Hsm Hle Hla Hlm. unfold interpretation_validb.
  apply andb_true_iff. split;
    [now apply h_nat_interpretation_scoped|now apply h_nat_interpretation_language].
Qed.

(** The atomic meanings below hold for every choice of the three outstanding
    arithmetic graphs.  In particular zero and successor are partial
    relational definitions, not new constants or total H function symbols. *)
Theorem h_translate_zero n exp_graph add_graph mul_graph a :
  translate (h_nat_interpretation n exp_graph add_graph mul_graph) (Rel1 0 a) = empty a.
Proof.
  cbn [translate h_nat_interpretation interp_zero instantiate1 h_zero_template
    empty mem subst up_subst slots1 ren_term]. reflexivity.
Qed.

Theorem h_translate_order n exp_graph add_graph mul_graph a b :
  translate (h_nat_interpretation n exp_graph add_graph mul_graph) (Rel2 0 a b) =
  Or (mem a b) (Eq a b).
Proof. reflexivity. Qed.

Theorem h_translate_succ n exp_graph add_graph mul_graph a b :
  translate (h_nat_interpretation n exp_graph add_graph mul_graph) (Rel2 1 a b) =
  successor a b.
Proof.
  cbn [translate h_nat_interpretation binary_template interp_succ instantiate2
    h_succ_template successor Iff And Or mem subst up_subst slots2 ren_term]. reflexivity.
Qed.

Theorem h_translate_all n exp_graph add_graph mul_graph p :
  translate (h_nat_interpretation n exp_graph add_graph mul_graph) (All p) =
  All (Imp (h_nat_minus_template n)
    (translate (h_nat_interpretation n exp_graph add_graph mul_graph) p)).
Proof. reflexivity. Qed.

(** A usable, explicitly restricted interpretation of the already defined
    atoms.  The guard excludes exponentiation, addition, and multiplication
    before any translation is returned.  Thus no choices of missing graph
    definitions are needed to translate this fragment. *)
Fixpoint h_basic_atomsb (p : formula) : bool :=
  match p with
  | Eq _ _ | Rel1 _ _ => true
  | Rel2 r _ _ => r <? 2
  | Rel3 _ _ _ _ => false
  | Imp p q => h_basic_atomsb p && h_basic_atomsb q
  | Not p | All p => h_basic_atomsb p
  end.

Definition h_basic_languageb (p : formula) : bool :=
  formula_wf TPred p && h_basic_atomsb p.

(** The record is total, but these slots are unreachable for the accepted
    fragment.  The independence theorem below certifies that the result
    does not depend on their contents.  This is not an arithmetic graph. *)
Local Definition h_basic_missing_graph : formula := Not (All (Eq (Var 0) (Var 0))).

Definition h_basic_interpretation (n : nat) : relational_interpretation :=
  h_nat_interpretation n h_basic_missing_graph h_basic_missing_graph h_basic_missing_graph.

Theorem h_basic_interpretation_valid n : interpretation_validb (h_basic_interpretation n) = true.
Proof. apply h_nat_interpretation_valid; reflexivity. Qed.

Theorem h_basic_language_source p : h_basic_languageb p = true -> formula_wf TPred p = true.
Proof. unfold h_basic_languageb. now rewrite andb_true_iff; intros [H _]. Qed.

Lemma h_basic_atoms_graph_independent n exp_graph add_graph mul_graph p :
  h_basic_atomsb p = true ->
  translate (h_nat_interpretation n exp_graph add_graph mul_graph) p =
  translate (h_basic_interpretation n) p.
Proof.
  induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intro Hp; cbn [h_basic_atomsb translate] in *.
  - reflexivity.
  - reflexivity.
  - destruct r as [|[|r]]; [reflexivity|reflexivity|discriminate].
  - discriminate.
  - apply andb_true_iff in Hp as [Hp Hq]. now rewrite IHp, IHq.
  - now rewrite IHp.
  - now rewrite IHp.
Qed.

Theorem h_basic_translation_graph_independent n exp_graph add_graph mul_graph p :
  h_basic_languageb p = true ->
  translate (h_nat_interpretation n exp_graph add_graph mul_graph) p =
  translate (h_basic_interpretation n) p.
Proof.
  unfold h_basic_languageb. rewrite andb_true_iff. intros [_ Hp].
  now apply h_basic_atoms_graph_independent.
Qed.

Definition h_basic_translate_checked (n : nat) (p : formula) : option formula :=
  if h_basic_languageb p then Some (translate (h_basic_interpretation n) p) else None.

Definition h_basic_sentence_translate_checked (n : nat) (p : formula) : option formula :=
  if closed p then h_basic_translate_checked n p else None.

Theorem h_basic_translate_checked_sound n p q : h_basic_translate_checked n p = Some q ->
  h_basic_languageb p = true /\ q = translate (h_basic_interpretation n) p /\
  formula_wf TH q = true.
Proof.
  unfold h_basic_translate_checked. destruct (h_basic_languageb p) eqn:Hp; [|discriminate].
  intro Hq. inversion Hq; subst q. split; [reflexivity|]. split; [reflexivity|].
  apply translate_language.
  - pose proof (h_basic_interpretation_valid n) as HI.
    now apply andb_true_iff in HI as [_ HI].
  - now apply h_basic_language_source.
Qed.

Theorem h_basic_translate_checked_complete n p : h_basic_languageb p = true ->
  h_basic_translate_checked n p = Some (translate (h_basic_interpretation n) p).
Proof. intro Hp. unfold h_basic_translate_checked. now rewrite Hp. Qed.

Theorem h_basic_translate_checked_rejects n p : h_basic_languageb p = false ->
  h_basic_translate_checked n p = None.
Proof. intro Hp. unfold h_basic_translate_checked. now rewrite Hp. Qed.

Theorem h_basic_translate_checked_scoped n k p q :
  h_basic_translate_checked n p = Some q -> scoped k p = true -> scoped k q = true.
Proof.
  intros Hcheck Hp. apply h_basic_translate_checked_sound in Hcheck as [_ [Hq _]].
  subst q. apply translate_scoped; [|exact Hp].
  pose proof (h_basic_interpretation_valid n) as HI.
  now apply andb_true_iff in HI as [HI _].
Qed.

Theorem h_basic_sentence_translate_checked_sound n p q :
  h_basic_sentence_translate_checked n p = Some q ->
  h_basic_languageb p = true /\ closed p = true /\ formula_wf TH q = true /\
  closed q = true /\ q = translate (h_basic_interpretation n) p.
Proof.
  unfold h_basic_sentence_translate_checked. destruct (closed p) eqn:Hclosed; [|discriminate].
  intro Hcheck. pose proof (@h_basic_translate_checked_sound n p q Hcheck) as [Hp [Hq Hlang]].
  repeat split; try assumption.
  eapply h_basic_translate_checked_scoped; eauto.
Qed.
