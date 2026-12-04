(** First-order set graphs for the bounded ordinal-addition construction.

    These are H formulas, not added function symbols or object axioms.
    Pair/triple witnesses are ordinary quantified sets.  The bounded local
    addition specification has an explicit set-sized graph and ordinal
    cutoff.  Its existential window has four ranks of room; the interior
    graph existentially chooses such a cutoff.  Neither graph is installed
    as the full NAT addition relation: object-H existence, uniqueness, and
    treatment of the remaining top ordinals are separate obligations.

    Computational template instantiation and all binding/signature laws are
    proved below.  Arguments are input-first/output-last, except that graph
    parameters (cutoff and relation-set) precede the arithmetic arguments. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation.
Import ListNotations.
Set Implicit Arguments.

(** Finite simultaneous substitutions. The default is never used within
    the scope of a correctly aritied template. *)
Fixpoint h_slots (args : list term) (x : nat) : term :=
  match args, x with
  | [], _ => Var 0
  | a :: _, 0 => a
  | _ :: rest, S y => h_slots rest y
  end.

Definition h_instance (template : formula) (args : list term) : formula :=
  subst (h_slots args) template.

Lemma h_slots_subst sigma args x : x < length args ->
  subst_term sigma (h_slots args x) =
  h_slots (map (subst_term sigma) args) x.
Proof.
  revert x. induction args as [|a rest IH]; intros [|x] H; cbn in *;
    try lia; try reflexivity. apply IH. lia.
Qed.

Lemma h_slots_ren rho args x : x < length args ->
  ren_term rho (h_slots args x) = h_slots (map (ren_term rho) args) x.
Proof.
  revert x. induction args as [|a rest IH]; intros [|x] H; cbn in *;
    try lia; try reflexivity. apply IH. lia.
Qed.

Theorem h_instance_subst sigma template args :
  scoped (length args) template = true ->
  subst sigma (h_instance template args) =
  h_instance template (map (subst_term sigma) args).
Proof.
  intro H. unfold h_instance. rewrite subst_comp.
  eapply subst_ext_scoped with (n := length args);
    [intros x Hx; now apply h_slots_subst|exact H].
Qed.

Theorem h_instance_ren rho template args :
  scoped (length args) template = true ->
  ren rho (h_instance template args) =
  h_instance template (map (ren_term rho) args).
Proof.
  intro H. unfold h_instance. rewrite ren_subst.
  eapply subst_ext_scoped with (n := length args);
    [intros x Hx; now apply h_slots_ren|exact H].
Qed.

Lemma h_slots_scoped n args x :
  Forall (fun t => scoped_term n t = true) args -> x < length args ->
  scoped_term n (h_slots args x) = true.
Proof.
  intros H. revert x. induction H; intros [|k] Hx; cbn in *;
    try lia; try assumption. apply IHForall. lia.
Qed.

Theorem h_instance_scoped n template args :
  scoped (length args) template = true ->
  Forall (fun t => scoped_term n t = true) args ->
  scoped n (h_instance template args) = true.
Proof.
  intros Ht Ha. unfold h_instance. eapply scoped_subst; [|exact Ht].
  intros x Hx. eapply h_slots_scoped; eauto.
Qed.

Lemma h_slots_language T args x :
  Forall (fun t => term_wf T t = true) args -> term_wf T (h_slots args x) = true.
Proof.
  intros H. revert x. induction H; intros [|k]; cbn; auto.
Qed.

Theorem h_instance_language T template args :
  formula_wf T template = true ->
  Forall (fun t => term_wf T t = true) args ->
  formula_wf T (h_instance template args) = true.
Proof.
  intros Ht Ha. unfold h_instance. apply formula_wf_subst; [|exact Ht].
  intro x. now apply h_slots_language.
Qed.

(** p = P(a): slots a=0, p=1. Existence is not asserted. *)
Definition h_pow_template : formula :=
  All (Iff (mem (Var 0) (Var 2)) (subset (Var 0) (Var 1))).
Definition h_pow_formula a p := h_instance h_pow_template [a; p].

(** u = union(a): slots a=0, u=1. *)
Definition h_union_template : formula :=
  All (Iff (mem (Var 0) (Var 2))
    (Ex (And (mem (Var 0) (Var 2)) (mem (Var 1) (Var 0))))).
Definition h_union_formula a u := h_instance h_union_template [a; u].

(** p = {a,b}: slots a=0, b=1, p=2. *)
Definition h_pair_template : formula :=
  All (Iff (mem (Var 0) (Var 3))
    (Or (Eq (Var 0) (Var 1)) (Eq (Var 0) (Var 2)))).
Definition h_pair_formula a b p := h_instance h_pair_template [a; b; p].

(** p = {{a},{a,b}}. The two witnesses are s then t; conjunction is
    explicitly left-associated to match the reviewed shallow H interface. *)
Definition h_opair_template : formula :=
  Ex (Ex (And
    (And (h_pair_formula (Var 2) (Var 2) (Var 1))
         (h_pair_formula (Var 2) (Var 3) (Var 0)))
    (h_pair_formula (Var 1) (Var 0) (Var 4)))).
Definition h_opair_formula a b p := h_instance h_opair_template [a; b; p].

(** t = <<a,b>,c>: four slots a,b,c,t. This coding requires four
    powerset levels over a transitive ordinal cutoff containing a,b,c. *)
Definition h_triple_template : formula :=
  Ex (And (h_opair_formula (Var 1) (Var 2) (Var 0))
          (h_opair_formula (Var 0) (Var 3) (Var 4))).
Definition h_triple_formula a b c t := h_instance h_triple_template [a; b; c; t].

(** R_f(a,b,c): the coded triple is a member of relation-set f.
    Slots f=0, a=1, b=2, c=3. *)
Definition h_relation_template : formula :=
  Ex (And (mem (Var 0) (Var 1))
    (h_triple_formula (Var 2) (Var 3) (Var 4) (Var 0))).
Definition h_relation_formula f a b c := h_instance h_relation_template [f; a; b; c].

(** Every member of f is an encoded triple of elements of delta. *)
Definition h_graph_no_junk_template : formula :=
  All (Imp (mem (Var 0) (Var 2))
    (Ex (And (mem (Var 0) (Var 2))
      (Ex (And (mem (Var 0) (Var 3))
        (Ex (And (mem (Var 0) (Var 4))
          (h_triple_formula (Var 2) (Var 1) (Var 0) (Var 3))))))))).
Definition h_graph_no_junk_formula delta f :=
  h_instance h_graph_no_junk_template [delta; f].

(** A partial function of two arguments; no totality condition. *)
Definition h_graph_functional_template : formula :=
  All (All (All (All (Imp
    (And (h_relation_formula (Var 4) (Var 3) (Var 2) (Var 1))
         (h_relation_formula (Var 4) (Var 3) (Var 2) (Var 0)))
    (Eq (Var 1) (Var 0)))))).
Definition h_graph_functional_formula f := h_instance h_graph_functional_template [f].

(** Explicit construction bound f subset P^4(delta). The four powersets
    are quantified as graph witnesses, never treated as total H terms. *)
Definition h_graph_bound4_template : formula :=
  Ex (Ex (Ex (Ex
    (And (h_pow_formula (Var 4) (Var 3))
      (And (h_pow_formula (Var 3) (Var 2))
        (And (h_pow_formula (Var 2) (Var 1))
          (And (h_pow_formula (Var 1) (Var 0))
            (subset (Var 5) (Var 0))))))))).
Definition h_graph_bound4_formula delta f := h_instance h_graph_bound4_template [delta; f].

(** For every j in b there is an r in delta with R_f(a,j,r).
    Slots delta=0, f=1, a=2, b=3. *)
Definition h_add_predecessors_template : formula :=
  All (Imp (mem (Var 0) (Var 4))
    (Ex (And (mem (Var 0) (Var 2))
      (h_relation_formula (Var 3) (Var 4) (Var 1) (Var 0))))).
Definition h_add_predecessors_formula delta f a b :=
  h_instance h_add_predecessors_template [delta; f; a; b].

(** c is the union of a and the successors of all predecessor values.
    Slots delta=0, f=1, a=2, b=3, c=4. Under x,j,r binders, x is
    slot 2, j slot 1, r slot 0. A successor term is not introduced. *)
Definition h_add_union_template : formula :=
  All (Iff (mem (Var 0) (Var 5))
    (Or (mem (Var 0) (Var 3))
      (Ex (And (mem (Var 0) (Var 5))
        (Ex (And (mem (Var 0) (Var 3))
          (And (h_relation_formula (Var 4) (Var 5) (Var 1) (Var 0))
            (Or (Eq (Var 2) (Var 0)) (mem (Var 2) (Var 0)))))))))).
Definition h_add_union_formula delta f a b c :=
  h_instance h_add_union_template [delta; f; a; b; c].

(** The exact bounded iff. It forces all three coordinates into delta,
    requires every predecessor value, and specifies the union value.
    This is a local recursion specification; no solution is assumed. *)
Definition h_add_recursion_template : formula :=
  All (All (All (Iff
    (h_relation_formula (Var 4) (Var 2) (Var 1) (Var 0))
    (And (mem (Var 2) (Var 3))
      (And (mem (Var 1) (Var 3))
        (And (mem (Var 0) (Var 3))
          (And (h_add_predecessors_formula (Var 3) (Var 4) (Var 2) (Var 1))
               (h_add_union_formula (Var 3) (Var 4) (Var 2) (Var 1) (Var 0))))))))).
Definition h_add_recursion_formula delta f :=
  h_instance h_add_recursion_template [delta; f].

Definition h_add_spec_template : formula :=
  And (instantiate1 h_ordinal_template (Var 0))
    (And (h_graph_no_junk_formula (Var 0) (Var 1))
      (And (h_graph_functional_formula (Var 1))
           (h_add_recursion_formula (Var 0) (Var 1)))).
Definition h_add_spec_formula delta f := h_instance h_add_spec_template [delta; f].

(** A witness window at an ordinal delta in On^{-4}. Parameters are
    delta,a,b,c; the only new outer witness is the set-sized graph f. *)
Definition h_add_window_template : formula :=
  And (instantiate1 h_ordinal_template (Var 0))
    (And (instantiate1 (h_rank_margin_template 4) (Var 0))
      (Ex (And (h_add_spec_formula (Var 1) (Var 0))
        (h_relation_formula (Var 0) (Var 2) (Var 3) (Var 4))))).
Definition h_add_window_formula delta a b c :=
  h_instance h_add_window_template [delta; a; b; c].

(** The union of all rank-controlled windows. This covers the interior
    construction only; it is not the eventual full ordinal addition graph. *)
Definition h_add_interior_template : formula :=
  Ex (h_add_window_formula (Var 0) (Var 1) (Var 2) (Var 3)).
Definition h_add_interior_formula a b c := h_instance h_add_interior_template [a; b; c].

Theorem h_ordinal_graph_template_scopes :
  scoped 2 h_pow_template = true /\ scoped 2 h_union_template = true /\
  scoped 3 h_pair_template = true /\ scoped 3 h_opair_template = true /\
  scoped 4 h_triple_template = true /\ scoped 4 h_relation_template = true /\
  scoped 2 h_graph_no_junk_template = true /\ scoped 1 h_graph_functional_template = true /\
  scoped 2 h_graph_bound4_template = true /\ scoped 4 h_add_predecessors_template = true /\
  scoped 5 h_add_union_template = true /\ scoped 2 h_add_recursion_template = true /\
  scoped 2 h_add_spec_template = true /\ scoped 4 h_add_window_template = true /\
  scoped 3 h_add_interior_template = true.
Proof. repeat split; reflexivity. Qed.

Theorem h_ordinal_graph_template_languages :
  formula_wf TH h_pow_template = true /\ formula_wf TH h_union_template = true /\
  formula_wf TH h_pair_template = true /\ formula_wf TH h_opair_template = true /\
  formula_wf TH h_triple_template = true /\ formula_wf TH h_relation_template = true /\
  formula_wf TH h_graph_no_junk_template = true /\ formula_wf TH h_graph_functional_template = true /\
  formula_wf TH h_graph_bound4_template = true /\ formula_wf TH h_add_predecessors_template = true /\
  formula_wf TH h_add_union_template = true /\ formula_wf TH h_add_recursion_template = true /\
  formula_wf TH h_add_spec_template = true /\ formula_wf TH h_add_window_template = true /\
  formula_wf TH h_add_interior_template = true.
Proof. repeat split; reflexivity. Qed.

(** Public term-parameter constructors: no external variable can be captured
    by any witness or recursion binder inside these templates. *)

Theorem h_pow_scoped n a p :
  scoped_term n a = true -> scoped_term n p = true ->
  scoped n (h_pow_formula a p) = true.
Proof.
  intros. unfold h_pow_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_pow_language a p :
  term_wf TH a = true -> term_wf TH p = true ->
  formula_wf TH (h_pow_formula a p) = true.
Proof.
  intros. unfold h_pow_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_pow_subst sigma a p :
  subst sigma (h_pow_formula a p) =
  h_pow_formula (subst_term sigma a) (subst_term sigma p).
Proof.
  unfold h_pow_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_pow_ren rho a p :
  ren rho (h_pow_formula a p) =
  h_pow_formula (ren_term rho a) (ren_term rho p).
Proof.
  unfold h_pow_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_union_scoped n a u :
  scoped_term n a = true -> scoped_term n u = true ->
  scoped n (h_union_formula a u) = true.
Proof.
  intros. unfold h_union_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_union_language a u :
  term_wf TH a = true -> term_wf TH u = true ->
  formula_wf TH (h_union_formula a u) = true.
Proof.
  intros. unfold h_union_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_union_subst sigma a u :
  subst sigma (h_union_formula a u) =
  h_union_formula (subst_term sigma a) (subst_term sigma u).
Proof.
  unfold h_union_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_union_ren rho a u :
  ren rho (h_union_formula a u) =
  h_union_formula (ren_term rho a) (ren_term rho u).
Proof.
  unfold h_union_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_pair_scoped n a b p :
  scoped_term n a = true -> scoped_term n b = true -> scoped_term n p = true ->
  scoped n (h_pair_formula a b p) = true.
Proof.
  intros. unfold h_pair_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_pair_language a b p :
  term_wf TH a = true -> term_wf TH b = true -> term_wf TH p = true ->
  formula_wf TH (h_pair_formula a b p) = true.
Proof.
  intros. unfold h_pair_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_pair_subst sigma a b p :
  subst sigma (h_pair_formula a b p) =
  h_pair_formula (subst_term sigma a) (subst_term sigma b) (subst_term sigma p).
Proof.
  unfold h_pair_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_pair_ren rho a b p :
  ren rho (h_pair_formula a b p) =
  h_pair_formula (ren_term rho a) (ren_term rho b) (ren_term rho p).
Proof.
  unfold h_pair_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_opair_scoped n a b p :
  scoped_term n a = true -> scoped_term n b = true -> scoped_term n p = true ->
  scoped n (h_opair_formula a b p) = true.
Proof.
  intros. unfold h_opair_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_opair_language a b p :
  term_wf TH a = true -> term_wf TH b = true -> term_wf TH p = true ->
  formula_wf TH (h_opair_formula a b p) = true.
Proof.
  intros. unfold h_opair_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_opair_subst sigma a b p :
  subst sigma (h_opair_formula a b p) =
  h_opair_formula (subst_term sigma a) (subst_term sigma b) (subst_term sigma p).
Proof.
  unfold h_opair_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_opair_ren rho a b p :
  ren rho (h_opair_formula a b p) =
  h_opair_formula (ren_term rho a) (ren_term rho b) (ren_term rho p).
Proof.
  unfold h_opair_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_triple_scoped n a b c t :
  scoped_term n a = true -> scoped_term n b = true -> scoped_term n c = true -> scoped_term n t = true ->
  scoped n (h_triple_formula a b c t) = true.
Proof.
  intros. unfold h_triple_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_triple_language a b c t :
  term_wf TH a = true -> term_wf TH b = true -> term_wf TH c = true -> term_wf TH t = true ->
  formula_wf TH (h_triple_formula a b c t) = true.
Proof.
  intros. unfold h_triple_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_triple_subst sigma a b c t :
  subst sigma (h_triple_formula a b c t) =
  h_triple_formula (subst_term sigma a) (subst_term sigma b) (subst_term sigma c) (subst_term sigma t).
Proof.
  unfold h_triple_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_triple_ren rho a b c t :
  ren rho (h_triple_formula a b c t) =
  h_triple_formula (ren_term rho a) (ren_term rho b) (ren_term rho c) (ren_term rho t).
Proof.
  unfold h_triple_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_relation_scoped n f a b c :
  scoped_term n f = true -> scoped_term n a = true -> scoped_term n b = true -> scoped_term n c = true ->
  scoped n (h_relation_formula f a b c) = true.
Proof.
  intros. unfold h_relation_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_relation_language f a b c :
  term_wf TH f = true -> term_wf TH a = true -> term_wf TH b = true -> term_wf TH c = true ->
  formula_wf TH (h_relation_formula f a b c) = true.
Proof.
  intros. unfold h_relation_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_relation_subst sigma f a b c :
  subst sigma (h_relation_formula f a b c) =
  h_relation_formula (subst_term sigma f) (subst_term sigma a) (subst_term sigma b) (subst_term sigma c).
Proof.
  unfold h_relation_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_relation_ren rho f a b c :
  ren rho (h_relation_formula f a b c) =
  h_relation_formula (ren_term rho f) (ren_term rho a) (ren_term rho b) (ren_term rho c).
Proof.
  unfold h_relation_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_graph_no_junk_scoped n delta f :
  scoped_term n delta = true -> scoped_term n f = true ->
  scoped n (h_graph_no_junk_formula delta f) = true.
Proof.
  intros. unfold h_graph_no_junk_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_graph_no_junk_language delta f :
  term_wf TH delta = true -> term_wf TH f = true ->
  formula_wf TH (h_graph_no_junk_formula delta f) = true.
Proof.
  intros. unfold h_graph_no_junk_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_graph_no_junk_subst sigma delta f :
  subst sigma (h_graph_no_junk_formula delta f) =
  h_graph_no_junk_formula (subst_term sigma delta) (subst_term sigma f).
Proof.
  unfold h_graph_no_junk_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_graph_no_junk_ren rho delta f :
  ren rho (h_graph_no_junk_formula delta f) =
  h_graph_no_junk_formula (ren_term rho delta) (ren_term rho f).
Proof.
  unfold h_graph_no_junk_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_graph_functional_scoped n f :
  scoped_term n f = true ->
  scoped n (h_graph_functional_formula f) = true.
Proof.
  intros. unfold h_graph_functional_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_graph_functional_language f :
  term_wf TH f = true ->
  formula_wf TH (h_graph_functional_formula f) = true.
Proof.
  intros. unfold h_graph_functional_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_graph_functional_subst sigma f :
  subst sigma (h_graph_functional_formula f) =
  h_graph_functional_formula (subst_term sigma f).
Proof.
  unfold h_graph_functional_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_graph_functional_ren rho f :
  ren rho (h_graph_functional_formula f) =
  h_graph_functional_formula (ren_term rho f).
Proof.
  unfold h_graph_functional_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_graph_bound4_scoped n delta f :
  scoped_term n delta = true -> scoped_term n f = true ->
  scoped n (h_graph_bound4_formula delta f) = true.
Proof.
  intros. unfold h_graph_bound4_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_graph_bound4_language delta f :
  term_wf TH delta = true -> term_wf TH f = true ->
  formula_wf TH (h_graph_bound4_formula delta f) = true.
Proof.
  intros. unfold h_graph_bound4_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_graph_bound4_subst sigma delta f :
  subst sigma (h_graph_bound4_formula delta f) =
  h_graph_bound4_formula (subst_term sigma delta) (subst_term sigma f).
Proof.
  unfold h_graph_bound4_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_graph_bound4_ren rho delta f :
  ren rho (h_graph_bound4_formula delta f) =
  h_graph_bound4_formula (ren_term rho delta) (ren_term rho f).
Proof.
  unfold h_graph_bound4_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_add_predecessors_scoped n delta f a b :
  scoped_term n delta = true -> scoped_term n f = true -> scoped_term n a = true -> scoped_term n b = true ->
  scoped n (h_add_predecessors_formula delta f a b) = true.
Proof.
  intros. unfold h_add_predecessors_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_predecessors_language delta f a b :
  term_wf TH delta = true -> term_wf TH f = true -> term_wf TH a = true -> term_wf TH b = true ->
  formula_wf TH (h_add_predecessors_formula delta f a b) = true.
Proof.
  intros. unfold h_add_predecessors_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_predecessors_subst sigma delta f a b :
  subst sigma (h_add_predecessors_formula delta f a b) =
  h_add_predecessors_formula (subst_term sigma delta) (subst_term sigma f) (subst_term sigma a) (subst_term sigma b).
Proof.
  unfold h_add_predecessors_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_add_predecessors_ren rho delta f a b :
  ren rho (h_add_predecessors_formula delta f a b) =
  h_add_predecessors_formula (ren_term rho delta) (ren_term rho f) (ren_term rho a) (ren_term rho b).
Proof.
  unfold h_add_predecessors_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_add_union_scoped n delta f a b c :
  scoped_term n delta = true -> scoped_term n f = true -> scoped_term n a = true -> scoped_term n b = true -> scoped_term n c = true ->
  scoped n (h_add_union_formula delta f a b c) = true.
Proof.
  intros. unfold h_add_union_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_union_language delta f a b c :
  term_wf TH delta = true -> term_wf TH f = true -> term_wf TH a = true -> term_wf TH b = true -> term_wf TH c = true ->
  formula_wf TH (h_add_union_formula delta f a b c) = true.
Proof.
  intros. unfold h_add_union_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_union_subst sigma delta f a b c :
  subst sigma (h_add_union_formula delta f a b c) =
  h_add_union_formula (subst_term sigma delta) (subst_term sigma f) (subst_term sigma a) (subst_term sigma b) (subst_term sigma c).
Proof.
  unfold h_add_union_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_add_union_ren rho delta f a b c :
  ren rho (h_add_union_formula delta f a b c) =
  h_add_union_formula (ren_term rho delta) (ren_term rho f) (ren_term rho a) (ren_term rho b) (ren_term rho c).
Proof.
  unfold h_add_union_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_add_recursion_scoped n delta f :
  scoped_term n delta = true -> scoped_term n f = true ->
  scoped n (h_add_recursion_formula delta f) = true.
Proof.
  intros. unfold h_add_recursion_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_recursion_language delta f :
  term_wf TH delta = true -> term_wf TH f = true ->
  formula_wf TH (h_add_recursion_formula delta f) = true.
Proof.
  intros. unfold h_add_recursion_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_recursion_subst sigma delta f :
  subst sigma (h_add_recursion_formula delta f) =
  h_add_recursion_formula (subst_term sigma delta) (subst_term sigma f).
Proof.
  unfold h_add_recursion_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_add_recursion_ren rho delta f :
  ren rho (h_add_recursion_formula delta f) =
  h_add_recursion_formula (ren_term rho delta) (ren_term rho f).
Proof.
  unfold h_add_recursion_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_add_spec_scoped n delta f :
  scoped_term n delta = true -> scoped_term n f = true ->
  scoped n (h_add_spec_formula delta f) = true.
Proof.
  intros. unfold h_add_spec_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_spec_language delta f :
  term_wf TH delta = true -> term_wf TH f = true ->
  formula_wf TH (h_add_spec_formula delta f) = true.
Proof.
  intros. unfold h_add_spec_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_spec_subst sigma delta f :
  subst sigma (h_add_spec_formula delta f) =
  h_add_spec_formula (subst_term sigma delta) (subst_term sigma f).
Proof.
  unfold h_add_spec_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_add_spec_ren rho delta f :
  ren rho (h_add_spec_formula delta f) =
  h_add_spec_formula (ren_term rho delta) (ren_term rho f).
Proof.
  unfold h_add_spec_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_add_window_scoped n delta a b c :
  scoped_term n delta = true -> scoped_term n a = true -> scoped_term n b = true -> scoped_term n c = true ->
  scoped n (h_add_window_formula delta a b c) = true.
Proof.
  intros. unfold h_add_window_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_window_language delta a b c :
  term_wf TH delta = true -> term_wf TH a = true -> term_wf TH b = true -> term_wf TH c = true ->
  formula_wf TH (h_add_window_formula delta a b c) = true.
Proof.
  intros. unfold h_add_window_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_window_subst sigma delta a b c :
  subst sigma (h_add_window_formula delta a b c) =
  h_add_window_formula (subst_term sigma delta) (subst_term sigma a) (subst_term sigma b) (subst_term sigma c).
Proof.
  unfold h_add_window_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_add_window_ren rho delta a b c :
  ren rho (h_add_window_formula delta a b c) =
  h_add_window_formula (ren_term rho delta) (ren_term rho a) (ren_term rho b) (ren_term rho c).
Proof.
  unfold h_add_window_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Theorem h_add_interior_scoped n a b c :
  scoped_term n a = true -> scoped_term n b = true -> scoped_term n c = true ->
  scoped n (h_add_interior_formula a b c) = true.
Proof.
  intros. unfold h_add_interior_formula. apply h_instance_scoped;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_interior_language a b c :
  term_wf TH a = true -> term_wf TH b = true -> term_wf TH c = true ->
  formula_wf TH (h_add_interior_formula a b c) = true.
Proof.
  intros. unfold h_add_interior_formula. apply h_instance_language;
    [reflexivity|repeat constructor; assumption].
Qed.

Theorem h_add_interior_subst sigma a b c :
  subst sigma (h_add_interior_formula a b c) =
  h_add_interior_formula (subst_term sigma a) (subst_term sigma b) (subst_term sigma c).
Proof.
  unfold h_add_interior_formula. rewrite h_instance_subst by reflexivity. reflexivity.
Qed.

Theorem h_add_interior_ren rho a b c :
  ren rho (h_add_interior_formula a b c) =
  h_add_interior_formula (ren_term rho a) (ren_term rho b) (ren_term rho c).
Proof.
  unfold h_add_interior_formula. rewrite h_instance_ren by reflexivity. reflexivity.
Qed.

Print Assumptions h_instance_subst.
Print Assumptions h_instance_ren.
Print Assumptions h_instance_scoped.
Print Assumptions h_instance_language.
Print Assumptions h_ordinal_graph_template_scopes.
Print Assumptions h_ordinal_graph_template_languages.
Print Assumptions h_opair_subst.
Print Assumptions h_triple_subst.
Print Assumptions h_relation_subst.
Print Assumptions h_graph_bound4_subst.
Print Assumptions h_add_recursion_subst.
Print Assumptions h_add_spec_subst.
Print Assumptions h_add_window_subst.
Print Assumptions h_add_interior_subst.
Print Assumptions h_add_window_scoped.
Print Assumptions h_add_interior_language.

