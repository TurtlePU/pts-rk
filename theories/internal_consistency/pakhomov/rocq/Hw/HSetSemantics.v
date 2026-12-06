(** Uniform semantics for the actual H graph formulas.

    A structure is an arbitrary inhabited carrier with membership and V.
    No H axiom is asserted by the structure record. Renaming, substitution,
    and valuation laws are constructive. Adequacy for the project's encoded
    classical connectives (especially Ex = not forall not) has an explicit
    [h_classical] argument. This is a quantified theorem premise, never an
    imported or globally declared classical axiom. These results identify
    formula meanings; they do not construct an addition graph inside H. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation HOrdinalGraphs.
Import ListNotations.
Unset Implicit Arguments.

Record h_set_structure : Type := {
  h_carrier : Type;
  h_membership : h_carrier -> h_carrier -> Prop;
  h_hierarchy : h_carrier -> h_carrier;
  h_default : h_carrier
}.
Arguments h_membership _ _ _ : clear implicits.
Arguments h_hierarchy _ _ : clear implicits.
Arguments h_default _ : clear implicits.

Definition h_valuation (M : h_set_structure) := nat -> h_carrier M.
Definition h_extend (M : h_set_structure) (x : h_carrier M)
    (rho : h_valuation M) : h_valuation M :=
  fun k => match k with 0 => x | S j => rho j end.
Arguments h_extend _ _ _ _ : clear implicits.

Fixpoint h_term_denote (M : h_set_structure) (rho : h_valuation M) (t : term)
    : h_carrier M :=
  match t with
  | Var k => rho k
  | Fn0 _ => h_default M
  | Fn1 f a => match f with 0 => h_hierarchy M (h_term_denote M rho a)
                           | _ => h_default M end
  | Fn2 _ _ _ => h_default M
  end.
Arguments h_term_denote M rho t : clear implicits.

(** Foreign symbols have fixed defaults. H-language theorems ensure that
    all graph templates under consideration use the intended signature. *)
Fixpoint h_formula_denote (M : h_set_structure) (rho : h_valuation M) (p : formula)
    : Prop :=
  match p with
  | Eq a b => h_term_denote M rho a = h_term_denote M rho b
  | Rel1 _ _ => False
  | Rel2 r a b => if Nat.eqb r 0 then
      h_membership M (h_term_denote M rho a) (h_term_denote M rho b) else False
  | Rel3 _ _ _ _ => False
  | Imp p q => h_formula_denote M rho p -> h_formula_denote M rho q
  | Not p => ~ h_formula_denote M rho p
  | All p => forall x, h_formula_denote M (h_extend M x rho) p
  end.
Arguments h_formula_denote M rho p : clear implicits.

Theorem h_term_denote_ext M rho tau t :
  (forall x, rho x = tau x) -> h_term_denote M rho t = h_term_denote M tau t.
Proof. intro H. induction t; cbn; try congruence. destruct n; cbn; congruence. Qed.

Theorem h_term_denote_ren M rho f t :
  h_term_denote M rho (ren_term f t) = h_term_denote M (fun x => rho (f x)) t.
Proof. induction t; cbn; try congruence. destruct n; cbn; congruence. Qed.

Theorem h_term_denote_lift M rho x t :
  h_term_denote M (h_extend M x rho) (ren_term S t) = h_term_denote M rho t.
Proof. rewrite h_term_denote_ren. reflexivity. Qed.

Theorem h_term_denote_subst M rho sigma t :
  h_term_denote M rho (subst_term sigma t) =
  h_term_denote M (fun x => h_term_denote M rho (sigma x)) t.
Proof. induction t; cbn; try congruence. destruct n; cbn; congruence. Qed.

Theorem h_formula_denote_ext M rho tau p :
  (forall x, rho x = tau x) ->
  (h_formula_denote M rho p <-> h_formula_denote M tau p).
Proof.
  revert rho tau. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho tau H; cbn; try tauto.
  - now rewrite (@h_term_denote_ext M rho tau a H), (@h_term_denote_ext M rho tau b H).
  - destruct (Nat.eqb r 0); [|tauto].
    now rewrite (@h_term_denote_ext M rho tau a H), (@h_term_denote_ext M rho tau b H).
  - rewrite (IHp rho tau H), (IHq rho tau H). tauto.
  - rewrite (IHp rho tau H). tauto.
  - assert (He : forall x k, h_extend M x rho k = h_extend M x tau k).
    { intros x [|k]; cbn; auto. }
    split; intros Hp x; specialize (Hp x).
    + apply (proj1 (IHp (h_extend M x rho) (h_extend M x tau) (He x))). exact Hp.
    + apply (proj2 (IHp (h_extend M x rho) (h_extend M x tau) (He x))). exact Hp.
Qed.

Theorem h_formula_denote_ren M rho f p :
  h_formula_denote M rho (ren f p) <-> h_formula_denote M (fun x => rho (f x)) p.
Proof.
  revert rho f. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho f; cbn; try tauto.
  - now rewrite !h_term_denote_ren.
  - destruct (Nat.eqb r 0); [now rewrite !h_term_denote_ren|tauto].
  - rewrite IHp, IHq. tauto.
  - rewrite IHp. tauto.
  - assert (He : forall x k, h_extend M x rho (up_ren f k) =
        h_extend M x (fun j => rho (f j)) k).
    { intros x [|k]; reflexivity. }
    split; intros Hp x; specialize (Hp x).
    + apply IHp in Hp. apply (proj1 (@h_formula_denote_ext M _ _ p (He x))). exact Hp.
    + apply IHp. apply (proj2 (@h_formula_denote_ext M _ _ p (He x))). exact Hp.
Qed.

Theorem h_formula_denote_subst M rho sigma p :
  h_formula_denote M rho (subst sigma p) <->
  h_formula_denote M (fun x => h_term_denote M rho (sigma x)) p.
Proof.
  revert rho sigma. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho sigma; cbn; try tauto.
  - now rewrite !h_term_denote_subst.
  - destruct (Nat.eqb r 0); [now rewrite !h_term_denote_subst|tauto].
  - rewrite IHp, IHq. tauto.
  - rewrite IHp. tauto.
  - assert (He : forall x k,
        h_term_denote M (h_extend M x rho) (up_subst sigma k) =
        h_extend M x (fun j => h_term_denote M rho (sigma j)) k).
    { intros x [|k]; cbn; [reflexivity|apply h_term_denote_lift]. }
    split; intros Hp x; specialize (Hp x).
    + apply IHp in Hp. apply (proj1 (@h_formula_denote_ext M _ _ p (He x))). exact Hp.
    + apply IHp. apply (proj2 (@h_formula_denote_ext M _ _ p (He x))). exact Hp.
Qed.

Theorem h_instance_denote M rho template args :
  h_formula_denote M rho (h_instance template args) <->
  h_formula_denote M (fun x => h_term_denote M rho (h_slots args x)) template.
Proof. unfold h_instance. apply h_formula_denote_subst. Qed.

Theorem h_instantiate1_denote M rho template a :
  h_formula_denote M rho (instantiate1 template a) <->
  h_formula_denote M (fun x => h_term_denote M rho (slots1 a x)) template.
Proof. unfold instantiate1. apply h_formula_denote_subst. Qed.

(** Explicit metatheoretic premise for ordinary classical Prop semantics.
    This definition asserts no inhabitant and is not an object-H axiom. *)
Definition h_classical : Prop := forall P : Prop, ~~ P -> P.

Lemma h_classical_and (classic : h_classical) (P Q : Prop) :
  (~ (P -> ~ Q)) <-> P /\ Q.
Proof.
  split; intro H.
  - split; apply classic; tauto.
  - tauto.
Qed.

Lemma h_classical_or (classic : h_classical) (P Q : Prop) :
  (~ P -> Q) <-> P \/ Q.
Proof. split; intro H; [apply classic|]; tauto. Qed.

Lemma h_classical_exists (classic : h_classical) (A : Type) (P : A -> Prop) :
  (~ forall x, ~ P x) <-> exists x, P x.
Proof.
  split.
  - intro H. apply classic. intro Hnone. apply H. intros x HP.
    apply Hnone. exists x. exact HP.
  - intros [x Hx] Hnone. exact (Hnone x Hx).
Qed.

Lemma h_denote_and M (classic : h_classical) rho p q :
  h_formula_denote M rho (And p q) <->
  h_formula_denote M rho p /\ h_formula_denote M rho q.
Proof. unfold And. cbn. apply h_classical_and. exact classic. Qed.

Lemma h_denote_or M (classic : h_classical) rho p q :
  h_formula_denote M rho (Or p q) <->
  h_formula_denote M rho p \/ h_formula_denote M rho q.
Proof. unfold Or. cbn. apply h_classical_or. exact classic. Qed.

Lemma h_denote_iff M (classic : h_classical) rho p q :
  h_formula_denote M rho (Iff p q) <->
  (h_formula_denote M rho p <-> h_formula_denote M rho q).
Proof. unfold Iff. rewrite (h_denote_and M classic). reflexivity. Qed.

Lemma h_denote_ex M (classic : h_classical) rho p :
  h_formula_denote M rho (Ex p) <->
  exists x, h_formula_denote M (h_extend M x rho) p.
Proof. unfold Ex. cbn. apply h_classical_exists. exact classic. Qed.

Lemma h_denote_all M rho p :
  h_formula_denote M rho (All p) <->
  forall x, h_formula_denote M (h_extend M x rho) p.
Proof. reflexivity. Qed.

Lemma h_denote_imp M rho p q :
  h_formula_denote M rho (Imp p q) <->
  (h_formula_denote M rho p -> h_formula_denote M rho q).
Proof. reflexivity. Qed.

Lemma h_denote_not M rho p :
  h_formula_denote M rho (Not p) <-> ~ h_formula_denote M rho p.
Proof. reflexivity. Qed.

Lemma h_denote_eq M rho a b :
  h_formula_denote M rho (Eq a b) <-> h_term_denote M rho a = h_term_denote M rho b.
Proof. reflexivity. Qed.

Lemma h_denote_mem M rho a b :
  h_formula_denote M rho (mem a b) <->
  h_membership M (h_term_denote M rho a) (h_term_denote M rho b).
Proof. reflexivity. Qed.

Definition hs_subset M a b := forall x, h_membership M x a -> h_membership M x b.
Definition hs_empty M a := forall x, ~ h_membership M x a.
Definition hs_successor M a b :=
  forall x, h_membership M x b <-> x = a \/ h_membership M x a.
Definition hs_transitive M a := forall z, h_membership M z a -> hs_subset M z a.
Definition hs_ordinal M a :=
  hs_transitive M a /\ forall z, h_membership M z a -> hs_transitive M z.
Fixpoint hs_rank_margin M n a : Prop :=
  match n with 0 => a = a
  | S k => exists b, h_membership M a b /\ hs_rank_margin M k b end.

Definition hs_pow M a p := forall z, h_membership M z p <-> hs_subset M z a.
Definition hs_union M a u :=
  forall z, h_membership M z u <-> exists y, h_membership M y a /\ h_membership M z y.
Definition hs_pair M a b p := forall z, h_membership M z p <-> z = a \/ z = b.
Definition hs_opair M a b p :=
  exists s t, (hs_pair M a a s /\ hs_pair M a b t) /\ hs_pair M s t p.
Definition hs_triple M a b c t :=
  exists p, hs_opair M a b p /\ hs_opair M p c t.
Definition hs_relation M f a b c :=
  exists t, h_membership M t f /\ hs_triple M a b c t.
Definition hs_no_junk M delta f :=
  forall t, h_membership M t f -> exists a, h_membership M a delta /\
    exists b, h_membership M b delta /\ exists c, h_membership M c delta /\ hs_triple M a b c t.
Definition hs_functional M f :=
  forall a b c d, hs_relation M f a b c /\ hs_relation M f a b d -> c = d.
Definition hs_bound4 M delta f :=
  exists p q r s, hs_pow M delta p /\
    (hs_pow M p q /\ (hs_pow M q r /\ (hs_pow M r s /\ hs_subset M f s))).
Definition hs_add_predecessors M delta f a b :=
  forall j, h_membership M j b -> exists r, h_membership M r delta /\ hs_relation M f a j r.
Definition hs_add_union M delta f a b c :=
  forall x, h_membership M x c <-> h_membership M x a \/
    exists j, h_membership M j b /\ exists r, h_membership M r delta /\
      (hs_relation M f a j r /\ (x = r \/ h_membership M x r)).
Definition hs_add_recursion M delta f :=
  forall a b c, hs_relation M f a b c <-> h_membership M a delta /\
    (h_membership M b delta /\ (h_membership M c delta /\
      (hs_add_predecessors M delta f a b /\ hs_add_union M delta f a b c))).
Definition hs_add_spec M delta f :=
  hs_ordinal M delta /\
    (hs_no_junk M delta f /\ (hs_functional M f /\ hs_add_recursion M delta f)).
Definition hs_add_window M delta a b c :=
  hs_ordinal M delta /\ (hs_rank_margin M 4 delta /\
    exists f, hs_add_spec M delta f /\ hs_relation M f a b c).
Definition hs_add_interior M a b c := exists delta, hs_add_window M delta a b c.

(** Basic set and domain formulas. Their statements remain valid for any
    structure; no Extensionality, Separation, induction, or V law is used. *)
Theorem h_subset_denote M rho a b :
  h_formula_denote M rho (subset a b) <->
  hs_subset M (h_term_denote M rho a) (h_term_denote M rho b).
Proof.
  unfold subset, hs_subset. rewrite h_denote_all.
  setoid_rewrite h_denote_imp. setoid_rewrite h_denote_mem.
  cbn [h_term_denote h_extend]. setoid_rewrite h_term_denote_lift. reflexivity.
Qed.

Theorem h_empty_denote M rho a :
  h_formula_denote M rho (empty a) <-> hs_empty M (h_term_denote M rho a).
Proof.
  unfold empty, hs_empty. rewrite h_denote_all.
  setoid_rewrite h_denote_not. setoid_rewrite h_denote_mem.
  cbn [h_term_denote h_extend]. setoid_rewrite h_term_denote_lift. reflexivity.
Qed.

Theorem h_successor_denote M (classic : h_classical) rho a b :
  h_formula_denote M rho (successor a b) <->
  hs_successor M (h_term_denote M rho a) (h_term_denote M rho b).
Proof.
  unfold successor, hs_successor. rewrite h_denote_all.
  setoid_rewrite (h_denote_iff M classic). setoid_rewrite (h_denote_or M classic).
  setoid_rewrite h_denote_mem. setoid_rewrite h_denote_eq.
  cbn [h_term_denote h_extend]. setoid_rewrite h_term_denote_lift. reflexivity.
Qed.

Theorem h_transitive_template_denote M rho :
  h_formula_denote M rho h_transitive_template <-> hs_transitive M (rho 0).
Proof.
  unfold h_transitive_template, hs_transitive. rewrite h_denote_all.
  setoid_rewrite h_denote_imp. setoid_rewrite h_denote_mem.
  setoid_rewrite h_subset_denote. cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_ordinal_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_ordinal_template <-> hs_ordinal M (rho 0).
Proof.
  unfold h_ordinal_template, hs_ordinal. rewrite (h_denote_and M classic).
  setoid_rewrite h_denote_all. setoid_rewrite h_denote_imp.
  setoid_rewrite h_denote_mem. setoid_rewrite h_transitive_template_denote.
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_rank_margin_template_denote M (classic : h_classical) n rho :
  h_formula_denote M rho (h_rank_margin_template n) <-> hs_rank_margin M n (rho 0).
Proof.
  revert rho. induction n as [|n IH]; intro rho.
  - reflexivity.
  - cbn [h_rank_margin_template hs_rank_margin].
    rewrite (h_denote_ex M classic). setoid_rewrite (h_denote_and M classic).
    setoid_rewrite h_denote_mem. setoid_rewrite IH.
    cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_ordinal_instance_denote M (classic : h_classical) rho a :
  h_formula_denote M rho (instantiate1 h_ordinal_template a) <->
  hs_ordinal M (h_term_denote M rho a).
Proof.
  rewrite h_instantiate1_denote, (h_ordinal_template_denote M classic).
  cbn [slots1 h_term_denote]. reflexivity.
Qed.

Theorem h_rank_margin_instance_denote M (classic : h_classical) n rho a :
  h_formula_denote M rho (instantiate1 (h_rank_margin_template n) a) <->
  hs_rank_margin M n (h_term_denote M rho a).
Proof.
  rewrite h_instantiate1_denote, (h_rank_margin_template_denote M classic).
  cbn [slots1 h_term_denote]. reflexivity.
Qed.

Theorem h_pow_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_pow_template <-> hs_pow M (rho 0) (rho 1).
Proof.
  unfold h_pow_template, hs_pow. rewrite h_denote_all.
  setoid_rewrite (h_denote_iff M classic). setoid_rewrite h_denote_mem.
  setoid_rewrite h_subset_denote. cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_pow_formula_denote M (classic : h_classical) rho a p :
  h_formula_denote M rho (h_pow_formula a p) <->
  hs_pow M (h_term_denote M rho a) (h_term_denote M rho p).
Proof.
  unfold h_pow_formula. rewrite h_instance_denote, (h_pow_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_union_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_union_template <-> hs_union M (rho 0) (rho 1).
Proof.
  unfold h_union_template, hs_union. rewrite h_denote_all.
  setoid_rewrite (h_denote_iff M classic). setoid_rewrite (h_denote_ex M classic).
  setoid_rewrite (h_denote_and M classic). setoid_rewrite h_denote_mem.
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_union_formula_denote M (classic : h_classical) rho a u :
  h_formula_denote M rho (h_union_formula a u) <->
  hs_union M (h_term_denote M rho a) (h_term_denote M rho u).
Proof.
  unfold h_union_formula. rewrite h_instance_denote, (h_union_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_pair_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_pair_template <-> hs_pair M (rho 0) (rho 1) (rho 2).
Proof.
  unfold h_pair_template, hs_pair. rewrite h_denote_all.
  setoid_rewrite (h_denote_iff M classic). setoid_rewrite (h_denote_or M classic).
  setoid_rewrite h_denote_mem. setoid_rewrite h_denote_eq.
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_pair_formula_denote M (classic : h_classical) rho a b p :
  h_formula_denote M rho (h_pair_formula a b p) <->
  hs_pair M (h_term_denote M rho a) (h_term_denote M rho b) (h_term_denote M rho p).
Proof.
  unfold h_pair_formula. rewrite h_instance_denote, (h_pair_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_opair_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_opair_template <-> hs_opair M (rho 0) (rho 1) (rho 2).
Proof.
  unfold h_opair_template, hs_opair.
  repeat setoid_rewrite (h_denote_ex M classic).
  repeat setoid_rewrite (h_denote_and M classic).
  setoid_rewrite (h_pair_formula_denote M classic).
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_opair_formula_denote M (classic : h_classical) rho a b p :
  h_formula_denote M rho (h_opair_formula a b p) <->
  hs_opair M (h_term_denote M rho a) (h_term_denote M rho b) (h_term_denote M rho p).
Proof.
  unfold h_opair_formula. rewrite h_instance_denote, (h_opair_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_triple_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_triple_template <->
  hs_triple M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold h_triple_template, hs_triple. rewrite (h_denote_ex M classic).
  setoid_rewrite (h_denote_and M classic). setoid_rewrite (h_opair_formula_denote M classic).
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_triple_formula_denote M (classic : h_classical) rho a b c t :
  h_formula_denote M rho (h_triple_formula a b c t) <->
  hs_triple M (h_term_denote M rho a) (h_term_denote M rho b)
    (h_term_denote M rho c) (h_term_denote M rho t).
Proof.
  unfold h_triple_formula. rewrite h_instance_denote, (h_triple_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_relation_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_relation_template <->
  hs_relation M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold h_relation_template, hs_relation. rewrite (h_denote_ex M classic).
  setoid_rewrite (h_denote_and M classic). setoid_rewrite h_denote_mem.
  setoid_rewrite (h_triple_formula_denote M classic).
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_relation_formula_denote M (classic : h_classical) rho f a b c :
  h_formula_denote M rho (h_relation_formula f a b c) <->
  hs_relation M (h_term_denote M rho f) (h_term_denote M rho a)
    (h_term_denote M rho b) (h_term_denote M rho c).
Proof.
  unfold h_relation_formula. rewrite h_instance_denote, (h_relation_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_graph_no_junk_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_graph_no_junk_template <-> hs_no_junk M (rho 0) (rho 1).
Proof.
  unfold h_graph_no_junk_template, hs_no_junk. rewrite h_denote_all.
  setoid_rewrite h_denote_imp.
  repeat first [progress setoid_rewrite (h_triple_formula_denote M classic)
               |progress setoid_rewrite (h_denote_ex M classic)
               |progress setoid_rewrite (h_denote_and M classic)].
  setoid_rewrite h_denote_mem.
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_graph_no_junk_formula_denote M (classic : h_classical) rho delta f :
  h_formula_denote M rho (h_graph_no_junk_formula delta f) <->
  hs_no_junk M (h_term_denote M rho delta) (h_term_denote M rho f).
Proof.
  unfold h_graph_no_junk_formula.
  rewrite h_instance_denote, (h_graph_no_junk_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_graph_functional_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_graph_functional_template <-> hs_functional M (rho 0).
Proof.
  unfold h_graph_functional_template, hs_functional.
  repeat setoid_rewrite h_denote_all. setoid_rewrite h_denote_imp.
  setoid_rewrite (h_denote_and M classic).
  setoid_rewrite (h_relation_formula_denote M classic). setoid_rewrite h_denote_eq.
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_graph_functional_formula_denote M (classic : h_classical) rho f :
  h_formula_denote M rho (h_graph_functional_formula f) <->
  hs_functional M (h_term_denote M rho f).
Proof.
  unfold h_graph_functional_formula.
  rewrite h_instance_denote, (h_graph_functional_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_graph_bound4_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_graph_bound4_template <-> hs_bound4 M (rho 0) (rho 1).
Proof.
  unfold h_graph_bound4_template, hs_bound4.
  repeat setoid_rewrite (h_denote_ex M classic).
  repeat setoid_rewrite (h_denote_and M classic).
  setoid_rewrite (h_pow_formula_denote M classic). setoid_rewrite h_subset_denote.
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_graph_bound4_formula_denote M (classic : h_classical) rho delta f :
  h_formula_denote M rho (h_graph_bound4_formula delta f) <->
  hs_bound4 M (h_term_denote M rho delta) (h_term_denote M rho f).
Proof.
  unfold h_graph_bound4_formula.
  rewrite h_instance_denote, (h_graph_bound4_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_add_predecessors_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_add_predecessors_template <->
  hs_add_predecessors M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold h_add_predecessors_template, hs_add_predecessors. rewrite h_denote_all.
  setoid_rewrite h_denote_imp. setoid_rewrite (h_denote_ex M classic).
  setoid_rewrite (h_denote_and M classic). setoid_rewrite h_denote_mem.
  setoid_rewrite (h_relation_formula_denote M classic).
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_add_predecessors_formula_denote M (classic : h_classical) rho delta f a b :
  h_formula_denote M rho (h_add_predecessors_formula delta f a b) <->
  hs_add_predecessors M (h_term_denote M rho delta) (h_term_denote M rho f)
    (h_term_denote M rho a) (h_term_denote M rho b).
Proof.
  unfold h_add_predecessors_formula.
  rewrite h_instance_denote, (h_add_predecessors_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_add_union_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_add_union_template <->
  hs_add_union M (rho 0) (rho 1) (rho 2) (rho 3) (rho 4).
Proof.
  unfold h_add_union_template, hs_add_union. rewrite h_denote_all.
  setoid_rewrite (h_denote_iff M classic).
  repeat first [progress setoid_rewrite (h_relation_formula_denote M classic)
               |progress setoid_rewrite (h_denote_ex M classic)
               |progress setoid_rewrite (h_denote_and M classic)
               |progress setoid_rewrite (h_denote_or M classic)].
  setoid_rewrite h_denote_mem. setoid_rewrite h_denote_eq.
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_add_union_formula_denote M (classic : h_classical) rho delta f a b c :
  h_formula_denote M rho (h_add_union_formula delta f a b c) <->
  hs_add_union M (h_term_denote M rho delta) (h_term_denote M rho f)
    (h_term_denote M rho a) (h_term_denote M rho b) (h_term_denote M rho c).
Proof.
  unfold h_add_union_formula.
  rewrite h_instance_denote, (h_add_union_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_add_recursion_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_add_recursion_template <-> hs_add_recursion M (rho 0) (rho 1).
Proof.
  unfold h_add_recursion_template, hs_add_recursion.
  repeat setoid_rewrite h_denote_all. setoid_rewrite (h_denote_iff M classic).
  repeat setoid_rewrite (h_denote_and M classic).
  setoid_rewrite h_denote_mem. setoid_rewrite (h_relation_formula_denote M classic).
  setoid_rewrite (h_add_predecessors_formula_denote M classic).
  setoid_rewrite (h_add_union_formula_denote M classic).
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_add_recursion_formula_denote M (classic : h_classical) rho delta f :
  h_formula_denote M rho (h_add_recursion_formula delta f) <->
  hs_add_recursion M (h_term_denote M rho delta) (h_term_denote M rho f).
Proof.
  unfold h_add_recursion_formula.
  rewrite h_instance_denote, (h_add_recursion_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_add_spec_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_add_spec_template <-> hs_add_spec M (rho 0) (rho 1).
Proof.
  unfold h_add_spec_template, hs_add_spec.
  repeat first [progress setoid_rewrite (h_ordinal_instance_denote M classic)
               |progress setoid_rewrite (h_graph_no_junk_formula_denote M classic)
               |progress setoid_rewrite (h_graph_functional_formula_denote M classic)
               |progress setoid_rewrite (h_add_recursion_formula_denote M classic)
               |progress setoid_rewrite (h_denote_and M classic)].
  cbn [h_term_denote]. reflexivity.
Qed.

Theorem h_add_spec_formula_denote M (classic : h_classical) rho delta f :
  h_formula_denote M rho (h_add_spec_formula delta f) <->
  hs_add_spec M (h_term_denote M rho delta) (h_term_denote M rho f).
Proof.
  unfold h_add_spec_formula. rewrite h_instance_denote, (h_add_spec_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_add_window_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_add_window_template <->
  hs_add_window M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold h_add_window_template, hs_add_window.
  repeat first [progress setoid_rewrite (h_ordinal_instance_denote M classic)
               |progress setoid_rewrite (h_rank_margin_instance_denote M classic)
               |progress setoid_rewrite (h_add_spec_formula_denote M classic)
               |progress setoid_rewrite (h_relation_formula_denote M classic)
               |progress setoid_rewrite (h_denote_and M classic)
               |progress setoid_rewrite (h_denote_ex M classic)].
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_add_window_formula_denote M (classic : h_classical) rho delta a b c :
  h_formula_denote M rho (h_add_window_formula delta a b c) <->
  hs_add_window M (h_term_denote M rho delta) (h_term_denote M rho a)
    (h_term_denote M rho b) (h_term_denote M rho c).
Proof.
  unfold h_add_window_formula. rewrite h_instance_denote, (h_add_window_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Theorem h_add_interior_template_denote M (classic : h_classical) rho :
  h_formula_denote M rho h_add_interior_template <-> hs_add_interior M (rho 0) (rho 1) (rho 2).
Proof.
  unfold h_add_interior_template, hs_add_interior. rewrite (h_denote_ex M classic).
  setoid_rewrite (h_add_window_formula_denote M classic).
  cbn [h_term_denote h_extend]. reflexivity.
Qed.

Theorem h_add_interior_formula_denote M (classic : h_classical) rho a b c :
  h_formula_denote M rho (h_add_interior_formula a b c) <->
  hs_add_interior M (h_term_denote M rho a) (h_term_denote M rho b) (h_term_denote M rho c).
Proof.
  unfold h_add_interior_formula. rewrite h_instance_denote, (h_add_interior_template_denote M classic).
  cbn [h_slots h_term_denote]. reflexivity.
Qed.

Print Assumptions h_term_denote_ren.
Print Assumptions h_term_denote_subst.
Print Assumptions h_formula_denote_ren.
Print Assumptions h_formula_denote_subst.
Print Assumptions h_instance_denote.
Print Assumptions h_ordinal_template_denote.
Print Assumptions h_rank_margin_template_denote.
Print Assumptions h_pow_formula_denote.
Print Assumptions h_union_formula_denote.
Print Assumptions h_pair_formula_denote.
Print Assumptions h_opair_formula_denote.
Print Assumptions h_triple_formula_denote.
Print Assumptions h_relation_formula_denote.
Print Assumptions h_graph_no_junk_formula_denote.
Print Assumptions h_graph_functional_formula_denote.
Print Assumptions h_graph_bound4_formula_denote.
Print Assumptions h_add_predecessors_formula_denote.
Print Assumptions h_add_union_formula_denote.
Print Assumptions h_add_recursion_formula_denote.
Print Assumptions h_add_spec_formula_denote.
Print Assumptions h_add_window_formula_denote.
Print Assumptions h_add_interior_formula_denote.
