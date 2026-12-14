(** Constructive finite-arity valuation semantics, independent of any model
    axioms or classical principle. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories HOrdinalGraphs HSetoidSemantics HSetoidFacts.
Unset Implicit Arguments.

Theorem hs_term_denote_ext_scoped M n rho tau t : scoped_term n t = true ->
  (forall i, i < n -> rho i = tau i) -> hs_term_denote M rho t = hs_term_denote M tau t.
Proof.
  revert n rho tau. induction t; intros k rho tau Hscope E; cbn in *; try reflexivity.
  - apply E. now apply Nat.ltb_lt.
  - destruct n; cbn; [now rewrite (IHt k rho tau Hscope E)|reflexivity].
Qed.

Theorem hs_formula_denote_ext_scoped M n rho tau p : scoped n p = true ->
  (forall i, i < n -> rho i = tau i) ->
  (hs_formula_denote M rho p <-> hs_formula_denote M tau p).
Proof.
  revert n rho tau. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros n rho tau Hscope E; cbn in *; try tauto.
  - apply andb_true_iff in Hscope as [Ha Hb].
    rewrite (hs_term_denote_ext_scoped M n rho tau a Ha E), (hs_term_denote_ext_scoped M n rho tau b Hb E). reflexivity.
  - apply andb_true_iff in Hscope as [Ha Hb]. destruct (Nat.eqb r 0); [|tauto].
    rewrite (hs_term_denote_ext_scoped M n rho tau a Ha E), (hs_term_denote_ext_scoped M n rho tau b Hb E). reflexivity.
  - apply andb_true_iff in Hscope as [Hp Hq]. rewrite (IHp n rho tau Hp E), (IHq n rho tau Hq E). tauto.
  - rewrite (IHp n rho tau Hscope E). tauto.
  - assert (E' : forall x i, i < S n -> hs_extend M x rho i = hs_extend M x tau i).
    { intros x [|i] Hi; cbn [hs_extend]; [reflexivity|apply E; lia]. }
    split; intros H x; apply (IHp (S n) (hs_extend M x rho) (hs_extend M x tau) Hscope (E' x)); apply H.
Qed.

Definition hs_slots M (args : list (hs_carrier M)) : hs_valuation M :=
  fun n => nth n args (hs_default M).
Definition hs_template_denote M args p := hs_formula_denote M (hs_slots M args) p.

Theorem hs_h_slots_denote M rho args i : i < length args ->
  hs_term_denote M rho (h_slots args i) = hs_slots M (map (hs_term_denote M rho) args) i.
Proof.
  revert i. induction args as [|a rest IH]; intros [|i] Hi; cbn in *; try lia; try reflexivity.
  apply IH. lia.
Qed.

Theorem hs_instance_slots_denote M rho p args : scoped (length args) p = true ->
  (hs_formula_denote M rho (h_instance p args) <->
    hs_template_denote M (map (hs_term_denote M rho) args) p).
Proof.
  intro Hscope. rewrite hss_instance_denote. unfold hs_template_denote.
  apply (hs_formula_denote_ext_scoped M (length args)); [exact Hscope|].
  intros i Hi. exact (hs_h_slots_denote M rho args i Hi).
Qed.

Print Assumptions hs_formula_denote_ext_scoped.
Print Assumptions hs_instance_slots_denote.
