From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms
  MM0SyntaxSoundness MM0ComputationalAdequacy MM0GuardedQuantification MM0NativeSyntax.
From PTSrk.MM0Compiler.Reader Require Import Ground.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness MM0NativeSyntax.
Module C := MM0ComputationalAdequacy.

(** Emit exactly the finite prefix of a source substitution that the rule
    declares. An MM0 derivation can represent the substitution as a function. *)
Definition values vars (sigma : nat -> Expr) := map sigma (seq 0 (length (vars : list Sort))).

Lemma value_at vars sigma i : i < length vars -> C.arguments (values vars sigma) i = sigma i.
Proof.
  intro H. unfold C.arguments, values.
  apply nth_error_nth. rewrite nth_error_map, nth_error_seq.
  now rewrite (proj2 (Nat.ltb_lt _ _) H).
Qed.

Lemma values_sorted vars sigma : ClosedSubstitution vars sigma ->
  Forall2 (SortedExpr []) (values vars sigma) vars.
Proof.
  unfold values. revert sigma. induction vars as [|s ss IH]; intros sigma H.
  - constructor.
  - cbn [length seq map]. constructor; [exact (H 0 s eq_refl)|].
    rewrite <- seq_shift, map_map. apply (IH (fun i => sigma (S i))).
    intros i k Hi. exact (H (S i) k Hi).
Qed.

Lemma instance_agrees vars sigma a : atom_sorted vars a = true ->
  substitute_atom (C.arguments (values vars sigma)) a = substitute_atom sigma a.
Proof.
  intro H. apply atom_scoped in H. unfold substitute_atom. f_equal.
  apply map_ext_in. intros e He. eapply MM0GuardedQuantification.substitute_agrees.
  - rewrite Forall_forall in H; exact (H e He).
  - intros; now apply value_at.
Qed.

Fixpoint position {X} (eqd : forall x y : X, {x=y}+{x<>y}) x xs : nat :=
  match xs with [] => 0 | y::ys => if eqd x y then 0 else S (position eqd x ys) end.

Lemma position_at {X} eqd (x : X) xs :
  In x xs -> nth_error xs (position eqd x xs) = Some x.
Proof.
  induction xs as [|y ys IH]; cbn; [tauto|].
  destruct (eqd x y) as [->|H]; cbn; intuition congruence.
Qed.

Definition name_eq (x y : AxiomName) : {x=y}+{x<>y}.
Proof. decide equality. Defined.

Definition index_of a facts := position Ground.atom_eq a (rev facts).

Lemma index_at a facts : In a facts -> Ground.row_at (length facts) facts (index_of a facts) = Some a.
Proof.
  intros H. pose proof (Ground.row_at_numbering (rev facts) (index_of a facts)) as E.
  rewrite length_rev, rev_involutive in E. rewrite E. apply position_at.
  exact (proj1 (in_rev facts a) H).
Qed.

Lemma references facts goals : incl goals facts ->
  Ground.matches (length facts) facts (map (fun a => index_of a facts) goals) goals = true.
Proof.
  induction goals as [|a rest IH]; intros H; [reflexivity|].
  cbn [map Ground.matches]. rewrite index_at by (apply H; now left).
  destruct (Ground.atom_eq a a); [apply IH|contradiction].
  intros x Hx; apply H; now right.
Qed.

(** The two lists have the same order, newest first. The invariant records
    the exact computational test performed for each installed call. *)
Inductive built : list Ground.call -> list Atom -> Prop :=
| empty : built [] []
| push cs fs c a : built cs fs -> Ground.step (length fs) fs c = Some a ->
    built (c::cs) (a::fs).

Record table := Table { commands : list Ground.call; facts : list Atom;
                         valid : built commands facts }.
Definition initial := Table [] [] empty.
Definition adds t goals := { u : table | incl (facts t) (facts u) /\ incl goals (facts u) }.

Definition install (t : table) name sigma
  (sorted : ClosedSubstitution (variables (axiom_rule name)) sigma)
  (ready : incl (map (substitute_atom sigma) (premises (axiom_rule name))) (facts t)) :
  adds t [substitute_atom sigma (conclusion (axiom_rule name))].
Proof.
  pose (r := axiom_rule name).
  pose (goals := map (substitute_atom sigma) (premises r)).
  pose (args := values (variables r) sigma).
  pose (c := Ground.Call (position name_eq name all_axioms) args
    (map (fun a => index_of a (facts t)) goals)).
  pose (a := substitute_atom sigma (conclusion r)).
  assert (Hs : Ground.step (length (facts t)) (facts t) c = Some a).
  { unfold Ground.step; cbn [c Ground.rule_id Ground.actuals Ground.refs].
    rewrite position_at by apply all_axioms_complete.
    assert (Hv : arguments_sorted [] args (variables r) = true)
      by (apply arguments_sorted_exact, values_sorted, sorted).
    fold r. rewrite Hv; cbn [andb].
    replace (map (substitute_atom (C.arguments args)) (premises r)) with goals.
    - rewrite references by exact ready. f_equal. apply instance_agrees, rule_conclusion_sorted.
    - unfold goals. apply map_ext_in; intros b Hb.
      symmetry. apply instance_agrees; now apply rule_premise_sorted. }
  exists (Table (c::commands t) (a::facts t) (push _ _ _ _ (valid t) Hs)).
  cbn [facts]; unfold incl; simpl; intuition congruence.
Defined.

Fixpoint lower a (p : Derivation all_axioms a) t {struct p} : adds t [a]
with lower_many ps (p : Derivations all_axioms ps) t {struct p} : adds t ps.
Proof.
  - destruct p as [name sigma _ Hs ds].
    destruct (lower_many _ ds t) as [u [prev premises_ok]].
    destruct (install u name sigma Hs premises_ok) as [v [kept out]].
    exists v; split; [eapply incl_tran; eassumption|exact out].
  - destruct p as [|a ps d ds].
    + exists t; split; [apply incl_refl|intros x []].
    + destruct (lower _ d t) as [u [prev first]].
      destruct (lower_many _ ds u) as [v [kept rest]].
      exists v; split; [eapply incl_tran; eassumption|].
      intros x [<-|Hx]; [apply kept, first; now left|now apply rest].
Defined.

Lemma built_replay cs fs : built cs fs -> forall tail root,
  Ground.replay (rev cs ++ tail) root = Ground.replay_from (length fs) fs tail root.
Proof.
  induction 1; intros tail i; [reflexivity|].
  cbn [rev]. rewrite <- app_assoc. cbn [List.app]. rewrite IHbuilt.
  cbn [Ground.replay_from]. rewrite H0; reflexivity.
Qed.

Definition realizes a := { p : Ground.certificate |
  Ground.schemas p = selected_rules all_axioms /\ Ground.claim p = a /\
  Ground.replay (Ground.calls p) (Ground.root p) = Some a }.

Definition compile a (p : Derivation all_axioms a) : realizes a.
Proof.
  destruct (lower _ p initial) as [t [_ found]].
  exists (Ground.Certificate (selected_rules all_axioms) a (rev (commands t))
    (index_of a (facts t))).
  split; [reflexivity|]. split; [reflexivity|].
  cbn [Ground.calls Ground.root]. rewrite <- app_nil_r at 1.
  rewrite (built_replay _ _ (valid t)). cbn [Ground.replay_from].
  apply index_at, found; now left.
Defined.

Lemma accepts M A (r : realizes (aH (quote_term M) (quote_term A))) :
  Ground.read (Some (aH (quote_term M) (quote_term A))) (proj1_sig r) = Some (M,A).
Proof.
  destruct r as [p [Hs [Hc Hr]]]; cbn [proj1_sig].
  unfold Ground.read, Ground.requested. rewrite Hs,Hc,Hr.
  destruct (list_eq_dec _ _ _); [|contradiction].
  destruct (Ground.atom_eq _ _); [|contradiction].
  apply Ground.decode_exact; reflexivity.
Qed.
Print Assumptions compile.
Print Assumptions accepts.
