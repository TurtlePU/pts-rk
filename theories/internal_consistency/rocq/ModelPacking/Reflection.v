(** Bounded arithmetic templates have signed numeral deductions in functional R.
    Register bounds are evaluated before the fresh index replaces its register. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From Interpretation_of_R.functional Require Import DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
Import FunctionalSyntax.

Inductive bounded : stmt -> Type :=
| b_eq t u : bounded (Eq t u)
| b_le t u : bounded (Le t u)
| b_bot : bounded Bot
| b_both a b : bounded a -> bounded b -> bounded (Both a b)
| b_either a b : bounded a -> bounded b -> bounded (Either a b)
| b_arr a b : bounded a -> bounded b -> bounded (Arr a b)
| b_all i k a : i<>k -> bounded a -> bounded (within i (V k) a)
| b_ex i k a : i<>k -> bounded a -> bounded (witness i (V k) a).

Lemma search (P:nat->Prop) (test:forall j,{P j}+{~P j}) (m:nat) :
 {forall j, j<=m -> P j}+{exists j, j<=m /\ ~P j}.
Proof.
 induction m as [|m IH].
 - destruct(test 0);[left;intros j ?;replace j with 0 by lia;assumption|right;exists 0;auto].
 - destruct IH as [all|no];[|right;destruct no as [j [small fail]];exists j;split;auto;lia].
   destruct(test (S m));[left;intros j le;destruct(Nat.eq_dec j (S m));subst;auto;apply all;lia|
                         right;exists(S m);auto].
Qed.

Local Abbreviation sat := Validation.holds.
Lemma all_eval v i k a (apart:i<>k) :
 sat v (within i (V k) a) <-> forall j, j<=v k -> sat (set v i j) a.
Proof.
 cbn [within sat value];unfold set at 1 2.
 now rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq k i) (not_eq_sym apart)).
Qed.
Lemma ex_eval v i k a (apart:i<>k) :
 sat v (witness i (V k) a) <-> exists j, j<=v k /\ sat (set v i j) a.
Proof.
 cbn [witness sat value];unfold set at 1 2.
 now rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq k i) (not_eq_sym apart)).
Qed.

Definition decided A (B:bounded A) : forall v, {sat v A}+{~sat v A}.
Proof.
 induction B; intro v; try solve [apply Nat.eq_dec].
 - exact (Compare_dec.le_dec _ _).
 - right;easy.
 - destruct(IHB1 v), (IHB2 v);cbn [sat];intuition.
 - destruct(IHB1 v), (IHB2 v);cbn [sat];intuition.
 - destruct(IHB1 v), (IHB2 v);cbn [sat];intuition.
 - destruct(search (fun j=>sat(set v i j)a) (fun j=>IHB(set v i j)) (v k)) as [all|no].
   + left;now apply all_eval.
   + right;destruct no as [j [le bad]];intro H;apply bad;apply (proj1(all_eval v i k a n)H j le).
 - destruct(search (fun j=>~sat(set v i j)a) (fun j=>match IHB(set v i j) with
    | left yes=>right (fun no=>no yes) | right no=>left no end) (v k)) as [all|some].
   + right;intro H;destruct (proj1(ex_eval v i k a n)H) as [j [le yes]];exact(all j le yes).
   + left;apply ex_eval;auto. destruct some as [j [le nn]]. exists j;split;auto.
     destruct(IHB(set v i j));tauto.
Defined.

Theorem ground A (B:bounded A) : forall v,
 (sat v A -> proves v A) /\ (~sat v A -> rejects v A).
Proof.
 induction B;intro v;split;intro H; cbn [sat] in H.
 - now apply eq_yes.
 - now apply eq_no.
 - now apply le_yes.
 - apply le_no;change (~ value v t <= value v u) in H;lia.
 - contradiction.
 - intros n G;apply implication_intro,here_rule.
 - apply both;[apply (proj1(IHB1 v)),H|apply (proj1(IHB2 v)),H].
 - destruct(decided _ B1 v);[apply refutes_r,(proj2(IHB2 v))|apply refutes_l,(proj2(IHB1 v))];tauto.
 - destruct H;[apply either_l,(proj1(IHB1 v))|apply either_r,(proj1(IHB2 v))];assumption.
 - intros n G;apply implication_intro;eapply disjunction_elim;[apply here_rule| |];
   eapply implication_elim;[apply (proj2(IHB1 v));tauto|apply here_rule|apply (proj2(IHB2 v));tauto|apply here_rule].
 - destruct(decided _ B1 v);[apply consequent,(proj1(IHB2 v));auto|apply vacuous,(proj2(IHB1 v));auto].
 - destruct(decided _ B1 v);[|exfalso;apply H;tauto].
   intros n G;apply implication_intro;eapply implication_elim;[apply(proj2(IHB2 v));tauto|].
   eapply implication_elim;[apply here_rule|apply(proj1(IHB1 v));auto].
 - apply bounded_intro;auto. intros j Hj;apply(proj1(IHB _));apply(proj1(all_eval _ _ _ _ n) H);auto.
 - destruct(search (fun j=>sat(set v i j)a) (fun j=>decided _ B (set v i j)) (v k)) as [all|[j [le bad]]].
   + exfalso;apply H;now apply all_eval.
   + intros ar G;apply implication_intro.
     pose proof(all_read _ _ i (Arr(Le(V i)(V k))a) (numeral j) (here_rule G(fm(names v)(within i(V k)a)))) as branch.
     rewrite at_name in branch. eapply implication_elim;[apply(proj2(IHB _)bad)|].
     eapply implication_elim;[exact branch|apply le_yes].
     cbn [value];unfold set;rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq _ _) (not_eq_sym n));auto.
 - destruct(proj1(ex_eval _ _ _ _ n) H) as [j [le yes]].
   apply(put _ _ _ j),both;[apply le_yes|apply(proj1(IHB _)yes)].
   cbn [value];unfold set;rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq _ _) (not_eq_sym n));auto.
 - apply bounded_excludes;auto. intros j Hj;apply(proj2(IHB _));intro yes;apply H.
   apply ex_eval;auto;exists j;auto.
Qed.
Print Assumptions ground.
