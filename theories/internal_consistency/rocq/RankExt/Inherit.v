(** Rank restrictions closed downwards preserve all observations of a named
    set, including both quantifier directions in the hierarchy axiom. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From UniformTarget Require Cut.
From GenRule Require Rule.
From ModelChoice Require Virtual Moves.
From Algebraic Require Selection.
From RankCut Require Kernel Geometry Hierarchy.
From RankExt Require Import Restriction.
From RankExt Require Gate Ranks Endpoint.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Lemma down {n} G (r h:term n)(range:derives G(Gate.range h))(le:derives G(less_equal r h)):derives G(Gate.range r).
Proof.
 eapply existential_elim;[exact range|]. rewrite Gate.range_ren.
 match goal with |-derives (?M::?J)_=>pose(P:=here_rule J M)end.
 apply(existential_intro _ _ _ (variable fzero));unfold instantiate;cbn [fsubst tsubst fin_match];
 rewrite Gate.test_sub,instance_shift_term;apply conjunction_intro;[exact(lhs P)|].
 eapply Cut.below_twice;[exact(Virtual.old_good _ _ _ (ClosedCut.Carrier.underlying Selection.law _ _ (lhs(lhs P))))|exact(rhs P)|].
 apply under. exact(Moves.proof _ _ le _ fsucc _ (fun F f=>in_map _ _ _ f)).
Qed.
Lemma widen H x h:seq H(named true x h)->seq H(named false x h).
Proof. apply left. Qed.
Lemma include_member H i r a h:seq H(named true a h)->seq H(named false i r)->
 seq H(member i r a h)->seq H(named true i r).
Proof. intros parent child edge;apply pair;[exact child|intros n v].
 exact(down _ _ _ (rhs(parent n v))(lhs(lhs(edge n v)))). Qed.
Definition observation s:=forall_name s 4 5(iffH(member 4 5 2 3)(member 4 5 0 1)).
Lemma all_rows :seq [observation true;named true 2 3;named true 0 1] (observation false).
Proof. gen;gen;assume;apply hpair;assume.
 - apply(have _ (named true 4 5));[apply(include_member _ 4 5 2 3);hyp|].
   apply(applyA _ (member 4 5 2 3));[|hyp].
   apply(hleft _ _ (arrow(member 4 5 0 1)(member 4 5 2 3))).
   apply(applyA _ (named true 4 5));[apply(use_at _ 5), (use_at _ 4);hyp|hyp].
 - apply(have _ (named true 4 5));[apply(include_member _ 4 5 0 1);hyp|].
   apply(applyA _ (member 4 5 0 1));[|hyp].
   apply(hright _ (arrow(member 4 5 2 3)(member 4 5 0 1))).
   apply(applyA _ (named true 4 5));[apply(use_at _ 5), (use_at _ 4);hyp|hyp].
Qed.
Definition cone s:=forall_name s 6 7(arrow(member 6 7 0 1)(member 6 7 5 5)).
Definition body s:=andp(member 4 5 2 3)(cone s).
Definition none s:=forall_name s 4 5(notp(body s)).
Lemma narrow_cone :seq [cone false] (cone true).
Proof. gen;gen;assume.
 apply(applyA _ (named false 6 7));[apply(use_at _ 7),(use_at _ 6);hyp|apply widen;hyp]. Qed.
Lemma wide_cone :seq [cone true;named true 0 1] (cone false).
Proof. gen;gen;assume;assume.
 apply(applyA _ (member 6 7 0 1));[|hyp].
 apply(applyA _ (named true 6 7));[apply(use_at _ 7),(use_at _ 6);hyp|].
 apply(include_member _ 6 7 0 1);hyp. Qed.
Lemma weaken H K p(inc:forall q,In q H->In q K):seq H p->seq K p.
Proof. intros src n v;eapply weakening;[exact(src n v)|intros F Hf;apply in_map_iff in Hf as [q[<- hit]];apply in_map,inc,hit]. Qed.
Ltac from_list src:=eapply weaken;[|exact src];simpl;intuition congruence.
Lemma none_out :seq [none true;named true 2 3] (none false).
Proof. gen;gen;assume;assume.
 apply(have _ (member 4 5 2 3));[apply(hleft _ _ (cone false));hyp|].
 apply(have _ (named true 4 5));[apply(include_member _ 4 5 2 3);hyp|].
 apply(applyA _ (body true));[apply(applyA _ (named true 4 5));[apply(use_at _ 5),(use_at _ 4);hyp|hyp]|].
 apply hpair;[hyp|]. apply(have _ (cone false));[apply(hright _ (member 4 5 2 3));hyp|from_list narrow_cone].
Qed.
Lemma none_in :seq [none false;named true 0 1] (none true).
Proof. gen;gen;assume;assume.
 apply(applyA _ (body false));[apply(applyA _ (named false 4 5));[apply(use_at _ 5),(use_at _ 4);hyp|apply widen;hyp]|].
 apply hpair;[apply(hleft _ _ (cone true));hyp|].
 apply(have _ (cone true));[apply(hright _ (member 4 5 2 3));hyp|from_list wide_cone].
Qed.
Definition level s:=iffH(member 0 1 3 3)(notp(none s)).
Definition quantified p:=forall_name true 0 1(forall_name true 2 3 p).
Theorem hierarchy :seq [] (quantified(level true)).
Proof. gen;gen;assume;gen;gen;assume;apply hpair;assume.
 - assume;apply(have _ (none false));[from_list none_out|].
   apply(applyA _ (none false));[|hyp].
   apply(applyA _ (member 0 1 3 3));[|hyp].
   apply(have _ (named false 2 3));[apply widen;hyp|].
   apply(have _ (named false 0 1));[apply widen;hyp|].
   from_list (Hierarchy.forward :seq [named false 2 3;named false 0 1](arrow(member 0 1 3 3)(notp(none false)))).
 - apply(have _ (named false 2 3));[apply widen;hyp|].
   apply(have _ (named false 0 1));[apply widen;hyp|].
   apply(applyA _ (notp(none false)));[from_list (Hierarchy.backward :seq [named false 2 3;named false 0 1](arrow(notp(none false))(member 0 1 3 3)))|].
   assume;apply(applyA _ (none true));[hyp|from_list none_in].
Qed.
Print Assumptions hierarchy.
