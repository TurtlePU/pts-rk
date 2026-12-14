(** On the previous name domain itself, every positive instance already
    pays for an actual power-table witness bounded by the base code. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From GenRule Require Rule.
From RankExt Require Gate.
From RankSep Require Import Rules Domain Filter Edges Singleton.
Import FirstOrder FunctionalSyntax ListNotations.
Lemma bit_from_old {n} G (i r a h:term n)(x:derives G(Gate.name i r))(y:derives G(Gate.name a h))
 (row:derives G(HierarchyTest.Graphs.member i r a h)):derives G(HierarchyTest.Graphs.bit i a).
Proof.
 pose(env:=fun j=>match j with 0=>i|1=>r|2=>a|_=>h end).
 pose(F:=imp(named false 0 1)(imp(named false 2 3)(imp present(bin Bit(V 0)(V 2))))).
 assert(rule:derives G(read window env F)).
 { eapply existential_elim;[exact(conjunction_right _ _ _ _ y)|].
   match goal with |-derives (?M::?J)_=>pose(P:=Robinson.FiniteFold.here_rule J M)end.
   rewrite (raised window fsucc F env (fun k=>trename fsucc(env k))) by reflexivity.
   apply implication_intro,implication_intro,implication_intro.
   match goal with |-derives (?C::?B::?A::?J)_=>
    pose(one:=under _ _ C (under _ _ B (Robinson.FiniteFold.here_rule J A)));
    pose(two:=under _ _ C (Robinson.FiniteFold.here_rule (A::J)B));
    pose(edge:=Robinson.FiniteFold.here_rule (B::A::J) C);
    pose(t:=under _ _ C(under _ _ B(under _ _ A P)))end.
   exact(conjunction_right _ _ _ _ (observe _ (variable fzero)(trename fsucc i)(trename fsucc r)
    (trename fsucc a)(trename fsucc h)(conjunction_left _ _ _ _ t)(conjunction_right _ _ _ _ t)
    (conjunction_left _ _ _ _ one)(conjunction_left _ _ _ _ two)edge)). }
 exact(implication_elim _ _ _ _ (implication_elim _ _ _ _ (implication_elim _ _ _ _ rule x)y)row).
Qed.
Theorem bounded_power:seq window[present;named false 0 1;named false 2 3](ex 4 pair_power).
Proof. apply(have window _ (bin Bit(V 0)(V 2)));[|inherited extract].
 intros n e;eapply(bit_from_old _ (e 0)(e 1)(e 2)(e 3));
 [apply under,Robinson.FiniteFold.here_rule|apply under,under,Robinson.FiniteFold.here_rule|apply Robinson.FiniteFold.here_rule].
Qed.
Print Assumptions bounded_power.
