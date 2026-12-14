(** Install the same witnesses and narrow only the quantified name domain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From RankSep Require Import Rules Mask Edges Domain Filter Singleton Preserve.
From RankMeet Require Import Rows Least Endpoint.
From RankMinimum Require Boundary.
From RankPrefix Require Bank Trim Collect.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation C := (Bank.condition Bank.palette).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Local Ltac fetch e H P := constr:(mem C H P ltac:(cbn;tauto) _ e).
Local Ltac old e H i j id :=
 let d:=fetch e H (named true i j) in pose(id:=d);rewrite Bank.read_name in id by discriminate;
 apply Bank.original in id.
Lemma actual:seq C[named true 2 3;named true 0 1]Endpoint.actual.
Proof. openw 4 (meet(leq 4 2)exact_bits);[inherited Collect.raw|].
 apply(have C _ (leq 4 2));[apply(left _ _ _ exact_bits);hyp|].
 openw 5 (named true 4 5);[inherited Collect.rank|].
 apply give,give,pair;[hyp|].
 apply(have C _ exact_bits);[apply(right _ _(leq 4 2));hyp|].
 intros n e;apply(Collect.narrow _ _ (iffH(member 6 7 4 5)Endpoint.both) (fun _ _=>eq_refl)).
 match goal with |-derives(map _ ?H)_=>old e H 2 3 a;old e H 0 1 b;old e H 4 5 x;let z:=fetch e H exact_bits in pose(bits:=z)end.
 apply(supply window _ e _ _ observe_all);repeat first[apply Forall_cons|apply Forall_nil];
 [exact bits|rewrite Singleton.read_name by discriminate;exact x|rewrite Singleton.read_name by discriminate;exact a|rewrite Singleton.read_name by discriminate;exact b].
Qed.
Lemma intersection:seq C[](quantified true Endpoint.goal).
Proof. intro_all;intro_all;assume;intro_all;intro_all;assume.
 apply(have C _ Endpoint.actual);[inherited actual|].
 assume;openw 4 (ex 5(meet(named true 4 5)Endpoint.rows));[hyp|].
 openw 5 (meet(named true 4 5)Endpoint.rows);[hyp|].
 apply(useA _ _ Endpoint.rows);[apply(useA _ _(named true 4 5));[apply(take _ _ 5),(take _ _ 4);hyp|apply(left _ _ _ Endpoint.rows);hyp]|apply(right _ _(named true 4 5));hyp].
Qed.
Lemma closure H i r a h (rf:r<>32)(hf:h<>32):seq C H(named true a h)->seq C H(named false i r)->
 seq C H(member i r a h)->seq C H(named true i r).
Proof. intros A I M n e;rewrite Bank.read_name by exact rf.
 pose(parent:=A n e);rewrite Bank.read_name in parent by exact hf.
 apply conjunction_intro;[apply I|exact(Bank.inherit _ _ _ _(rhs parent)(lhs(lhs(M n e))))].
Qed.
Lemma promote H i r a h (rf:r<>32)(hf:h<>32):seq C H(named true a h)->seq C H(named false i r)->
 seq C H(bin Le(V r)(V h))->seq C H(named true i r).
Proof. intros A I M n e;rewrite Bank.read_name by exact rf.
 pose(parent:=A n e);rewrite Bank.read_name in parent by exact hf.
 apply conjunction_intro;[apply I|exact(Bank.inherit _ _ _ _(rhs parent)(M n e))].
Qed.
Lemma singleton_rows :seq C[Singleton.rows false](Singleton.rows true).
Proof. intro_all;intro_all;assume;apply(useA _ _(named false 6 7));[apply(take _ _ 7),(take _ _ 6);hyp|apply(left _ _ _ (covered 7));hyp]. Qed.
Lemma positive:seq C[present;named true 0 1;named true 2 3](Singleton.actual true).
Proof.
 apply(have C _ (Filter.chosen false)).
 { intros n e;match goal with |-derives(map _ ?H)_=>old e H 2 3 a;old e H 0 1 b;let z:=fetch e H present in pose(edge:=z)end.
   apply(supply window _ e _ _ (Filter.construct false));repeat first[apply Forall_cons|apply Forall_nil];
    [exact(rhs a)|exact edge|exact(lhs b)|exact(lhs a)]. }
 set(P:=meet pair_power(meet(bin Le(V 5)(V 3))(meet(named false 4 5)(Singleton.rows false)))).
 openw 4 (ex 5 P);[hyp|]. openw 5 P;[hyp|].
 apply give,give,pair.
 - eapply(promote _ 4 5 2 3);try discriminate;[hyp| |].
   + apply(left _ _ _ (Singleton.rows false)),(right _ _(bin Le(V 5)(V 3))),(right _ _ pair_power);hyp.
   + apply(left _ _ _(meet(named false 4 5)(Singleton.rows false))),(right _ _ pair_power);hyp.
 - apply(have C _ (Singleton.rows false));[apply(right _ _(named false 4 5)),(right _ _(bin Le(V 5)(V 3))),(right _ _ pair_power);hyp|inherited singleton_rows].
Qed.
Lemma absent:seq C[no present;named true 2 3](Singleton.actual true).
Proof. intros n e;apply(ex_at C _ _ 4 _ zero),(ex_at C _ _ 5 _ zero),conjunction_intro.
 - rewrite Bank.read_name by discriminate. set(H:=[no present;named true 2 3]).
   let z:=fetch e H (named true 2 3) in pose(a:=z);rewrite Bank.read_name in a by discriminate.
   pose(p:=Domain.empty_name _ true (e 2)(e 3)(Bank.original _ _ _ _ a)).
   apply conjunction_intro;[exact(lhs p)|exact(Bank.inherit _ _ _ _ (rhs a)(RankMinimum.Boundary.zero_below _ _))].
 - apply(Collect.narrow _ _ (iffH(member 6 7 4 5)Singleton.match_row) (fun _ _=>eq_refl)).
   apply(supply window _ _ _ _ (Singleton.empty_rows true));constructor;[|constructor;[apply here_rule|constructor]].
   apply implication_intro;eapply implication_elim;[eapply implication_elim;[apply here_rule|apply equality_refl]|apply equality_refl].
Qed.
Theorem singleton:seq C[](quantified true(Singleton.goal true)).
Proof. intro_all;intro_all;assume;intro_all;intro_all;assume.
 apply(have C _ (Singleton.actual true));[apply(cases _ _ present);[inherited positive|inherited absent]|].
 assume;openw 4(ex 5(meet(named true 4 5)(Singleton.rows true)));[hyp|].
 openw 5(meet(named true 4 5)(Singleton.rows true));[hyp|].
 apply(useA _ _(Singleton.rows true));[apply(useA _ _(named true 4 5));[apply(take _ _ 5),(take _ _ 4);hyp|apply(left _ _ _(Singleton.rows true));hyp]|apply(right _ _(named true 4 5));hyp].
Qed.
Print Assumptions intersection.
Print Assumptions singleton.
