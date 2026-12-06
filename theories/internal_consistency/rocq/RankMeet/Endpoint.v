(** Install the collected code below the base rank. The observer and both
    arguments use the same domain and membership formulas as RankSep. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From RankSep Require Import Rules Mask Edges Domain Filter Singleton Candidate.
From RankMeet Require Import Rows Least Finite.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs x:=(conjunction_left _ _ _ _ x).
Local Abbreviation rhs x:=(conjunction_right _ _ _ _ x).
Definition both:=andH(member 6 7 2 3)(member 6 7 0 1).
Definition rows:=forall_name true 6 7(iffH(member 6 7 4 5)both).
Definition actual:=ex 4(ex 5(meet(named true 4 5)rows)).
Definition goal:=no(forall_name true 4 5(no rows)).
Local Ltac fetch e H P:=constr:(mem window H P ltac:(cbn;tauto) _ e).
Local Ltac read_names e H c h a :=
 let p:=fetch e H (named true c h) in pose(a:=p);rewrite read_name in a by discriminate.
Lemma observe_all:seq window[exact_bits;named true 4 5;named true 2 3;named true 0 1]rows.
Proof. intro_all;intro_all;assume;apply hpair;assume.
 - apply(have window _ (need 6)).
   { apply(useA _ _(digit 6 4));[apply(left _ _ _ (imp(need 6)(digit 6 4))),(take _ _ 6);hyp|].
     match goal with |-seq _ ?H _=>intros n e;read_names e H 6 7 i;read_names e H 4 5 x;
     let v:=fetch e H (member 6 7 4 5) in exact(bit_from_old _ _ _ _ _ (lhs i)(lhs x)v)end. }
   apply hpair;match goal with |-seq _ ?H (member _ _ ?c ?h)=>intros n e;read_names e H 6 7 i;read_names e H c h a;
     let v:=fetch e H (need 6) in first[exact(from_bit _ _ _ _ _ i a(lhs v))|exact(from_bit _ _ _ _ _ i a(rhs v))]end.
 - apply(have window _ (digit 6 4)).
   { apply(useA _ _(need 6));[apply(right _ _ (imp(digit 6 4)(need 6))),(take _ _ 6);hyp|].
     apply pair;match goal with |-seq _ ?H (digit _ ?c)=>intros n e;read_names e H 6 7 i;
       let h:=eval compute in (S c) in read_names e H c h a;
       let row:=fresh "edge" in assert(row:derives (map(read window e)H)(read window e(member 6 7 c h)))by
       (first[exact(hleft window H _ _ (mem window H both ltac:(cbn;tauto)) n e)|
              exact(hright window H _ _ (mem window H both ltac:(cbn;tauto)) n e)]);
       exact(bit_from_old _ _ _ _ _ (lhs i)(lhs a)row)end. }
   match goal with |-seq _ ?H _=>intros n e;read_names e H 6 7 i;read_names e H 4 5 a;
     let v:=fetch e H (digit 6 4) in exact(from_bit _ _ _ _ _ i a v)end.
Qed.
Lemma rank_output:seq window[leq 4 2;named true 2 3](ex 5(named true 4 5)).
Proof.
 openw 32 (meet paid(fits 3));[apply(right _ _ (bin Name(V 2)(V 3)));hyp|].
 openw 5 pair_rank.
 - match goal with |-seq _ ?H _=>intros n e;read_names e H 2 3 a;
   let v:=fetch e H (meet paid(fits 3)) in pose(t:=v);let v:=fetch e H (leq 4 2) in pose(x:=v)end.
   pose(na:=original _ _ _ _ a);pose(gh:=RankCut.Geometry.order_rank _ _ _ na).
   pose(xh:=Cut.below_twice _ _ _ _ gh(RankExt.Endpoint.band_bound _ _ _ na)x).
   exact(partition _ _ _ _ (lhs t)(Cut.below_twice _ _ _ _ (good _ _ (lhs t))(rhs t)xh)(rhs t)(rhs(lhs(lhs na)))xh).
 - apply give. match goal with |-seq _ ?H _=>intros n e;read_names e H 2 3 a;
   let v:=fetch e H pair_rank in pose(p:=v);let v:=fetch e H (leq 4 2) in pose(x:=v)end.
   rewrite read_name by discriminate. pose(na:=original _ _ _ _ a).
   exact(transfer _ true _ _ _ _ a(rhs p)(Cut.below_twice _ _ _ _ (RankCut.Geometry.order_rank _ _ _ na)(RankExt.Endpoint.band_bound _ _ _ na)x)(lhs p)).
Qed.
Theorem install:seq window[collected;named true 2 3;named true 0 1]actual.
Proof. openw 4 (meet(leq 4 2)exact_bits);[hyp|].
 apply(have window _ (leq 4 2));[apply(left _ _ _ exact_bits);hyp|].
 openw 5 (named true 4 5);[inherited rank_output|].
 apply give,give,pair;[hyp|apply(have window _ exact_bits);[apply(right _ _(leq 4 2));hyp|inherited observe_all]].
Qed.
Theorem from_arithmetic:seq window[winner;deletion;named true 2 3;named true 0 1]actual.
Proof. apply(have window _ collected);[inherited collect|inherited install]. Qed.
Lemma literal:seq window[actual]goal.
Proof. assume;openw 4 (ex 5(meet(named true 4 5)rows));[hyp|].
 openw 5 (meet(named true 4 5)rows);[hyp|].
 apply(useA _ _ rows);[apply(useA _ _ (named true 4 5));[apply(take _ _ 5),(take _ _ 4);hyp|apply(left _ _ _ rows);hyp]|apply(right _ _(named true 4 5));hyp]. Qed.
Theorem standard_base {n} G (e:nat->term n) a (base:e 2=numeral a)
 (A:derives G(name true(e 2)(e 3)))(B:derives G(name true(e 0)(e 1))):derives G(read window e actual).
Proof. apply(supply window _ e _ _ from_arithmetic);repeat first[apply Forall_cons|apply Forall_nil];
 [apply(winner_standard _ _ a base)|apply(deletion_standard _ _ a base)|rewrite read_name by discriminate;exact A|rewrite read_name by discriminate;exact B]. Qed.
Print Assumptions install.
Print Assumptions from_arithmetic.
Print Assumptions standard_base.
