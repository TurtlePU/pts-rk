(** Separate on a certified interval; the observer may lie anywhere in the
    name domain. A standard target supplies its own singleton interval. *)
From Stdlib Require Import Lists.List Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ClosedCut Require Stopped.
From ModelChoice Require Virtual.
From RankCut Require Arithmetic Standard.
From RankExt Require Endpoint.
From RankSep Require Import Rules Mask Edges Dyadic Domain Singleton Interval.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs x:=(conjunction_left _ _ _ _ x).
Local Abbreviation rhs x:=(conjunction_right _ _ _ _ x).
Definition pair_power:=meet(bin Le(V 4)(V 2))has_power.
Definition pair_rank:=meet(bin Le(V 5)(V 3))(bin Coordinate(V 4)(V 5)).
Definition rest:=witness 21(V 2)(witness 22(V 2)(meet(bin Le(Next(V 22))(V 4))
 (bin Id(V 2)(oddpart(V 21)(V 4)(V 22))))).
Definition details:=meet(bin Le(V 4)(V 2))(meet has_power rest).
Lemma extract:seq window[bin Bit(V 0)(V 2)](ex 4 pair_power).
Proof. openw 4 details;[intros n e;apply here_rule|apply give,pair].
 - apply(left _ _ _(meet has_power rest));hyp.
 - apply(left _ _ _ rest),(right _ _(bin Le(V 4)(V 2)));hyp. Qed.
Definition budget:=meet paid(fits 3).
Local Ltac fetch e H P result:=let v:=constr:(mem window H P ltac:(cbn;tauto) _ e)in pose(result:=v).
Local Ltac environment s:=match goal with |-seq _ ?H _=>intros n e;
 let B:=fresh "B" in let A:=fresh "A" in let edge:=fresh "edge" in let T:=fresh "T" in
 fetch e H (named s 0 1) B;fetch e H (named s 2 3) A;rewrite read_name in A,B by discriminate;
 fetch e H present edge;fetch e H budget T;
 pose(GC:=good _ _ (lhs T));pose(NA:=original _ _ _ _ A);pose(NB:=original _ _ _ _ B);
 pose(obs:=observe _ (e 32)(e 0)(e 1)(e 2)(e 3)(lhs(lhs T))(rhs T)NB NA edge)end.
Local Ltac prices:=match goal with |-derives (map _ ?H) _=>let e:=ident:(e) in let PW:=fresh "PW" in let NA:=ident:(NA) in let GC:=ident:(GC) in let T:=ident:(T) in fetch e H pair_power PW;
 pose(ph:=Cut.below_twice _ (e 3)(e 2)(e 4)(RankCut.Geometry.order_rank _ _ _ NA)(Endpoint.band_bound _ _ _ NA)(lhs PW));
 pose(pf:=Cut.below_twice _ (e 32)(e 3)(e 4)GC(rhs T)ph)end.
Definition chosen s:=ex 4(ex 5(meet pair_power(meet(bin Le(V 5)(V 3))(meet(named s 4 5)(rows s))))).
Theorem construct s:seq window[covered 3;present;named s 0 1;named s 2 3](chosen s).
Proof.
 eapply(open_at _ _ 32 budget);[destruct s;reflexivity|hyp|].
 eapply(open_at _ _ 4 pair_power);[destruct s;reflexivity| |].
 { apply(have window _ (bin Bit(V 0)(V 2)));[environment s;exact(rhs obs)|inherited extract]. }
 eapply(open_at _ _ 5 pair_rank);[destruct s;reflexivity| |].
 { environment s;prices;exact(partition _ _ _ _ (lhs T)pf(rhs T)(rhs(lhs(lhs NA)))ph). }
 apply(have window _ (named s 4 5)).
 { environment s;prices.
   match goal with |-derives(map _ ?H)_=>let RK:=fresh "RK" in fetch e H pair_rank RK end.
   rewrite read_name by discriminate;exact(transfer _ s _ _ _ _ A(rhs RK)ph(lhs RK)). }
 apply give,give,pair;[hyp|apply pair;[apply(left _ _ _(bin Coordinate(V 4)(V 5)));hyp|apply pair;[hyp|]]].
 eapply(have window _ paid);[apply(left _ _ _ (fits 3));hyp|].
 eapply(have window _ has_power);[apply(right _ _(bin Le(V 4)(V 2)));hyp|].
 eapply(have window _ (fits 0));[environment s;exact(lhs obs)|].
 eapply(have window _ (fits 4));[environment s;prices;exact pf|].
 eapply(have window _ (fits 5));[environment s;match goal with |-derives(map _ ?H)_=>let RK:=fresh "RK" in fetch e H pair_rank RK end;
 exact(Cut.below_twice _ (e 32)(e 3)(e 5)GC(rhs T)(lhs RK))|inherited (equivalence s)].
Qed.
Lemma positive s:seq window[covered 3;present;named s 0 1;named s 2 3](actual s).
Proof.
 set(info:=meet pair_power(meet(bin Le(V 5)(V 3))(meet(named s 4 5)(rows s)))).
 eapply(open_at _ _ 4 (ex 5 info));[destruct s;reflexivity|exact(construct s)|].
 eapply(open_at _ _ 5 info);[destruct s;reflexivity|hyp|].
 apply give,give,(right _ _(bin Le(V 5)(V 3))),(right _ _ pair_power);hyp.
Qed.
Theorem on_interval s:seq window[covered 3;named s 0 1;named s 2 3](actual s).
Proof. apply(cases _ _ present);[inherited (positive s)|inherited(absent s)]. Qed.
Theorem separation:seq window[](forall_name true 0 1(forall_name true 2 3(goal true))).
Proof. intro_all;intro_all;assume;intro_all;intro_all;assume.
 apply(have _ _ (actual true));[|inherited(literal true)].
 apply(have _ _ (covered 3));[apply(right _ _(bin Name(V 2)(V 3)));hyp|inherited(on_interval true)]. Qed.
Print Assumptions construct.
Print Assumptions on_interval.
Print Assumptions separation.
