(** On the existing domain, failure of minimization separates the top
    from zero by a definable predicate closed under taking predecessors. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From RankSep Require Import Rules Domain Edges Singleton.
From RankMeet Require Import Least Finite Diagnostic.
Import FirstOrder FunctionalSyntax ListNotations.

Definition seen t := witness 4 t (meet (leq 4 2) (cover 4)).
Definition base := named true 2 3.
Definition paid := unary Extra cap.
Definition fits := bin Le (V 2) cap.
Definition limit := bin Le (V 12) cap.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Local Ltac fetch e H P := constr:(mem window H P ltac:(cbn;tauto) _ e).

Lemma top : seq window [fits;base] (seen cap).
Proof.
 intros n e;apply(ex_at window _ e 4 _ (e 2)),conjunction_intro;[apply here_rule|].
 apply conjunction_intro;[|apply feasible].
 pose(d:=mem window [fits;base] base ltac:(cbn;auto) _ e).
 unfold base in d;rewrite read_name in d by discriminate.
 exact(Cut.reflexive _ _ (admitted_good _ _ _ d)).
Qed.

Lemma zero_below {n} G (x:term n): derives G (less_equal zero x).
Proof.
 eapply disjunction_elim;[exact(Uniform.Standard.compare_at _ x 0)| |apply here_rule].
 apply(bound_cases _ 0 x);[apply here_rule|intros i fit;assert(i=0)by lia;subst].
 apply(Uniform.GroundLogic.replace_name _ empty 0 (Uniform.Language.Le(N 0)(V 0)) zero x);
 [apply eq_sym_rule,here_rule|exact(numeral_order _ 0 0 ltac:(lia))].
Qed.

Lemma zero_empty : seq window [no winner;base] (no(seen(N 0))).
Proof.
 assume;openw 4 (meet (bin Le(V 4)(N 0))(meet(leq 4 2)(cover 4)));[hyp|].
 apply(have window _ descent);[inherited descends|].
 openw 10 (meet(leq 10 4)(meet(no(leq 4 10))(cover 10))).
 { apply(useA _ _(cover 4));[apply(useA _ _(leq 4 2));[apply(take _ _ 4);hyp|apply(left _ _ _ (cover 4)),(right _ _(bin Le(V 4)(N 0)));hyp]|apply(right _ _(leq 4 2)),(right _ _(bin Le(V 4)(N 0)));hyp]. }
 apply(useA _ _(leq 4 10));[apply(left _ _ _ (cover 10)),(right _ _(leq 10 4));hyp|].
 intros n e;apply(bound_cases _ 0 (e 4)).
 - match goal with |-derives(map _ ?H)_=> let a:=fetch e H (meet(bin Le(V 4)(N 0))(meet(leq 4 2)(cover 4))) in exact(lhs a)end.
 - intros i fit;assert(i=0)by lia;subst.
   apply(Uniform.GroundLogic.replace_name _ (set empty 1 (e 10)) 0 (Uniform.Language.Le(V 0)(V 1)) zero (e 4));
   [apply eq_sym_rule,here_rule|apply zero_below].
Qed.

Lemma gap {n} G (t z:term n)(g:derives G(Uniform.Selector.good t)):
 derives G(disjunction(less_equal z t)(less_equal(successor t)z)).
Proof. exact(all_read _ (Uniform.Selector.valuation t) 12 (Either(Language.Le(V 12)(V 0))(Language.Le(Next(V 0))(V 12))) z (lhs(rhs(rhs(lhs(Cut.local_good _ _ g)))))). Qed.

Definition upper := meet(bin Le(V 4)(Next(V 12)))(meet(leq 4 2)(cover 4)).
Definition lower := meet(leq 10 4)(meet(no(leq 4 10))(cover 10)).
Lemma lower_fits : seq window [lower;upper;limit;paid;base] (bin Le(V 10)(V 12)).
Proof.
 intros n e;match goal with |-derives(map _ ?H)_=>
 let nm:=fetch e H base in pose(name0:=nm);
 let a:=fetch e H upper in pose(up0:=a);
 let b:=fetch e H lower in pose(lo:=b);
 let c:=fetch e H paid in pose(tab:=c);
 let r:=fetch e H limit in pose(room:=r)end.
 unfold base in name0;rewrite read_name in name0 by discriminate.
 pose(gy:=Cut.down _ _ _ (admitted_good _ _ _ name0)(lhs(rhs up0))).
 pose(gz:=Cut.down _ _ _ gy(lhs lo)).
 eapply disjunction_elim;[exact(gap _ (e 12)(e 10)(Cut.down _ _ _ (Edges.good _ _ tab)room))|apply here_rule|].
 apply source_ex_falso;eapply implication_elim;[apply under;exact(lhs(rhs lo))|].
 eapply Cut.below_twice;[apply under;exact gz|apply here_rule|apply under;exact(lhs up0)].
Qed.
Theorem predecessor : seq window [seen(Next(V 12));limit;paid;no winner;base] (seen(V 12)).
Proof.
 openw 4 upper;[hyp|].
 apply(have window _ descent);[inherited descends|].
 openw 10 lower.
 { apply(useA _ _(cover 4));[apply(useA _ _(leq 4 2));[apply(take _ _ 4);hyp|apply(left _ _ _ (cover 4)),(right _ _(bin Le(V 4)(Next(V 12))));hyp]|apply(right _ _(leq 4 2)),(right _ _(bin Le(V 4)(Next(V 12))));hyp]. }
 apply(have window _ (bin Le(V 10)(V 12)));[inherited lower_fits|].
 intros n e;apply(ex_at window _ e 4 _ (e 10)),conjunction_intro;[apply here_rule|].
 match goal with |-derives(map _ ?H)_=>let nm:=fetch e H base in pose(name0:=nm);
 let a:=fetch e H upper in pose(y:=a);let b:=fetch e H lower in pose(z:=b)end.
 unfold base in name0;rewrite read_name in name0 by discriminate.
 apply conjunction_intro;[exact(Cut.below_twice _ (e 2)(e 4)(e 10)(admitted_good _ _ _ name0)(lhs(rhs y))(lhs z))|exact(rhs(rhs z))].
Qed.
Print Assumptions top.
Print Assumptions zero_empty.
Print Assumptions predecessor.
