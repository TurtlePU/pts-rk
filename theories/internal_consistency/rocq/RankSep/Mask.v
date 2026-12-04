(** On the original bit graph, a bounded power row determines the isolated
    member. All three witnesses for a competing bit may be arbitrary. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From Robinson Require Import FiniteFold.
From UniformTarget Require Cut.
From RankCut Require Arithmetic.
From HierarchyTest Require Graphs.
From RankSep Require Import Rules Interval Dyadic Edges.
Import FirstOrder FunctionalSyntax ListNotations.
Definition paid:=unary Extra cap.
Definition fits i:=bin Le(V i)cap.
Definition source:=bin Power(V 0)(V 7).
Definition inside:=bin Bit(V 6)(V 7).
Definition cell:=meet(bin Le(Next(V 22))(V 20))(bin Id(V 7)(oddpart(V 21)(V 20)(V 22))).
Definition tail:=witness 21(V 7)(witness 22(V 7)cell).
Definition outer:=meet(bin Le(V 20)(V 7))(meet(bin Power(V 6)(V 20))tail).
Local Abbreviation lhs x:=(conjunction_left _ _ _ _ x).
Local Abbreviation rhs x:=(conjunction_right _ _ _ _ x).
Lemma unique_bit:seq window [inside;fits 6;fits 7;fits 0;source;paid] (bin Id(V 6)(V 0)).
Proof.
 eapply(open_at _ _ 20 outer);[reflexivity|intros n e;apply here_rule|].
 openw 21 (meet(bin Le(V 21)(V 7))(witness 22(V 7)cell)).
 { apply(right _ _(bin Power(V 6)(V 20))), (right _ _(bin Le(V 20)(V 7)));hyp. }
 openw 22 (meet(bin Le(V 22)(V 7))cell).
 { apply(right _ _(bin Le(V 21)(V 7)));hyp. }
 intros n e;match goal with |-derives ?J _=>pose(D:=J)end.
 assert(T:derives D(ticket(e 32)))by(do 8 apply under;apply here_rule).
 assert(P:derives D(Arithmetic.power(e 0)(e 7)))by(do 7 apply under;apply here_rule).
 assert(sizes:derives D(less_equal(e 0)(e 32)))by(do 6 apply under;apply here_rule).
 assert(pf:derives D(less_equal(e 7)(e 32)))by(do 5 apply under;apply here_rule).
 assert(ii:derives D(less_equal(e 6)(e 32)))by(do 4 apply under;apply here_rule).
 pose(t:=here_rule (tl D)(hd falsity D)).
 assert(W:derives D(read window e outer))by(do 2 apply under;apply here_rule).
 assert(Q:derives D(less_equal(e 21)(e 7)))by(apply under;exact(lhs(here_rule _ _))).
 pose(fund:=Cut.below_twice D (e 32)(e 7)(e 20)(good D (e 32)T)pf(lhs W)).
 exact(isolate D (e 32)(e 0)(e 7)(e 6)(e 20)(e 21)(e 22)(rhs T)sizes pf ii fund
 (Cut.below_twice D _ _ _ (good D _ T)pf Q)
 (Cut.below_twice D _ _ _ (good D _ T)pf(lhs t)) P(lhs(rhs W))(lhs(rhs t))(rhs(rhs t))).
Qed.
Theorem only {n} G (c b p i:term n)(t:derives G(ticket c))(bf:derives G(less_equal b c))
 (pf:derives G(less_equal p c))(inf:derives G(less_equal i c))(power:derives G(Arithmetic.power b p))
 (bit:derives G(Graphs.bit i p)):derives G(equal i b).
Proof. pose(e:=set(set(set(fun _=>c)0 b)7 p)6 i).
 pose proof(introA window [] _ _ (introA _ _ _ _ (introA _ _ _ _ (introA _ _ _ _ (introA _ _ _ _ (introA _ _ _ _ unique_bit))))) n e)as fn.
 pose(we:=weakening _ _ fn G(fun F h=>False_ind _ h)).
 exact(implication_elim _ _ _ _ (implication_elim _ _ _ _ (implication_elim _ _ _ _
 (implication_elim _ _ _ _ (implication_elim _ _ _ _ (implication_elim _ _ _ _ we t)power)bf)pf)inf)bit).
Qed.
Print Assumptions only.
