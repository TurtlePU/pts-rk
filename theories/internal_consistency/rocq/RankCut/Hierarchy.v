(** Two independently quantified names in the literal Hw axiom. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Theories.
From Uniform Require Language Selector.
From HierarchyTest Require Graphs Language.
From RankCut Require Import Arithmetic Kernel Geometry.
Import FirstOrder FunctionalSyntax ListNotations.
Definition cone b k r := all 6(all 7(arr(named 6 7)(arr(edge 6 7 b k)(edge 6 7 r r)))).
Definition body j r:=andH(edge j r 2 3)(cone 0 1 r).
Definition all_no := all 4(all 5(arr(named 4 5)(never(body 4 5)))).
Definition law := andH(arr(edge 0 1 3 3)(never all_no))(arr(never all_no)(edge 0 1 3 3)).
Ltac insert P := apply(have _ P _).
Ltac locate := first [left;reflexivity | right;locate].
Ltac hyp ::= apply mem;locate.
Ltac open_record a h k :=
 fresh_ex 8 9 (fitsAt 8 a h);[apply bounds;[reflexivity|reflexivity|hyp]|];
 lazymatch goal with |-seq (_::?H) ?Q=>change(seq(fitsAt 9 a h::H)Q) end;
 fresh_ex 10 12 (ex 11(witness 9 a h 10 11));
 [apply(access_at _ 9 a h k);[reflexivity|hyp|hyp|hyp]|];
 fresh_ex 11 13 (witness 9 a h 12 11);[hyp|];
 lazymatch goal with |-seq(_::?H)?Q=>change(seq(witness 9 a h 12 13::H)Q) end;
 insert (named 12 13);[apply(witness_name _ 9 a h);[apply(Geometry.left _ _ (meet(leq a 9)(leq h 9)));hyp|hyp]|].
Lemma forward :seq [named 2 3;named 0 1] (arr(edge 0 1 3 3)(never all_no)).
Proof. assume;assume.
 insert(less 1 3);[apply(from_edge _ 0 1 3 3);hyp|].
 open_record 2 3 1.
 insert(leq 1 13);[apply(witness_floor _ 9 2 3 12 13 0 1);hyp|].
 insert(never(body 12 13)).
 { apply(mp _ (named 12 13));[|hyp].
   apply(takeAll _ 5 13 (arr(named 12 5)(never(body 12 5))));[reflexivity|].
   apply(takeAll _ 4 12 (all 5(arr(named 4 5)(never(body 4 5)))));[reflexivity|hyp]. }
 apply(mp _ (body 12 13));[hyp|apply hpair].
 - apply(witness_edge _ 9 2 3);hyp.
 - arbitrary;arbitrary;assume;assume;apply to_full.
   apply(lift_less _ 7 0 1 12 13);try hyp;apply(from_edge _ 6 7 0 1);hyp.
Qed.
Lemma reverse_order H b k h:seq H(named b k)->seq H(never(less k h))->seq H(leq h k).
Proof. intros nm no n v;apply opposite;[eapply order_rank;apply nm|apply no]. Qed.
Lemma absurd_order H z r w t:seq H(named z r)->seq H(edge w t r r)->seq H(leq r t)->seq H bot.
Proof. intros nm e le n v;eapply conflict;[eapply order_rank;apply nm|apply(from_edge _ _ _ _ _ e)|apply le]. Qed.
Lemma backward :seq [named 2 3;named 0 1] (arr(never all_no)(edge 0 1 3 3)).
Proof. assume;apply to_full,dne.
 apply(mp _ all_no);[hyp|]. arbitrary;arbitrary;assume;assume.
 insert(edge 4 5 2 3);[apply(hleft _ _ (cone 0 1 5));hyp|].
 insert(cone 0 1 5);[apply(hright _ (edge 4 5 2 3));hyp|].
 insert(leq 3 1).
 { apply(reverse_order _ 0);hyp. }
 insert(less 5 1);[apply(lift_less _ 5 2 3 0 1);try hyp;apply(from_edge _ 4 5 2 3);hyp|].
 open_record 0 1 5.
 insert(leq 5 13);[apply(witness_floor _ 9 0 1 12 13 4 5);hyp|].
 insert(edge 12 13 5 5).
 { apply(mp _ (edge 12 13 0 1));[|apply(witness_edge _ 9 0 1);hyp].
   apply(mp _ (named 12 13));[|hyp].
   apply(takeAll _ 7 13 (arr(named 12 7)(arr(edge 12 7 0 1)(edge 12 7 5 5))));[reflexivity|].
   apply(takeAll _ 6 12 (all 7(arr(named 6 7)(arr(edge 6 7 0 1)(edge 6 7 5 5)))));[reflexivity|hyp]. }
 apply(absurd_order _ 4 5 12 13);hyp.
Qed.
Definition quantified := all 0(all 1(arr(named 0 1)(all 2(all 3(arr(named 2 3)law))))).
Theorem both :seq [] quantified.
Proof. arbitrary;arbitrary;assume;arbitrary;arbitrary;assume;apply hpair;[apply forward|apply backward]. Qed.

Fixpoint interpret {n}(v:nat->term n)(p:HierarchyTest.Language.statement):formula n := match p with
| Language.same x y=>equal(Uniform.Language.tm v x)(Uniform.Language.tm v y)
| Language.entry x h y k=>Graphs.member(Uniform.Language.tm v x)(Uniform.Language.tm v h)(Uniform.Language.tm v y)(Uniform.Language.tm v k)
| Language.accepts x h=>Arithmetic.name(Uniform.Language.tm v x)(Uniform.Language.tm v h)
| Language.good_name x=>Selector.good(Uniform.Language.tm v x)
| Language.both x y=>conjunction(interpret v x)(interpret v y)
| Language.either x y=>disjunction(interpret v x)(interpret v y)
| Language.bot=>falsity | Language.arrow x y=>implication(interpret v x)(interpret v y)
| Language.all i x=>universal(interpret(Uniform.Language.up v i)x) end.
Definition sentence p :formula 0 := interpret Uniform.Language.empty (Language.translate 0 Language.origin p).
Theorem hierarchy : derives [] (sentence (Language.H.All (Language.H.All
 (Theories.hierarchy_formula (Language.H.Var 0)(Language.H.Var 1))))).
Proof. exact(both 0 Uniform.Language.empty). Qed.
Print Assumptions hierarchy.
