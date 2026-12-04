(** Extensionality with one prescribed standard argument and one arbitrary
    admitted argument, using the quantifiers of the original Hw formula. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Theories.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From UniformTarget Require Cut.
From HierarchyTest Require Graphs Numerals Readback Language.
From ClosedCut Require Stopped.
From ModelChoice Require Virtual.
From RankCut Require Import Arithmetic Kernel Geometry.
From RankCut Require Standard Names Objects Hierarchy.
From RankExt Require Import Ranks Bits.
From UniformLogic Require StandardCapacity.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'num' x" := (numeral x) (at level 10).
Local Abbreviation rk := Readback.rank.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Local Abbreviation use x y := (implication_elim _ _ _ _ x y).
Definition env {n}(a h b k:term n) i:=match i with 0=>b|1=>k|2=>a|3=>h|_=>zero end.
Lemma band_bound {n} G (b k:term n)(nm:derives G(name b k)):derives G(less_equal b k).
Proof.
 pose proof(lhs(lhs(lhs nm)))as bd.
 eapply disjunction_elim;[exact(rhs bd)| |].
 - match goal with |-derives (?M::?J)_=>pose(P:=here_rule J M)end.
   exact(two_names _ (Le(V 0)(V 1)) zero zero b k (eq_sym_rule _ _ _(lhs P))
      (eq_sym_rule _ _ _(rhs P))(numeral_order _ 0 0 ltac:(lia))).
 - eapply existential_elim;[apply here_rule|]. eapply existential_elim;[apply here_rule|].
   match goal with |-derives (?M::?J)_=>exact(rhs(rhs(rhs(here_rule J M))))end.
Qed.
Lemma rank_agree {n} G (v:nat->term n)
 (one:derives G(read v(named 2 3)))(two:derives G(read v(named 0 1)))
 (all_rows:derives G(read v same)):derives G(equal(v 3)(v 1)).
Proof.
 pose proof(introA [] _ _(introA _ _ _(introA _ _ _ equal_rank)) n v)as H.
 pose proof(weakening _ _ H G (fun B h=>False_ind _ h))as lift. exact(use(use(use lift two)one)all_rows).
Qed.
Definition move_row {n} G (i r a h b k:term n)
 (eq:derives G(equal a b))(er:derives G(equal h k))
 (edge:derives G(Graphs.member i r a h)):derives G(Graphs.member i r b k).
Proof.
 pose(F:=Graphs.member(trename fsucc i)(trename fsucc r)(variable (@fzero n))(trename fsucc h)).
 pose(Q:=Graphs.member(trename fsucc i)(trename fsucc r)(trename fsucc b)(variable (@fzero n))).
 assert(fi:forall t,instantiate F t=Graphs.member i r t h)by(intro;unfold instantiate,F;rewrite Language.edge_sub,!instance_shift_term;reflexivity).
 assert(qi:forall t,instantiate Q t=Graphs.member i r b t)by(intro;unfold instantiate,Q;rewrite Language.edge_sub,!instance_shift_term;reflexivity).
 rewrite <-(qi k);apply(equality_replace _ _ Q h k);[exact er|rewrite qi].
 rewrite <-(fi b);apply(equality_replace _ _ F a b);[exact eq|rewrite fi;exact edge].
Qed.
Lemma ident_rows :seq [] (arr identity same).
Proof.
 assume;arbitrary;arbitrary;assume;apply hpair;assume.
 all:apply(have _ (eqv 2 0) _);[apply(hleft _ _ (eqv 3 1));hyp|].
 all:apply(have _ (eqv 3 1) _);[apply(hright _ (eqv 2 0));hyp|].
 - intros n v;apply(move_row _ _ _ (v 2)(v 3));[apply under,here_rule|apply here_rule|apply under,under,here_rule].
 - intros n v;apply(move_row _ _ _ (v 0)(v 1));[apply eq_sym_rule,under,here_rule|apply eq_sym_rule,here_rule|apply under,under,here_rule].
Qed.
Lemma at_member {n} G (v:nat->term n) i r
 (all_rows:derives G(read v same))(nm:derives G(name i r)):
 derives G(read(set(set v 4 i)5 r)(rows 2 3 0 1 4 5)).
Proof.
 pose(P:=arr(named 4 5)(rows 2 3 0 1 4 5)).
 pose proof(universal_elim _ _ (read(up v 4)(all 5 P)) i all_rows)as first;rewrite inst in first.
 pose proof(universal_elim _ _ (read(up(set v 4 i)5)P) r first)as second;rewrite inst in second;exact(use second nm).
Qed.
Definition entails {n}(P Q:formula n):=neg(implication(implication P Q)(neg(implication Q P))).
Lemma distinguish {n} G a b (ne:a<>b)(cl:@derives n G(Virtual.closed Stopped.law)):
 let i:=difference a b in let index:=@numeral n i in let level:=@numeral n (rk i) in
 derives G(name index level) *
 derives G(neg(entails(Graphs.member index level(num a)(num(rk a)))
                      (Graphs.member index level(num b)(num(rk b)))))%type.
Proof.
 intros i index level;split;[apply Standard.admitted,cl|apply implication_intro].
 pose(P:=Graphs.member index level(num a)(num(rk a))).
 pose(Q:=Graphs.member index level(num b)(num(rk b))).
 match goal with |-derives (?M::?J)_=>pose(ag:=here_rule J M)end.
 eapply implication_elim;[exact ag|]. apply implication_intro,implication_intro.
 pose proof(different_bit a b ne)as diff;fold i in diff.
 destruct(Nat.testbit a i)eqn:A,(Nat.testbit b i)eqn:B;try congruence.
 - eapply implication_elim;[apply (absent_edge _ i b);unfold AppendixA.FiniteCodes.member;congruence|].
   eapply implication_elim;[apply under,here_rule|apply present_edge,A].
 - eapply implication_elim;[apply (absent_edge _ i a);unfold AppendixA.FiniteCodes.member;congruence|].
   eapply implication_elim;[apply here_rule|apply present_edge,B].
Qed.

Lemma move_at {n} G (v:nat->term n) i r b k
 (eq:derives G(equal(v 0)b))(er:derives G(equal(v 1)k))
 (all_rows:derives G(read v same))(nm:derives G(name i r)):
 derives G(entails (Graphs.member i r(v 2)(v 3))(Graphs.member i r b k)).
Proof.
 pose proof(at_member _ v i r all_rows nm)as known.
 pose(P:=Graphs.member i r(v 2)(v 3)).
 pose(F:=entails(Graphs.member(trename fsucc i)(trename fsucc r)(trename fsucc(v 2))(trename fsucc(v 3)))(Graphs.member(trename fsucc i)(trename fsucc r)(variable (@fzero n))(trename fsucc(v 1)))).
 pose(Q:=entails(Graphs.member(trename fsucc i)(trename fsucc r)(trename fsucc(v 2))(trename fsucc(v 3)))(Graphs.member(trename fsucc i)(trename fsucc r)(trename fsucc b)(variable (@fzero n)))).
 assert(fi:forall t,instantiate F t=entails P(Graphs.member i r t(v 1))).
 { intro;unfold instantiate,F,entails,neg;cbn [fsubst tsubst fin_match];
   rewrite !Language.edge_sub,!instance_shift_term;reflexivity. }
 assert(qi:forall t,instantiate Q t=entails P(Graphs.member i r b t)).
 { intro;unfold instantiate,Q,entails,neg;cbn [fsubst tsubst fin_match];
   rewrite !Language.edge_sub,!instance_shift_term;reflexivity. }
 change(derives G(entails P(Graphs.member i r b k))).
 rewrite <-(qi k);apply(equality_replace _ _ Q (v 1) k);[exact er|rewrite qi].
 rewrite <-(fi b);apply(equality_replace _ _ F (v 0) b);[exact eq|rewrite fi;exact known].
Qed.

Lemma one_direction {n} G a (b k:term n)(cl:derives G(Virtual.closed Stopped.law))
 (nm:derives G(name b k)):
 let v:=env(num a)(num(rk a))b k in derives G(read v same)->derives G(equal(num a)b).
Proof.
 intros v all_rows.
 assert(known:derives G(name(num a)(num(rk a))))by apply Standard.admitted,cl.
 pose proof(rank_agree G v known nm all_rows)as eq_rank.
 change(derives G(equal(num(rk a))k))in eq_rank.
 pose(bound:=replace_name G (set empty 1 b) 0 (Le(V 1)(V 0)) k(num(rk a))
   (eq_sym_rule _ _ _ eq_rank)(band_bound _ b k nm)).
 apply(bound_cases _ (rk a)b);[exact bound|intros y _].
 destruct(Nat.eq_dec a y)as[<-|different];[apply eq_sym_rule,here_rule|apply source_ex_falso].
 match goal with |-derives (?M::?J)_=>pose(eq:=here_rule J M)end.
 pose(F:=Graphs.band (@variable (S n) fzero)(trename fsucc k)).
 assert(fi:forall t,instantiate F t=Graphs.band t k)by(intro;unfold instantiate,F;rewrite Language.band_sub,instance_shift_term;reflexivity).
 assert(yk:derives(equal b(num y)::G)(equal k(num(rk y)))).
 { apply Numerals.decode;rewrite <-(fi(num y));apply(equality_replace _ _ F b _);[exact eq|rewrite fi;apply under;exact(lhs(lhs(lhs nm)))]. }
 destruct(distinguish (equal b(num y)::G) a y different(under _ _ _ cl))as[w apart].
 eapply implication_elim;[exact apart|]. exact(move_at _ v _ _ _ _ eq yk (under _ _ _ all_rows) w).
Qed.
Definition literal {n} (a h b k:term n) :=
 Hierarchy.interpret (env a h b k)
 (HierarchyTest.Language.translate 4 (@HierarchyTest.Language.push _ (V 2,V 3)(@HierarchyTest.Language.push _ (V 0,V 1) HierarchyTest.Language.origin))
    (Theories.extensionality_formula (HierarchyTest.Language.H.Var 0)(HierarchyTest.Language.H.Var 1))).
Theorem one_standard {n} G a (b k:term n)(cl:derives G(Virtual.closed Stopped.law))
 (nm:derives G(name b k)):derives G(literal(num a)(num(rk a))b k).
Proof.
 pose(v:=env(num a)(num(rk a))b k). change(derives G(read v Ranks.law)).
 assert(fwd:derives G(read v(arr identity same)))by(exact(weakening _ _(ident_rows n v) G(fun B h=>False_ind _ h))).
 assert(back:derives G(read v(arr same identity))).
 { apply implication_intro. pose(rows:=here_rule G(read v same)).
   pose(id:=one_direction _ a b k (under _ _ _ cl)(under _ _ _ nm) rows).
   change(derives (read v same::G) (neg(implication(equal(num a)b)(neg(equal(num(rk a))k))))).
   apply implication_intro;match goal with |-derives (?M::?J)_=>pose(no:=here_rule J M)end.
   eapply implication_elim;[exact(use no(under _ _ _ id))|].
   eapply Objects.same_rank;[apply Standard.admitted;apply under,under;exact cl|apply under,under;exact nm|apply under;exact id]. }
 apply implication_intro;match goal with |-derives (?M::?J)_=>pose(no:=here_rule J M)end.
 exact(use(use no(under _ _ _ fwd))(under _ _ _ back)).
Qed.
Print Assumptions distinguish.
Print Assumptions one_standard.
