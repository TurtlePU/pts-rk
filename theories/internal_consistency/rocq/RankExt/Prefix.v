(** Compare two binary quotient tables by descending index. The induction
    instance mentions CRT entries only. Its table parameters may be arbitrary
    R elements, even in the proof for a numeral interval. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates GroundLogic.
From HierarchyTest Require Graphs.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation use x y := (implication_elim _ _ _ _ x y).
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Definition cap:=V 25.
Definition number (right:bool):=if right then V 17 else V 16.
Definition entry (right:bool):=if right then row(V 23)(V 24) else row(V 21)(V 22).
Definition common i := witness 26 cap (Both(entry false i(V 26))(entry true i(V 26))).
Definition descent := within 0 cap (Arr(Not(Eq(V 0)cap))(Arr(common(Next(V 0)))(common(V 0)))).
Definition induction := Arr(common cap)(Arr descent(common(N 0))).
Definition bit_at a := witness 1 a (Both Graphs.power_table
 (witness 14 a(witness 15 a(Both(Le(Next(V 15))(V 1))
 (Eq a(Plus(Times(Next(Plus(V 14)(V 14)))(V 1))(V 15))))))).
Definition parity side := bit_at(number side).
Lemma parity_raw {n}(e:nat->term n)s :
 fm e(parity s)=Graphs.bit(e 0)(tm e(number s)).
Proof. destruct s;reflexivity. Qed.
Definition twice:=Plus(V 27)(V 27).
Definition point side x := Both (Le x cap)(entry side (V 0) x).
Definition transition side := Both
 (Arr(parity side)(point side (Next twice)))
 (Arr(Not(parity side))(point side twice)).
Definition lower side := within 0 cap (Arr(Not(Eq(V 0)cap))
 (within 27 cap(Arr(entry side (Next(V 0))(V 27))(transition side)))).
Definition last side := within 26 cap (Arr(entry side (N 0)(V 26))(Eq(V 26)(number side))).
Definition trace side := Both(entry side cap(N 0))(Both(last side)(lower side)).
Definition same_bits := within 0 cap (Both (Arr(parity false)(parity true))(Arr(parity true)(parity false))).

(** All variable substitutions in the comparison step leave the four table
    parameters, inputs and cap fixed. *)
Lemma common_at {n}(e:nat->term n)i:
 fm e(common(N i))=fm(set e 0(numeral i))(common(V 0)).
Proof. unfold common,entry,row,witness,factor,index;cbn [fm tm];unfold up,set;cbn;
 now rewrite !rename_numeral. Qed.
Lemma common_next {n}(e:nat->term n)i:
 fm e(common(N(S i)))=fm(set e 0(numeral i))(common(Next(V 0))).
Proof. rewrite common_at. reflexivity. Qed.
Lemma numeric_induction {n} G (e:nat->term n)c (size:e 25=numeral c):
 derives G(fm e induction).
Proof.
 apply implication_intro,implication_intro.
 match goal with |-derives (?M::?J)_=>pose(step:=here_rule J M)end.
 match goal with |-derives (?M::?B::?J)_=>pose(start:=under (B::J) B M(here_rule J B))end.
 assert(top:fm e(common cap)=fm e(common(N c))).
 { unfold common,entry,row,witness,factor,index;cbn [fm tm];unfold up,set;cbn;rewrite size,!rename_numeral;reflexivity. }
 pose(started:=eq_rect _ (derives(fm e descent::fm e(common cap)::G)) start _ top).
 assert(walk:forall j,j<=c->derives(fm e descent::fm e(common cap)::G)(fm e(common(N(c-j))))).
 { intro j;induction j as [|j ih];intro small;[replace (c-0) with c by lia;exact started|].
   set(i:=c-S j);assert(S i=c-j)as next by(unfold i;lia).
   pose(test:=Arr(Not(Eq(V 0)cap))(Arr(common(Next(V 0)))(common(V 0)))).
   pose(call:=all_read _ e 0 (Arr(Le(V 0)cap)test)(numeral i) step).
   assert(fit:derives(fm e descent::fm e(common cap)::G)(less_equal(numeral i)(e 25)))by(rewrite size;apply numeral_order;unfold i;lia).
   assert(apart:derives(fm e descent::fm e(common cap)::G)(neg(equal(numeral i)(e 25))))by(rewrite size;apply theory,ax_neq;unfold i;lia).
   rewrite common_at;apply (implication_elim _ _ _ _ (use(use call fit)apart)).
   change(derives (fm e descent::fm e(common cap)::G)(fm(set e 0(numeral i))(common(Next(V 0)))));rewrite <-common_next,next;apply ih;lia. }
 pose proof(walk c (Nat.le_refl c))as endrow;rewrite Nat.sub_diag in endrow;exact endrow.
Qed.

From UniformLogic Require Branch StandardCapacity.
Definition agree_bits:=Both(Arr(parity false)(parity true))(Arr(parity true)(parity false)).
Definition work:=Both(trace false)(Both(trace true)same_bits).
Definition changed side:=within 27 cap(Arr(entry side(Next(V 0))(V 27))(transition side)).
Definition carry b:=if (b:bool) then Next twice else twice.
Lemma write_point {n} G (e:nat->term n) bit
 (t:=carry bit)
 (left:derives G(fm e(point false t)))(right:derives G(fm e(point true t))):
 derives G(fm e(common(V 0))).
Proof.
 destruct bit;unfold t,carry in *. all:
 apply(ex_write _ _ 26 _ (tm e t)),conjunction_intro;[exact(lhs left)|].
 all:apply conjunction_intro;[exact(rhs left)|exact(rhs right)].
Qed.
Lemma choose_step {n} G (e:nat->term n)(a:derives G(fm e(transition false)))
 (b:derives G(fm e(transition true)))(same:derives G(fm e agree_bits)):
 derives G(fm e(common(V 0))).
Proof.
 apply (Branch.cases G (fm e(parity false))).
 - apply (write_point _ e true);[exact(use(under _ _ _ (lhs a))(here_rule _ _))|
   exact(use(under _ _ _ (lhs b))(use(under _ _ _ (lhs same))(here_rule _ _)))].
 - apply (write_point _ e false);[exact(use(under _ _ _ (rhs a))(here_rule _ _))|].
   eapply implication_elim;[apply under;exact(rhs b)|apply implication_intro].
   eapply implication_elim;[apply under,here_rule|exact(use(under _ _ _ (under _ _ _(rhs same)))(here_rule _ _))].
Qed.
Definition local_data:=Both(changed false)(Both(changed true)agree_bits).
Lemma descend_at {n} G (e:nat->term n)(laws:derives G(fm e local_data))
 (pre:derives G(fm e(common(Next(V 0))))):derives G(fm e(common(V 0))).
Proof.
 eapply implication_elim;[|exact laws]. eapply existential_elim;[exact pre|].
 change(frename fsucc(implication (fm e local_data)(fm e(common(V 0))))) with (implication(frename fsucc(fm e local_data))(frename fsucc(fm e(common(V 0))))).
 rewrite !StandardCapacity.weaken_fm;apply implication_intro.
 pose(u:=up e 26);pose(v:=set u 27 (u 26)).
 match goal with |-derives (?W::?M::?J)_=>pose(P:=under _ _ W(here_rule J M));pose(data:=here_rule (M::J) W)end.
 pose(stepL:=all_read _ u 27 (Arr(Le(V 27)cap)(Arr(entry false(Next(V 0))(V 27))(transition false)))(u 26)(lhs data)).
 pose(stepR:=all_read _ u 27 (Arr(Le(V 27)cap)(Arr(entry true(Next(V 0))(V 27))(transition true)))(u 26)(lhs(rhs data))).
 apply(choose_step _ v);[exact(use(use stepL(lhs P))(lhs(rhs P)))|
 exact(use(use stepR(lhs P))(rhs(rhs P)))|exact(rhs(rhs data))].
Qed.
Lemma lower_at {n} G (e:nat->term n) s (cert:derives G(fm e(trace s)))
 (inc:derives G(less_equal(e 0)(e 25)))(ne:derives G(neg(equal(e 0)(e 25)))):
 derives G(fm e(changed s)).
Proof.
 pose(call:=all_read _ e 0 (Arr(Le(V 0)cap)(Arr(Not(Eq(V 0)cap))(changed s)))(e 0)(rhs(rhs cert))).
 pose proof(use(use call inc)ne)as result.
 change (derives G(fm(set e 0(e 0))(changed s))) in result.
 assert(same:fm(set e 0(e 0))(changed s)=fm e(changed s))by(apply fm_ext;intro j;unfold set;destruct(Nat.eqb_spec j 0);subst;reflexivity).
 rewrite <-same;exact result.
Qed.
Lemma generate_descent {n} G (e:nat->term n)(laws:derives G(fm e work)):derives G(fm e descent).
Proof.
 eapply implication_elim;[|exact laws]. apply implication_intro,universal_intro,implication_intro,implication_intro,implication_intro.
 pose(u:=up e 0).
 assert(old:derives(map(frename fsucc)(fm e work::G))(fm u work)).
 { change(fm u work)with(fm(StandardCapacity.raised e)work).
   rewrite <-StandardCapacity.weaken_fm;apply here_rule. }
 match goal with |-derives (?P::?N::?I::?J)_=>
 pose(h:=under _ _ P (under _ _ N (under _ _ I old)));
 pose(inc:=under _ _ P (under _ _ N (here_rule J I)));
 pose(ne:=under _ _ P (here_rule (I::J) N));pose(before:=here_rule (N::I::J) P)end.
 apply(descend_at _ u);[|exact before].
 apply conjunction_intro;[apply(lower_at _ u false (lhs h)inc ne)|].
 apply conjunction_intro;[apply(lower_at _ u true (lhs(rhs h))inc ne)|].
 exact(use(all_read _ u 0 (Arr(Le(V 0)cap)agree_bits)(u 0)(rhs(rhs h)))inc).
Qed.

Lemma recover {n} G (e:nat->term n) (zero_ok:derives G(less_equal zero(e 25)))
 (left:derives G(fm e(trace false)))(right:derives G(fm e(trace true)))
 (desc:derives G(fm e induction))(bits:derives G(fm e same_bits)):
 derives G(equal(e 16)(e 17)).
Proof.
 assert(top:derives G(fm e(common cap))).
 { apply(ex_write _ _ 26 _ zero),conjunction_intro;[exact zero_ok|].
   apply conjunction_intro;[exact(lhs left)|exact(lhs right)]. }
 pose(data:=conjunction_intro _ _ _ _ left(conjunction_intro _ _ _ _ right bits)).
 pose(bottom:=use(use desc top)(generate_descent _ e data)).
 pose(ends:=conjunction_intro _ _ _ _ (lhs(rhs left))(lhs(rhs right))).
 eapply implication_elim;[|exact ends].
 eapply existential_elim;[exact bottom|]. apply implication_intro.
 pose(u:=up e 26).
 match goal with |-derives (?M::?P::?J)_=>pose(lastrows:=here_rule (P::J) M);pose(cell:=under _ _ M(here_rule J P))end.
 change (frename fsucc(conjunction(fm e(last false))(fm e(last true)))) with
 (conjunction(frename fsucc(fm e(last false)))(frename fsucc(fm e(last true)))) in lastrows.
 match goal with |-derives ?J _=>pose(D:=J)end.
 pose(proofL:=all_read D u 26 (Arr(Le(V 26)cap)(Arr(entry false(N 0)(V 26))(Eq(V 26)(number false))))(u 26)).
 pose(proofR:=all_read D u 26 (Arr(Le(V 26)cap)(Arr(entry true(N 0)(V 26))(Eq(V 26)(number true))))(u 26)).
 assert(L:derives D(fm u(last false)))by(change (fm u(last false)) with(fm(StandardCapacity.raised e)(last false));rewrite <-StandardCapacity.weaken_fm;exact(lhs lastrows)).
 assert(R:derives D(fm u(last true)))by(change (fm u(last true)) with(fm(StandardCapacity.raised e)(last true));rewrite <-StandardCapacity.weaken_fm;exact(rhs lastrows)).
 exact(StandardCapacity.eq_chain _ _ _ _ (eq_sym_rule _ _ _(use(use(proofL L)(lhs cell))(lhs(rhs cell))))
   (use(use(proofR R)(lhs cell))(rhs(rhs cell)))).
Qed.
Print Assumptions numeric_induction.
Print Assumptions recover.
