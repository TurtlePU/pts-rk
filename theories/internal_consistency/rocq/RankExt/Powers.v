(** Negative bit tests must exclude every possible table code. Read the
    doubling row by induction on the standard exponent, leaving both table
    parameters and every intermediate arithmetic value as object variables. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates GroundLogic.
From UniformLogic Require CarrierTest StandardCapacity.
From HierarchyTest Require Graphs.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Local Abbreviation mp x y := (implication_elim _ _ _ _ x y).
Local Abbreviation double := (fun a b:expr=>Eq b(Plus a a)).
Definition table := Both (functional 6 7 8 power (V 1))
 (Both(power(N 0)(N 1))(Both(power(V 0)(V 1))(increment power double (V 0)(V 1)))).
Definition facts := Both table (Le(N 1)(V 1)).
Definition state i := Both facts (Both(Le(N i)(V 1))(Both(Le(V 20)(V 1))
 (Both(Le(N i)(V 0))(power(N i)(V 20))))).
Local Abbreviation edge := CarrierTest.edge.
Lemma row_at {n}(e:nat->term n)i : fm e(power(N i)(V 20))=edge(e 2)(e 3)(numeral i)(e 20).
Proof. exact(StandardCapacity.row_at e true i). Qed.
Lemma read_at i : forall n (e:nat->term n) G,
 derives G(fm e(state i))->derives G(equal(e 20)(numeral(2^i))).
Proof.
 induction i as [|i ih]; intros n e G data.
 - eapply(CarrierTest.single G e true zero (e 20)(numeral 1)).
   + exact(lhs(lhs(lhs data))).
   + exact(lhs(rhs data)).
   + exact(lhs(rhs(rhs data))).
   + exact(rhs(lhs data)).
   + exact (eq_rect _ (derives G) (rhs(rhs(rhs(rhs data)))) _ (row_at e 0)).
   + exact(lhs(rhs(lhs(lhs data)))).
 - pose(step:=Both(power(V 6)(V 7))(Both(power(Next(V 6))(V 8))(double(V 7)(V 8)))).
   pose(reply:=witness 7(V 1)(witness 8(V 1)step)).
   pose(test:=Arr(Le(V 6)(V 0))(Arr(Not(Eq(V 6)(V 0)))reply)).
   pose(call:=all_read G e 6 test (numeral i) (rhs(rhs(rhs(lhs(lhs data)))))).
   pose(top:=lhs(rhs(rhs(rhs data)))).
   pose(request:=mp(mp call(StandardCapacity.prefix G _ (S i)i ltac:(lia) top))
      (StandardCapacity.proper G _ i top)).
   change(derives G(fm e(Eq(V 20)(N(2^S i))))).
   eapply(StandardCapacity.two_fresh G (fm e(state(S i))) _ _ _ request data).
   intros D packed X witnesses;rewrite !StandardCapacity.weaken_fm in packed|-*.
   pose(u:=StandardCapacity.raised(StandardCapacity.raised e)).
   pose(x:=@variable (S(S n))(fsucc fzero));pose(y:=@variable (S(S n))fzero).
   pose(index:=trename fsucc(trename fsucc(@numeral n i))).
   assert(idx:index=numeral i)by(unfold index;now rewrite !rename_numeral).
   assert(left:derives D(edge(u 2)(u 3)index x))by exact(lhs(rhs witnesses)).
   assert(right:derives D(edge(u 2)(u 3)(successor index)y))by exact(lhs(rhs(rhs witnesses))).
   rewrite idx in left,right.
   pose(ix:=StandardCapacity.prefix D (u 1)(S i)i ltac:(lia)(lhs(rhs packed))).
   pose(it:=StandardCapacity.prefix D (u 0)(S i)i ltac:(lia)(lhs(rhs(rhs(rhs packed))))).
   assert(previous:derives D(equal x(numeral(2^i)))).
   { apply(ih _ (set u 20 x) D);apply conjunction_intro;[exact(lhs packed)|].
     apply conjunction_intro;[exact ix|]. apply conjunction_intro;[exact X|].
     apply conjunction_intro;[exact it|rewrite row_at;exact left]. }
   assert(same:derives D(equal(u 20)y)).
   { apply(CarrierTest.single D u true (numeral(S i)));try exact right.
     - exact(lhs(lhs(lhs packed))).
     - exact(lhs(rhs packed)).
     - exact(lhs(rhs(rhs packed))).
     - exact(lhs witnesses).
     - exact (eq_rect _ (derives D) (rhs(rhs(rhs(rhs packed)))) _ (row_at u (S i))). }
   pose(doubled:=rhs(rhs(rhs witnesses))).
   pose(sum:=args D x x (numeral(2^i))(numeral(2^i))(numeral(2^i+2^i))
       addition Plus (fun _=>eq_refl) previous previous (theory _ _ _ (ax_add _ _))).
   replace (2^S i) with (2^i+2^i) by (rewrite Nat.pow_succ_r';lia).
   exact(StandardCapacity.eq_chain D _ _ _ same(StandardCapacity.eq_chain D _ _ _ doubled sum)).
Qed.

Lemma final_cell {n} G (e:nat->term n) i p
 (I:e 0=numeral i)(P:e 1=numeral p)(pos:1<=p)(fit:i<=p)
 (rows:derives G(fm e table)):derives G(equal(numeral p)(numeral(2^i))).
Proof.
 rewrite <-P;apply(read_at i n (set e 20(e 1))).
 apply conjunction_intro;[apply conjunction_intro;[exact rows|change(derives G(less_equal(numeral 1)(e 1)));rewrite P;apply numeral_order,pos]|].
 apply conjunction_intro;[change(derives G(less_equal(numeral i)(e 1)));rewrite P;apply numeral_order,fit|].
 apply conjunction_intro;[change(derives G(less_equal(e 1)(e 1)));rewrite P;apply numeral_order;lia|].
 apply conjunction_intro;[change(derives G(less_equal(numeral i)(e 0)));rewrite I;apply numeral_order;lia|].
 rewrite row_at. change(derives G(edge(e 2)(e 3)(numeral i)(e 1))).
 rewrite <-I;exact(lhs(rhs(rhs rows))).
Qed.

Lemma reject_table v (bad:v 1<>2^(v 0)):rejects v Graphs.power_table.
Proof.
 destruct(Nat.le_gt_cases 1(v 1))as[pos|wrong];[|apply refutes_l,le_no,wrong].
 destruct(Nat.le_gt_cases(v 0)(v 1))as[fit|wrong];[|apply refutes_r,refutes_l,le_no,wrong].
 intros n G;apply implication_intro.
 eapply existential_elim;[exact(rhs(rhs(here_rule G(fm(names v)Graphs.power_table))))|].
 eapply existential_elim;[apply here_rule|].
 eapply implication_elim;[exact(theory _ _ _ (ax_neq _ _ bad))|].
 apply(final_cell _ (up(up(@names n v)2)3) (v 0)(v 1));try assumption;try apply here_rule;
 unfold up,set,names;cbn;now rewrite !rename_numeral.
Qed.
Print Assumptions reject_table.
