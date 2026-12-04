(** Local arithmetic for a single interval. The induction instance ranges
    over four arbitrary CRT parameters and contains no set or bit predicate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From UniformTarget Require Cut.
From GenRule Require Rule.
From ClosedCut Require Stopped.
From ModelChoice Require Virtual Choice.
From Algebraic Require Selection.
From HierarchyTest Require Numerals Language.
From RankCut Require Arithmetic Standard Names.
From RankExt Require Import Prefix Trace Bridge Coverage.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation lift := (trename fsucc).
Local Notation "'num' x" := (numeral x) (at level 10).
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Definition laws:=All 21(All 22(All 23(All 24 induction))).
Definition arithmetic:=Both laws(Both(within 16 cap(exists_trace false))(within 17 cap(exists_trace true))).
Definition end_test {n}(a h c:term n):=implication(Arithmetic.shape a h)(accounted a h c).
Definition each_rank {n}(a c:term n):=universal(implication(less_equal v0(lift c))(end_test(lift a)v0(lift c))).
Definition digits {n}(c:term n):=universal(implication(less_equal v0(lift c))(each_rank v0(lift c))).
Definition test {n}(c:term n):=conjunction(Arithmetic.K c)
 (conjunction(less_equal zero c)(conjunction(digits c)(fm(fun _=>c)arithmetic))).
Definition range {n}(h:term n):=existential(conjunction(test v0)(less_equal(lift h)v0)).
Definition name {n}(a h:term n):=conjunction(Arithmetic.name a h)(range h).
Lemma end_sub {n m}(f:Fin n->term m)a h c:fsubst f(end_test a h c)=end_test(tsubst f a)(tsubst f h)(tsubst f c).
Proof. unfold end_test;cbn [fsubst];now rewrite Arithmetic.shape_sub,acc_sub. Qed.
Lemma rank_sub {n m}(f:Fin n->term m)a c:fsubst f(each_rank a c)=each_rank(tsubst f a)(tsubst f c).
Proof. unfold each_rank;cbn [fsubst tsubst fin_match lift_sub];now rewrite end_sub,!Uniform.Language.lift_tm. Qed.
Lemma digits_sub {n m}(f:Fin n->term m)c:fsubst f(digits c)=digits(tsubst f c).
Proof. unfold digits;cbn [fsubst tsubst fin_match lift_sub];now rewrite rank_sub,!Uniform.Language.lift_tm. Qed.
Lemma test_sub {n m}(f:Fin n->term m)c:fsubst f(test c)=test(tsubst f c).
Proof. unfold test;cbn [fsubst tsubst];rewrite Arithmetic.K_sub,digits_sub;f_equal;f_equal;f_equal;apply fm_sub;reflexivity. Qed.
Lemma range_sub {n m}(f:Fin n->term m)h:fsubst f(range h)=range(tsubst f h).
Proof. unfold range;cbn [fsubst tsubst fin_match lift_sub];now rewrite test_sub,Uniform.Language.lift_tm. Qed.
Lemma name_sub {n m}(f:Fin n->term m)a h:fsubst f(name a h)=name(tsubst f a)(tsubst f h).
Proof. unfold name;cbn [fsubst];now rewrite Arithmetic.name_sub,range_sub. Qed.
Lemma range_ren {n m}(f:Fin n->Fin m)(h:term n):frename f(range h)=range(trename f h).
Proof. rewrite <-(Rule.variable_formulas _ _ f _ (fun i=>@eq_refl _ (variable(f i)))),
 range_sub,(Rule.variable_terms f _ (fun _=>eq_refl));reflexivity. Qed.
Lemma finite_arithmetic {n} G c:@derives n G(fm(fun _=>num c)arithmetic).
Proof.
 apply conjunction_intro.
 - apply universal_intro,universal_intro,universal_intro,universal_intro.
   apply(numeric_induction _ _ c);unfold up,set;cbn;now rewrite !rename_numeral.
 - apply conjunction_intro;[apply (bounded_intro(fun _=>c)16 25 _ ltac:(discriminate))|
   apply(bounded_intro(fun _=>c)17 25 _ ltac:(discriminate))];intros a fit;apply allocate;exact fit.
Qed.
Lemma numeric_end {n} G a h c (cl:@derives n G(Virtual.closed Stopped.law)):derives G(end_test(num a)(num h)(num c)).
Proof. apply implication_intro;destruct(PeanoNat.Nat.eq_dec h(HierarchyTest.Readback.rank a))as[->|ne].
 - apply Coverage.interval,under,cl.
 - apply source_ex_falso;eapply implication_elim;[exact(theory _ _ _ (ax_neq _ _ ne))|].
   apply Numerals.decode;eapply conjunction_left,here_rule.
Qed.
Lemma any_rank {n} G a c (cl:@derives n G(Virtual.closed Stopped.law)):derives G(each_rank(num a)(num c)).
Proof. eapply implication_elim;[|exact cl];apply implication_intro,universal_intro,implication_intro;rewrite !rename_numeral.
 pose(F:=end_test(num a)(@variable (S(S n)) fzero)(num c)).
 assert(inst:forall t,instantiate F t=end_test(num a)t(num c))by(intro;unfold instantiate,F;rewrite end_sub,!subst_numeral;reflexivity).
 rewrite <-(inst v0);apply(bound_instance _ c);[apply here_rule|intros h _;rewrite inst;apply numeric_end,under].
 change(derives (frename fsucc(Virtual.closed Stopped.law)::map(frename fsucc)G)(Virtual.closed Stopped.law));rewrite Virtual.closed_ren;apply here_rule.
Qed.
Lemma finite_digits {n} G c (cl:@derives n G(Virtual.closed Stopped.law)):derives G(digits(num c)).
Proof. eapply implication_elim;[|exact cl];apply implication_intro,universal_intro,implication_intro;rewrite !rename_numeral.
 pose(F:=each_rank(@variable (S(S n)) fzero)(num c)).
 assert(inst:forall t,instantiate F t=each_rank t(num c))by(intro;unfold instantiate,F;rewrite rank_sub,subst_numeral;reflexivity).
 rewrite <-(inst v0);apply(bound_instance _ c);[apply here_rule|intros a _;rewrite inst;apply any_rank,under].
 change(derives (frename fsucc(Virtual.closed Stopped.law)::map(frename fsucc)G)(Virtual.closed Stopped.law));rewrite Virtual.closed_ren;apply here_rule.
Qed.
Theorem standard {n} G a (cl:@derives n G(Virtual.closed Stopped.law)):
 derives G(name(num a)(num(HierarchyTest.Readback.rank a))).
Proof.
 apply conjunction_intro;[apply RankCut.Standard.admitted,cl|].
 set(c:=HierarchyTest.Readback.rank a).
 apply(existential_intro _ _ _ (num c));unfold instantiate;cbn [fsubst tsubst fin_match];rewrite test_sub,instance_shift_term.
 apply conjunction_intro;[|apply numeral_order;lia].
 apply conjunction_intro;[apply ClosedCut.Carrier.numeral_member;[apply Choice.standard|exact cl]|].
 exact (conjunction_intro _ _ _ _ (numeral_order G 0 c ltac:(lia)) (conjunction_intro _ _ _ _ (finite_digits G c cl) (finite_arithmetic G c))).
Qed.
Lemma accounted_at {n} G(a h c:term n)(t:derives G(test c))(nm:derives G(Arithmetic.name a h))
 (hf:derives G(less_equal h c)):derives G(accounted a h c).
Proof.
 assert(g:derives G(Uniform.Selector.good c))by(exact(Virtual.old_good _ _ _ (ClosedCut.Carrier.underlying Selection.law _ _ (lhs t)))).
 pose(af:=Cut.below_twice G c h a g hf (Endpoint.band_bound _ a h nm)).
 pose proof(universal_elim _ _ _ a(lhs(rhs(rhs t))))as outer;unfold instantiate in outer;cbn [fsubst tsubst fin_match]in outer;
 rewrite rank_sub,!instance_shift_term in outer.
 pose proof(universal_elim _ _ _ h(implication_elim _ _ _ _ outer af))as inner;unfold instantiate in inner;
 cbn [fsubst tsubst fin_match]in inner;rewrite end_sub,!instance_shift_term in inner.
 exact(implication_elim _ _ _ _ (implication_elim _ _ _ _ inner hf)(lhs(lhs nm))).
Qed.
Print Assumptions standard.
Print Assumptions accounted_at.
