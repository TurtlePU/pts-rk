(** Every standard initial interval supplies its arithmetical certificates,
    including at arbitrary object-language variables bounded by its numeral. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From Uniform Require Standard.
From UniformTest Require Order.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Numerals Readback Standard.
From RankWitness Require StandardMember StandardBits.
From ClosedCut Require Stopped Carrier.
From Algebraic Require Selection.
From ModelChoice Require Virtual Choice.
From RankCut Require Import Arithmetic.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'num' x" := (numeral x) (at level 10).
Local Abbreviation v0 := (variable fzero).
Local Abbreviation lift := (trename fsucc).
Local Abbreviation rank := Readback.rank.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Lemma coord {n} G a:@derives n G(coordinate(num a)(num(rank a))).
Proof. apply conjunction_intro;[apply conjunction_intro;apply Numerals.encode;
 [apply Standard.hull_total|eapply Standard.complete_rank,Standard.hull_total]|
 apply Numerals.admitted;apply Uniform.Standard.all_standard]. Qed.
Lemma power_at {n} G j:@derives n G(power(num j)(num(2^j))).
Proof. pose(v:=set(fun _=>j)1(2^j));pose proof(StandardBits.power_ground v eq_refl n G)as P.
 unfold power;eapply eq_ind_r;[exact P|apply fm_ext;intro i;unfold names,v,set;destruct(i=?1);reflexivity]. Qed.
Lemma high {n} G a (pos:0<a):@derives n G(digit(num a)(num(Nat.log2 a))).
Proof. set(j:=Nat.log2 a);set(p:=2^j).
 pose proof(Nat.log2_spec a pos)as bounds;fold j in bounds;change (p<=a<p+(p+0)) in bounds.
 apply conjunction_intro;[|apply StandardBits.bit_ground,Nat.bit_log2;lia].
 apply(existential_intro _ _ _ (num p));unfold instantiate;cbn [fsubst tsubst fin_match];
 rewrite power_sub,lt_sub,!instance_shift_term.
 apply conjunction_intro;[apply power_at|apply conjunction_intro;[apply numeral_order;lia|]].
 pose(F:=Order.member(num a)(variable (@fzero n))).
 assert(inst:forall t,instantiate F t=Order.member(num a)t)by(intro;unfold instantiate,F;rewrite lt_sub,subst_numeral;reflexivity).
 change(derives G(Order.member(num a)(addition(num p)(num p)))). rewrite <-(inst (addition(num p)(num p)));apply(equality_replace _ _ F (num(p+p)) _);
 [apply eq_sym_rule,theory,ax_add|rewrite inst;apply(Order.named_member _ _ a);[apply equality_refl|lia]]. Qed.
Lemma fixed_at {n} G (k:term n)i (eqn:derives G(equal k(num i)))(b:derives G(Graphs.band k k)):
 derives G(equal(num i)(num(rank i))).
Proof. apply Numerals.decode. pose(F:=Graphs.band (@variable (S n) fzero)(@variable (S n) fzero)).
 assert(inst:forall t,instantiate F t=Graphs.band t t)by(intro;unfold instantiate,F;rewrite HierarchyTest.Language.band_sub;reflexivity).
 rewrite <-(inst(num i));apply(equality_replace _ _ F k _);[exact eqn|rewrite inst;exact b]. Qed.
Lemma prev {n} G a (pos:0<a):@derives n G(floor(num(rank(Nat.log2 a)))(num(rank a))).
Proof. apply conjunction_intro.
 - apply(Order.named_member _ _ (rank(Nat.log2 a)));[apply equality_refl|].
   exact(proj1(proj1(Readback.tier_member _ _)(Nat.bit_log2 a ltac:(lia)))).
 - apply universal_intro,implication_intro,implication_intro;rewrite !rename_numeral.
   eapply(StandardMember.predecessors _ v0 (rank a));[apply under,here_rule|intros i fit].
   destruct(Nat.eq_dec i(rank i))as[fixed|apart].
   + eapply Order.replace_left;[apply here_rule|apply numeral_order].
     rewrite fixed at 1;apply(proj2(StandardMember.native a i ltac:(lia))).
   + apply source_ex_falso;eapply implication_elim;[exact(theory _ _ _ (ax_neq _ _ apart))|].
     apply(fixed_at _ v0 i);[apply here_rule|apply under,here_rule].
Qed.
Definition inner {n}(c a h:term n):=implication(shape a h)(implication(neg(equal h zero))(record c a h)).
Lemma inner_sub {n m}(f:Fin n->term m)c a h:
 fsubst f(inner c a h)=inner(tsubst f c)(tsubst f a)(tsubst f h).
Proof. unfold inner,neg;cbn [fsubst tsubst];now rewrite shape_sub,record_sub. Qed.
Lemma finite_record {n} G c a h (fit:h<=c):@derives n G(inner(num c)(num a)(num h)).
Proof. apply implication_intro,implication_intro.
 destruct(Nat.eq_dec h(rank a))as[->|apart];[|apply source_ex_falso;eapply implication_elim;
 [exact(theory _ _ _ (ax_neq _ _ apart))|apply Numerals.decode;apply under;eapply conjunction_left;apply here_rule]].
 destruct a as[|a];[apply source_ex_falso;eapply implication_elim;[apply here_rule|apply equality_refl]|].
 set(A:=S a);set(j:=Nat.log2 A).
 assert(bit:FiniteCodes.member j A)by(apply Nat.bit_log2;unfold A;lia).
 pose proof(proj1(proj1(Readback.tier_member _ _)bit))as small.
 assert(ja:j<=rank j).
 { destruct(Standard.hull_total j)as[i [[lo hi] eqn]];change (S(rank j)=FiniteCodes.tower(S i))in eqn;lia. }
 unfold record.
 apply(existential_intro _ _ _ (num j));unfold instantiate;cbn [fsubst];rewrite record_at_sub;
 cbn [tsubst lift_sub fin_match];rewrite !lift_tm,!instance_shift_term.
 apply(existential_intro _ _ _ (num(rank j)));unfold instantiate;rewrite record_at_sub,!instance_shift_term;
 cbn [tsubst fin_match];rewrite ?subst_numeral.
 apply conjunction_intro;[apply numeral_order;unfold A in *;lia|].
 apply conjunction_intro;[apply numeral_order;unfold A in *;lia|].
 apply conjunction_intro;[apply coord|apply conjunction_intro;[apply high|apply prev];unfold A;lia].
Qed.
Lemma at_bounds {n} G c (a h:term n)(af:derives G(less_equal a(num c)))(hf:derives G(less_equal h(num c))):
 derives G(inner(num c)a h).
Proof.
 pose(F:=inner(num c)v0(lift h)).
 assert(inst:forall t,instantiate F t=inner(num c)t h)by(intro;unfold instantiate,F;rewrite inner_sub,subst_numeral,instance_shift_term;reflexivity).
 rewrite <-(inst a);apply(bound_instance _ c);[exact af|intros i _;rewrite inst].
 pose(U:=inner(num c)(num i)(@variable (S n) fzero)).
 assert(onu:forall t,instantiate U t=inner(num c)(num i)t)by(intro;unfold instantiate,U;rewrite inner_sub,!subst_numeral;reflexivity).
 rewrite <-(onu h);apply(bound_instance _ c);[exact hf|intros j fit;rewrite onu;apply finite_record,fit]. Qed.
Theorem checked_interval {n} G c:@derives n G(check(num c)).
Proof. apply universal_intro,implication_intro,universal_intro,implication_intro.
cbn [map frename];rewrite !rename_numeral;apply at_bounds;[apply under,here_rule|apply here_rule]. Qed.
Theorem admitted {n} G (cl:@derives n G(Virtual.closed Stopped.law)) a:
 derives G(name(num a)(num(rank a))).
Proof. apply conjunction_intro;[apply coord|].
 apply(existential_intro _ _ _ (num(Nat.max a(rank a))));unfold instantiate;rewrite fits_sub,!instance_shift_term.
 apply conjunction_intro;[apply conjunction_intro|apply conjunction_intro].
 - apply ClosedCut.Carrier.numeral_member;[apply Choice.standard|exact cl].
 - apply checked_interval.
 - apply numeral_order,Nat.le_max_l.
 - apply numeral_order,Nat.le_max_r. Qed.
Print Assumptions checked_interval.
Print Assumptions admitted.
