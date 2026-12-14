(** Spend one common interval certificate on two independent code values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From UniformLogic Require StandardCapacity.
From UniformTarget Require Cut.
From ClosedCut Require Stopped.
From ModelChoice Require Virtual.
From Algebraic Require Selection.
From RankCut Require Arithmetic Kernel.
From RankExt Require Import Prefix Trace.
From RankExt Require Gate Bridge Endpoint Ranks.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation use x y := (implication_elim _ _ _ _ x y).
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).

Lemma specialize {n} G (e:nat->term n) i p (t:derives G(fm e(All i p))):derives G(fm e p).
Proof. pose proof(all_read _ e i p (e i)t)as H.
 assert(E:fm(set e i(e i))p=fm e p)by(apply fm_ext;intro j;unfold set;destruct(Nat.eqb_spec j i);subst;reflexivity).
 now rewrite E in H. Qed.

Definition baggage s:=Both Gate.laws(Both same_bits(Both(Le(N 0)cap)
 (if s:bool then trace false else exists_trace true))).
Lemma open_tables s (run:forall n G (e:nat->term n),
 derives G(fm e(baggage s))->derives G(fm e(trace s))->derives G(equal(e 16)(e 17))):
 forall n G(e:nat->term n),derives G(fm e(baggage s))->derives G(fm e(exists_trace s))->derives G(equal(e 16)(e 17)).
Proof. intros n G e pack some.
 eapply implication_elim;[|exact pack]. eapply existential_elim;[exact some|].
 eapply existential_elim;[apply here_rule|].
 cbn [frename];rewrite !StandardCapacity.weaken_fm;apply implication_intro.
 pose(u:=up(up e(column s))(payload s)).
 pose(v:=StandardCapacity.raised(StandardCapacity.raised e)).
 assert(eqpack:fm v(baggage s)=fm u(baggage s)).
 { apply Cut.fm_free;intros i hit;unfold u,v,StandardCapacity.raised,up,set.
   destruct(Nat.eqb_spec i(payload s));subst;[destruct s;discriminate hit|].
   destruct(Nat.eqb_spec i(column s));subst;[destruct s;discriminate hit|reflexivity]. }
 match goal with |-derives (?M::?R::?J)_=>pose proof(here_rule (R::J) M)as B;pose proof(under _ _ M(here_rule J R))as T end.
 match goal with |-derives ?J _=>pose(B2:=eq_rect _ (derives J) B _ eqpack)end.
 pose proof(run _ _ u B2 T)as done. destruct s;exact done.
Qed.
Lemma compare {n} G (e:nat->term n)(laws:derives G(fm e Gate.arithmetic))
 (left:derives G(less_equal(e 16)(e 25)))(right:derives G(less_equal(e 17)(e 25)))
 (base:derives G(less_equal zero(e 25)))(bits:derives G(fm e same_bits)):derives G(equal(e 16)(e 17)).
Proof.
 refine(open_tables false _ n G e _ _);[|apply conjunction_intro;[exact(lhs laws)|apply conjunction_intro;[exact bits|apply conjunction_intro;[exact base|]]]|].
 - intros m J v B L. refine(open_tables true _ m J v _ _);[|apply conjunction_intro;[exact(lhs B)|apply conjunction_intro;[exact(lhs(rhs B))|apply conjunction_intro;[exact(lhs(rhs(rhs B)))|exact L]]]|exact(rhs(rhs(rhs B)))].
   intros o D u A R. apply(recover _ u);[exact(lhs(rhs(rhs A)))|exact(rhs(rhs(rhs A)))|exact R| |exact(lhs(rhs A))].
   apply(specialize _ _ 24), (specialize _ _ 23),(specialize _ _ 22),(specialize _ _ 21);exact(lhs A).
 - exact(use(specialize G e 17 (Arr(Le(V 17)cap)(exists_trace true)) (rhs(rhs laws)))right).
 - exact(use(specialize G e 16 (Arr(Le(V 16)cap)(exists_trace false)) (lhs(rhs laws)))left).
Qed.
Theorem at_interval {n} G (v:nat->term n) c (paid:derives G(Gate.test c))
 (A:derives G(Arithmetic.name(v 2)(v 3)))(B:derives G(Arithmetic.name(v 0)(v 1)))
 (ah:derives G(less_equal(v 3)c))(bh:derives G(less_equal(v 1)c))
 (obs:derives G(Kernel.read v Ranks.same)):derives G(equal(v 2)(v 0)).
Proof.
 pose(e:=set(set(fun _=>c)16(v 2))17(v 0)).
 assert(good:derives G(Uniform.Selector.good c))by(exact(Virtual.old_good _ _ _ (ClosedCut.Carrier.underlying Selection.law _ _ (lhs paid)))).
 assert(align:fm e Gate.arithmetic=fm(fun _=>c) Gate.arithmetic).
 { apply Cut.fm_free;intros i hit;unfold e,set;destruct(Nat.eqb_spec i 17);subst;[discriminate hit|].
   destruct(Nat.eqb_spec i 16);subst;[discriminate hit|reflexivity]. }
 assert(rows:Kernel.read(Endpoint.env(e 16)(v 3)(e 17)(v 1))Ranks.same=Kernel.read v Ranks.same).
 { apply Kernel.agree;intros [|[|[|[|[|[|i]]]]]] hit;try reflexivity;discriminate hit. }
 refine(compare G e _ _ _ _ _).
 - rewrite align;exact(rhs(rhs(rhs paid))).
 - exact(Cut.below_twice _ c _ _ good ah(Endpoint.band_bound _ _ _ A)).
 - exact(Cut.below_twice _ c _ _ good bh(Endpoint.band_bound _ _ _ B)).
 - exact(lhs(rhs paid)).
 - apply(Bridge.observations G e (v 3)(v 1));[exact(Gate.accounted_at _ _ _ _ paid A ah)|exact(Gate.accounted_at _ _ _ _ paid B bh)|rewrite rows;exact obs].
Qed.
Print Assumptions compare.
Print Assumptions at_interval.
