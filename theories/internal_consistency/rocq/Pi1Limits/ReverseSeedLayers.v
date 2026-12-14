(** Each of the five outer lifts pays for one of the five ranks used by
    the seed table.  A represented output itself pays the initial bound. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidFacts HSetoidScopedSemantics
 HNativeFullNatSyntax HFullNatGraphs.
From AppendixA Require FiniteModel.
From FiniteArithmetic Require Atoms GraphTable ZeroGraphs Addition.
From Pi1Limits Require ReverseFiniteNames ReverseFiniteLayers ReverseSmallArithmetic
 ReverseSeedAddition ReverseSeedSyntax ReverseSeedIteration ReverseSeedValues.
Import ListNotations.
Unset Implicit Arguments.
Module F:=FiniteModel.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation name := (Atoms.names k).
Local Abbreviation slot := (GraphTable.slot k).
Local Abbreviation natural := (ReverseSmallArithmetic.natural k).
Local Abbreviation fit := (ReverseFiniteNames.fits k).
Local Abbreviation named := (GraphTable.named k).
Local Abbreviation sat := (hs_template_denote M).
Definition result c z s (p:Prop) := (p -> name c z) /\ (z+(5-s)<=k -> name c z -> p).
Lemma predecessor j b (nb:name b(S j)): name(slot j)j /\ hss_successor M(slot j)b.
Proof. assert(ni:name(slot j)j) by(apply named;pose proof(fit _ _ nb);lia).
 split;[exact ni|apply(proj2(ZeroGraphs.successor_names k _ _ _ _ ni nb (fit _ _ nb)));reflexivity]. Qed.
Local Opaque h_add_interior_formula hns_nat hns_rec_apply3.
Lemma addition s : forall x y a b c,name a x -> name b y ->
 result c (x+y) s (sat [a;b;c](hns_add_stage_template s)).
Proof.
 induction s as[|s ih];intros x y a b c na nb.
 - change(result c (x+y) 0 (hs_formula_denote M (hs_slots M [a;b;c]) hns_add_seed_template)).
   unfold result,hns_add_seed_template;rewrite !F.den_and,!ReverseFiniteLayers.natural,ReverseSeedSyntax.interior_formula.
   destruct(ReverseSeedAddition.seed k a b c x y na nb)as[read make];split.
   + intros(_ & _ & _ & row);exact(read row).
   + intros room nc;split;[exact(natural a x na)|];split;[exact(natural b y nb)|];split;[exact(natural c _ nc)|];apply make;assumption.
 - unfold result,hs_template_denote;cbn [hns_add_stage_template];rewrite Addition.layer by apply hns_add_stage_scoped.
   unfold hns_add_lift;split.
   + intros(_ & _ & _ & [[empty eq]|(i & r & step & end_step & before)]).
     * apply(proj1(ZeroGraphs.empty_named k b y nb))in empty;subst y;change(c=a)in eq;subst c;now rewrite Nat.add_0_r.
     * destruct(Addition.predecessor k _ _ _ nb (fit _ _ nb)step)as[j [-> ni]].
       rewrite Nat.add_succ_r;apply(ReverseFiniteNames.successor_name k r c _ (proj1(ih x j a i r na ni)before)end_step).
   + intros room nc;split;[exact(natural a x na)|];split;[exact(natural b y nb)|];split;[exact(natural c _ nc)|].
     destruct y as[|j].
     * left;split;[apply(proj2(ZeroGraphs.empty_named k b 0 nb));reflexivity|].
       rewrite Nat.add_0_r in nc;apply F.ext;transitivity(AppendixA.FiniteCodes.ordinal x);[exact nc|symmetry;exact na].
     * right;destruct(predecessor _ _ nb)as[ni step];rewrite Nat.add_succ_r in nc.
       destruct(predecessor _ _ nc)as[nr end_step]. exists(slot j),(slot(x+j));split;[exact step|].
       split;[exact end_step|apply(proj2(ih x j _ _ _ na ni));[lia|exact nr]].
Qed.
Theorem add x y a b c (na:name a x)(nb:name b y):hfg_add M a b c <-> name c(x+y).
Proof. unfold hfg_add;rewrite hns_add_exact_syntax;destruct(addition 5 x y a b c na nb)as[read make].
 split;[exact read|intro nc;apply make;[pose proof(fit _ _ nc);lia|exact nc]]. Qed.

Lemma zero_product x y a b c (na:name a x)(nb:name b y):
 (hss_empty M c /\ (hss_empty M a \/ hss_empty M b)) <-> name c 0 /\ (x=0 \/ y=0).
Proof.
 rewrite (ZeroGraphs.empty_named k a x na),(ZeroGraphs.empty_named k b y nb);split.
 - intros [e h];split;[exact(ReverseFiniteNames.empty_name k c e)|exact h].
 - intros [nc h];split;[apply(proj2(ZeroGraphs.empty_named k _ _ nc));reflexivity|exact h].
Qed.
Lemma choose_zero x y a b c (na:name a x)(nb:name b y)(nc:name c (x*y))(z:x=0 \/ y=0):
 hss_empty M c /\ (hss_empty M a \/ hss_empty M b).
Proof. apply(proj2(zero_product x y a b c na nb));replace (x*y) with 0 in nc by nia;auto. Qed.

Local Opaque hns_mul_interior_template hns_exp_interior_template.
Lemma multiplication s: forall x y a b c,name a x->name b y->
 result c (x*y) s(sat[a;b;c](hns_mul_stage_template s)).
Proof.
 induction s as[|s ih];intros x y a b c na nb.
 - change(result c (x*y) 0 (hs_formula_denote M (hs_slots M[a;b;c])hns_mul_seed_template)).
   unfold result,hns_mul_seed_template;rewrite !F.den_and,!ReverseFiniteLayers.natural,F.den_or,F.den_and,F.den_or,!hss_empty_denote.
   rewrite (ReverseSeedIteration.interior k _ false).
   destruct(ReverseSeedValues.window k false a b c x y na nb)as[read make]. split.
   + intros(_ & _ & _ & [z|edge]);[|exact(read edge)].
     apply(proj1(zero_product x y a b c na nb))in z as[nc cases];replace(x*y)with 0 by nia;exact nc.
   + intros room nc;split;[exact(natural a x na)|];split;[exact(natural b y nb)|];split;[exact(natural c _ nc)|].
     destruct x as[|x],y as[|y];try(left;apply(choose_zero _ _ a b c na nb nc);auto;fail).
     right;apply make;[cbn [ReverseSeedValues.value];nia|exact nc].
 - unfold result;rewrite ReverseFiniteLayers.product;unfold hns_mul_lift;split.
   + intros(_ & _ & _ & [z|[_ (i & r & step & sum & before)]]).
     * apply(proj1(zero_product x y a b c na nb))in z as[nc cases];replace(x*y)with 0 by nia;exact nc.
     * destruct(Addition.predecessor k _ _ _ nb (fit _ _ nb)step)as[j [-> ni]].
       rewrite Nat.mul_succ_r;exact(proj1(add (x*j)x r a c (proj1(ih x j a i r na ni)before)na)sum).
   + intros room nc;split;[exact(natural a x na)|];split;[exact(natural b y nb)|];split;[exact(natural c _ nc)|].
     destruct x as[|x],y as[|j];try(left;apply(choose_zero _ _ a b c na nb nc);auto;fail).
     right;split;[intros e;apply(proj1(ZeroGraphs.empty_named k a _ na))in e;discriminate|].
     destruct(predecessor _ _ nb)as[ni step]. rewrite Nat.mul_succ_r in nc,room.
     pose(v:=S x*j);assert(nr:name(slot v)v)by(apply named;unfold v;lia).
     exists(slot j),(slot v);split;[exact step|];split;[exact(proj2(add v (S x) _ a c nr na)nc)|].
     apply(proj2(ih (S x) j _ _ _ na ni));[lia|exact nr].
Qed.
Theorem product x y a b c (na:name a x)(nb:name b y):hfg_mul M a b c <-> name c(x*y).
Proof. unfold hfg_mul;rewrite hns_mul_exact_syntax;destruct(multiplication 5 x y a b c na nb)as[read make].
 split;[exact read|intro nc;apply make;[pose proof(fit _ _ nc);lia|exact nc]]. Qed.

Lemma exponentiation s: forall x a c,name a x->result c (2^x) s(sat[a;c](hns_exp_stage_template s)).
Proof.
 induction s as[|s ih];intros x a c na.
 - change(result c (2^x) 0 (hs_formula_denote M (hs_slots M[a;c])hns_exp_interior_template)).
   unfold result;rewrite (ReverseSeedIteration.interior k _ true).
   destruct(ReverseSeedValues.window k true a a c x x na na)as[read make].
   split;[exact read|intros room nc;apply make;[cbn [ReverseSeedValues.value];pose proof(Nat.pow_gt_lin_r 2 x ltac:(lia));lia|exact nc]].
 - unfold result;rewrite ReverseFiniteLayers.power;unfold hns_exp_lift;split.
   + intros(_ & _ & [[empty one]|(i & r & step & sum & before)]).
     * apply(proj1(ZeroGraphs.empty_named k a x na))in empty;subst x;exact(ReverseFiniteNames.one_name k c one).
     * destruct(Addition.predecessor k _ _ _ na (fit _ _ na)step)as[j [-> ni]].
       pose proof(proj1(ih j i r ni)before)as nr;replace(2^S j)with(2^j+2^j)by(rewrite Nat.pow_succ_r';lia).
       exact(proj1(add _ _ r r c nr nr)sum).
   + intros room nc;split;[exact(natural a x na)|];split;[exact(natural c _ nc)|].
     destruct x as[|j].
     * left;split;[apply(proj2(ZeroGraphs.empty_named k a 0 na));reflexivity|].
       apply(proj2(ZeroGraphs.one k c 1 nc (fit _ _ nc)));reflexivity.
     * right;destruct(predecessor _ _ na)as[ni step];replace(2^S j)with(2^j+2^j)in room,nc by(rewrite Nat.pow_succ_r';lia).
       assert(pos:0<2^j)by(pose proof(Nat.pow_nonzero 2 j ltac:(lia));lia).
       assert(nr:name(slot(2^j))(2^j))by(apply named;lia).
       exists(slot j),(slot(2^j));split;[exact step|]. split;[exact(proj2(add _ _ _ _ c nr nr)nc)|].
       apply(proj2(ih j _ _ ni));[lia|exact nr].
Qed.
Theorem power x a c (na:name a x):hfg_exp M a c <-> name c (2^x).
Proof. unfold hfg_exp;rewrite hns_exp_exact_syntax;destruct(exponentiation 5 x a c na)as[read make].
 split;[exact read|intro nc;apply make;[pose proof(fit _ _ nc);lia|exact nc]]. Qed.
End Level.
Print Assumptions add.
Print Assumptions product.
Print Assumptions power.
