(** On the outer lifts the previous result is a carrier element. Identify
    it even when the caller supplied no output name. Conversely the name
    of a requested output pays for every smaller intermediate ordinal. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HSetoidFacts
 HSetoidScopedSemantics HNativeFullNatSyntax HFullNatGraphs.
From AppendixA Require FiniteModel.
From EqualityPatterns Require Ordinals.
From FiniteArithmetic Require Atoms GraphTable ZeroGraphs Addition.
From Pi1Limits Require ReverseFiniteNames ReverseFiniteLayers.
Import ListNotations.
Unset Implicit Arguments.
Module F:=FiniteModel.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation name := (Atoms.names k).
Local Abbreviation fits := (ReverseFiniteNames.fits k).
Local Abbreviation value := (GraphTable.slot k).
Local Abbreviation named := (GraphTable.named k).

Lemma addition_name s : forall x y a b c, y<s -> name a x -> name b y ->
 hs_template_denote M[a;b;c](hns_add_stage_template s) -> name c (x+y).
Proof.
 induction s as [|s ih];intros x y a b c small na nb graph;[lia|].
 unfold hs_template_denote in graph;cbn [hns_add_stage_template] in graph.
 apply (proj1(Addition.layer k _ _ (hns_add_stage_scoped s))) in graph.
 destruct graph as [_ [_ [_ [[empty eq]|(prev & r & step & succ & rec)]]]].
 - apply (proj1(ZeroGraphs.empty_named k b y nb)) in empty.
   change (c=a) in eq;subst;now rewrite Nat.add_0_r.
 - destruct(Addition.predecessor k _ _ _ nb (fits _ _ nb) step)as [j [-> nj]].
   rewrite Nat.add_succ_r. refine(ReverseFiniteNames.successor_name k r c _ _ succ).
   exact(ih x j a prev r ltac:(lia) na nj rec).
Qed.

Lemma add x y a b c (small:y<5)(na:name a x)(nb:name b y):
 hfg_add M a b c <-> name c (x+y).
Proof.
 unfold hfg_add;rewrite hns_add_exact_syntax. split;[apply addition_name;assumption|].
 intro nc. apply (proj2(Addition.columns k 5 x y (x+y) a b c small
   (fits _ _ na)(fits _ _ nb)(fits _ _ nc) na nb nc));reflexivity.
Qed.

Lemma natural a x (h:name a x):hss_nat M a.
Proof. exact(Ordinals.nat_value k a x (fits _ _ h) h). Qed.
Lemma product s : forall x y a b c,x<5 -> y<s -> name a x -> name b y ->
 (hs_template_denote M[a;b;c](hns_mul_stage_template s) <-> name c (x*y)).
Proof.
 induction s as [|s ih];intros x y a b c smallx smally na nb;[lia|].
 rewrite ReverseFiniteLayers.product;unfold hns_mul_lift. split.
 - intros [_ [_ [_ [[zero [za|zb]]|[_ (i & r & prev & sum & rec)]]]]].
   + apply(ZeroGraphs.empty_named k _ _ na) in za;subst;exact(ReverseFiniteNames.empty_name k c zero).
   + apply(ZeroGraphs.empty_named k _ _ nb) in zb;subst;rewrite Nat.mul_0_r;exact(ReverseFiniteNames.empty_name k c zero).
   + destruct(Addition.predecessor k _ _ _ nb (fits _ _ nb) prev) as [j [-> nj]].
     apply(proj1(ih x j a i r smallx ltac:(lia) na nj)) in rec.
     rewrite Nat.mul_succ_r. exact(proj1(add _ _ _ _ _ smallx rec na)sum).
 - intro nc. split;[exact(natural _ _ na)|]. split;[exact(natural _ _ nb)|].
   split;[exact(natural _ _ nc)|]. destruct x as [|x],y as [|y].
   1-3:left;split;[apply(proj2(ZeroGraphs.empty_named k _ _ nc));lia|];
     first[left;apply (proj2(ZeroGraphs.empty_named k _ _ na));lia|
           right;apply(proj2(ZeroGraphs.empty_named k _ _ nb));lia].
   right;split;[intros empty;apply(ZeroGraphs.empty_named k _ _ na) in empty;lia|].
   set(v:=S x*y). assert(nv:name(value v)v).
   { apply named;pose proof(fits _ _ nc);unfold v;nia. }
   assert(nj:name(value y)y)by(apply named;pose proof(fits _ _ nb);lia).
   exists(value y),(value v);split.
   + apply(proj2(ZeroGraphs.successor_names k _ _ _ _ nj nb (fits _ _ nb)));reflexivity.
   + split;[apply(proj2(add v (S x) _ _ _ smallx nv na));now rewrite Nat.mul_succ_r in nc|].
     apply(proj2(ih (S x) y a (value y) (value v) smallx ltac:(lia) na nj));exact nv.
Qed.
Lemma power s : forall x a c,x<=3 -> x<s -> name a x ->
 (hs_template_denote M[a;c](hns_exp_stage_template s) <-> name c (2^x)).
Proof.
 induction s as [|s ih];intros x a c small depth na;[lia|].
 rewrite ReverseFiniteLayers.power;unfold hns_exp_lift. split.
 - intros [_ [_ [[za one]|(i & r & prev & sum & rec)]]].
   + apply(ZeroGraphs.empty_named k _ _ na) in za;subst;exact(ReverseFiniteNames.one_name k c one).
   + destruct(Addition.predecessor k _ _ _ na (fits _ _ na) prev)as [j [-> nj]].
     apply(proj1(ih j i r ltac:(lia) ltac:(lia) nj)) in rec.
     assert(few:2^j<5)by(destruct j as [|[|[|j]]];cbn;lia).
     replace (2^S j) with (2^j+2^j) by (rewrite Nat.pow_succ_r';lia).
     exact(proj1(add _ _ _ _ _ few rec rec)sum).
 - intro nc. split;[exact(natural _ _ na)|]. split;[exact(natural _ _ nc)|].
   destruct x as [|j].
   + left;split;[apply(proj2(ZeroGraphs.empty_named k _ _ na));reflexivity|].
     apply(proj2(ZeroGraphs.one k c 1 nc (fits c _ nc)));reflexivity.
   + assert(few:2^j<5)by(destruct j as [|[|[|j]]];cbn;lia).
     assert(nj:name(value j)j)by(apply named;pose proof(fits _ _ na);lia).
     assert(nr:name(value(2^j))(2^j))by(apply named;pose proof(fits _ _ nc);rewrite Nat.pow_succ_r' in *;lia).
     right;exists(value j),(value(2^j));split.
     * apply(proj2(ZeroGraphs.successor_names k _ _ _ _ nj na (fits _ _ na)));reflexivity.
     * split;[apply(proj2(add _ _ _ _ _ few nr nr));replace (2^j+2^j) with (2^S j)
               by (rewrite Nat.pow_succ_r';lia);exact nc|].
       apply(proj2(ih j (value j)(value(2^j)) ltac:(lia) ltac:(lia) nj));exact nr.
Qed.
End Level.
Print Assumptions add.
Print Assumptions product.
Print Assumptions power.
