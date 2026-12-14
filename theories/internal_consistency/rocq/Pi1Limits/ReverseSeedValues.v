From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories HSetoidSemantics HSetoidFacts HNativeBoundedGraphs HFullNatGraphs.
From AppendixA Require Import FiniteCodes FiniteModel.
From CutTransfer Require Ground.
From EqualityPatterns Require Ordinals.
From FiniteArithmetic Require Atoms GraphTable ZeroGraphs Addition.
From Pi1Limits Require ReverseFiniteNames ReverseSmallArithmetic ReverseSeedSyntax
 ReverseSeedAddition ReverseSeedTable ReverseSeedIteration.
Unset Implicit Arguments.
Module F:=FiniteModel.
Definition value (power:bool) x y := if power then 2^y else x*y.
Definition operand (power:bool)(x r:nat):=if power then r else x.
Lemma successor power x j : value power x (S j)=value power x j+operand power x(value power x j).
Proof. destruct power;unfold value,operand;[rewrite Nat.pow_succ_r'|rewrite Nat.mul_succ_r];lia. Qed.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation name := (Atoms.names k).
Local Abbreviation slot := (GraphTable.slot k).
Local Abbreviation rel := (hnb_rel M).
Local Abbreviation inc := (F.inc k).
Local Abbreviation fit := (ReverseFiniteNames.fits k).
Local Abbreviation named := (GraphTable.named k).
Local Abbreviation below := (ReverseSeedTable.below k).
Lemma other p a x r z (ax:name a x)(rz:name r z):
 name(ReverseSeedIteration.other k p a r)(operand p x z).
Proof. destruct p;assumption. Qed.
Lemma zero p a x c (ax:name a x) : ReverseSeedIteration.initial k p c <-> name c(value p x 0).
Proof.
 destruct p;cbn [value ReverseSeedIteration.initial].
 - split;[apply ReverseFiniteNames.one_name|intro nc;apply(proj2(ZeroGraphs.one k c 1 nc (fit _ _ nc)));reflexivity].
 - rewrite Nat.mul_0_r;split;[apply ReverseFiniteNames.empty_name|intro nc;apply(proj2(ZeroGraphs.empty_named k _ _ nc));reflexivity].
Qed.
Theorem read p d h f (plus:ReverseSeedSyntax.recursion k d h)(rec:ReverseSeedIteration.law k p d h f)
 a x (ax:name a x):forall y b c,name b y->rel f a b c->name c(value p x y).
Proof.
 induction y as[|j ih];intros b c nb edge;apply rec in edge as(_ & _ & _ & _ & more).
 - destruct more as [[_ init]|(i & r & pred & _)].
   + exact(proj1(zero p a x c ax)init).
   + exfalso;exact(proj2(ZeroGraphs.empty_named k _ _ nb) eq_refl i(hss_successor_member M (F.base_model k) i b pred)).
 - destruct more as [[empty _]|(i & r & step & prev & sum)].
   + apply (proj1(ZeroGraphs.empty_named k _ _ nb))in empty;discriminate.
   + destruct(Addition.predecessor k _ _ _ nb (fit _ _ nb)step)as [z [eq nz]];inversion eq;subst z.
     pose proof(ih i r nz prev) as nr;rewrite successor.
     exact(ReverseSeedAddition.read k d h plus r _ nr _ _ c (other p a x r _ ax nr) sum).
Qed.
Section Build.
Variables (p:bool)(d:nat).
Hypothesis room:4+d<=k.
Let D:=slot d.
Let h:=ReverseSeedTable.carrier k d Nat.add.
Let f:=ReverseSeedTable.carrier k d (value p).
Lemma canonical : ReverseSeedIteration.spec k p D h f.
Proof.
 split;[apply ReverseSeedAddition.canonical,room|]. split;[apply ReverseSeedTable.clean,room|].
 split;[apply ReverseSeedTable.functional,room|].
 pose proof(named d ltac:(lia))as nd.
 intros a b c;split.
 - intro edge;apply(ReverseSeedTable.entries k d (value p) room)in edge as(x & y & hx & hy & hz & na & nb & nc).
   split;[apply(proj2(below _ _ _ nd));eauto|]. split;[apply(proj2(below _ _ _ nd));eauto|].
   split;[apply(proj2(below _ _ _ nd));eauto|]. split;[exact(ReverseSmallArithmetic.natural k b y nb)|].
   destruct y as[|j].
   + left;split;[apply(proj2(ZeroGraphs.empty_named k b 0 nb));reflexivity|exact(proj2(zero p a x c na)nc)].
   + right;pose(i:=slot j);pose(r:=slot(value p x j));assert(ni:name i j)by(apply named;lia).
     rewrite successor in nc,hz. assert(nr:name r(value p x j))by(apply named;lia).
     exists i,r;split;[apply(proj2(ZeroGraphs.successor_names k _ _ _ _ ni nb (fit _ _ nb)));reflexivity|].
     split;[apply(proj2(ReverseSeedTable.known k d _ room a x i j r na ni));repeat split;lia || assumption|].
     apply(proj2(ReverseSeedTable.known k d Nat.add room r _ _ _ c nr (other p _ _ _ _ na nr))).
     cbn [Nat.add];repeat split;lia || assumption.
 - intros(ad & bd & cd & natb & more);apply(below _ _ _ nd) in ad as(x & hx & na).
   apply(below _ _ _ nd) in bd as(y & hy & nb);apply(below _ _ _ nd) in cd as(z & hz & nz).
   apply(proj2(ReverseSeedTable.known k d _ room a x b y c na nb)).
   enough(nc:name c(value p x y)) by(pose proof(ReverseSeedTable.index k c _ _ nc nz);repeat split;lia || assumption).
   destruct more as [[empty init]|(i & r & step & prev & sum)].
   + apply(proj1(ZeroGraphs.empty_named k b y nb))in empty;subst y;exact(proj1(zero p a x c na)init).
   + destruct(Addition.predecessor k _ _ _ nb (fit _ _ nb)step)as[j [-> ni]].
     apply(ReverseSeedTable.known k d _ room a x i j r na ni)in prev as[_ [_ [_ nr]]].
     apply(ReverseSeedTable.known k d Nat.add room r _ _ _ c nr (other p _ _ _ _ na nr))in sum as[_ [_ [_ nc]]].
     now rewrite successor.
Qed.
End Build.
Theorem window p a b c x y (na:name a x)(nb:name b y):
 (ReverseSeedIteration.window k p a b c -> name c(value p x y)) /\
 (Nat.max x(Nat.max y(value p x y))+5<=k -> name c(value p x y) -> ReverseSeedIteration.window k p a b c).
Proof.
 split.
 - intros(d & ord & margin & h & f & spec & row);destruct spec as [[_ [_ [_ plus]]] [_ [_ rec]]];
   exact(read p d h f plus rec a x na y b c nb row).
 - intros bound nc;pose(d:=S(Nat.max x(Nat.max y(value p x y))));pose(D:=slot d).
   assert(room:4+d<=k)by(unfold d;lia). assert(nd:name D d)by(apply named;lia).
   exists D;split;[exact(Ordinals.ord_value k _ _ nd)|]. split.
   + replace D with(F.ordinal_element k d ltac:(lia))by(apply F.ext;symmetry;exact nd);apply Ground.room_for_margin;lia.
   + exists(ReverseSeedTable.carrier k d Nat.add),(ReverseSeedTable.carrier k d (value p));split;[apply canonical,room|].
     apply(proj2(ReverseSeedTable.known k d _ room a x b y c na nb));unfold d;repeat split;lia || assumption.
Qed.
End Level.
Print Assumptions read.
Print Assumptions canonical.
Print Assumptions window.
