(** On named arguments the bounded union equation determines its value,
    even for an arbitrary graph and an initially unnamed result. *)
From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Lia.
From Hw Require Import Theories HSetoidSemantics HSetoidFacts HNativeBoundedGraphs
 HNativeAddition HNativeAdditionSyntax.
From AppendixA Require Import FiniteCodes FiniteModel.
From CutTransfer Require Ground.
From EqualityPatterns Require Ordinals.
From FiniteArithmetic Require Atoms GraphTable.
From Pi1Limits Require ReverseFiniteNames ReverseSeedSyntax ReverseSeedTable.
Unset Implicit Arguments.
Module F:=FiniteModel.
Section Level.
Variable k:nat.
Local Abbreviation M := (F.model k).
Local Abbreviation name := (Atoms.names k).
Local Abbreviation slot := (GraphTable.slot k).
Local Abbreviation inc := (F.inc k).
Local Abbreviation rel := (hnb_rel M).
Local Abbreviation fit := (ReverseFiniteNames.fits k).
Local Abbreviation named := (GraphTable.named k).
Local Abbreviation below := (ReverseSeedTable.below k).
Lemma union_value d f a b c x y (na:name a x)(nb:name b y)
 (rows:forall j u r,j<y -> name u j -> rel f a u r -> name r (x+j))
 (down:hna_bounded_down M d f a b):
 hna_bounded_union M d f a b c <-> name c (x+y).
Proof.
 assert(get:forall j,j<y->exists u r,name u j /\ inc u b /\ inc r d /\ rel f a u r /\ name r (x+j)).
 { intros j hj;pose(u:=slot j);assert(nu:name u j)by(apply named;pose proof(fit _ _ nb);lia).
   assert(ib:inc u b)by(apply(proj2(below _ _ _ nb));exists j;auto).
   destruct(down u ib)as(r & rd & rr);exists u,r;repeat split;auto;exact(rows j u r hj nu rr). }
 assert(cover:forall l,l<x+y->exists z,name z l).
 { intros l hl;destruct(Nat.lt_ge_cases l x).
   - exists(slot l);apply named;pose proof(fit _ _ na);lia.
   - destruct(get (l-x) ltac:(lia))as(u & r & nu & ib & rd & rr & nr).
     exists r;replace l with (x+(l-x)) by lia;exact nr. }
 assert(rhs:forall z,(inc z a \/ exists u,inc u b /\ exists r,inc r d /\ rel f a u r /\ (z=r \/ inc z r))
                <-> member(F.val k z)(ordinal(x+y))).
 { intro z;rewrite Ordinals.below;split.
   - intros [za|(u & ub & r & rd & rr & zr)].
     + apply (below _ _ _ na) in za as(l & lt & nz);exists l;split;[lia|exact nz].
     + apply (below _ _ _ nb) in ub as(j & lt & nu);pose proof(rows j u r lt nu rr) as nr.
       destruct zr as [->|zr];[exists(x+j);split;[lia|exact nr]|].
       apply(below _ _ _ nr)in zr as(l & hl & nz);exists l;split;[lia|exact nz].
   - intros(l & hl & nz);destruct(Nat.lt_ge_cases l x).
     + left;apply(proj2(below _ _ _ na));exists l;auto.
     + destruct(get (l-x) ltac:(lia))as(u & r & nu & ib & rd & rr & nr).
       right;exists u;split;[assumption|];exists r;split;[assumption|];split;[assumption|left].
       apply(ReverseSeedTable.same k _ l _ nz);replace l with(x+(l-x))by lia;exact nr. }
 split.
 - intro hu;apply ReverseFiniteNames.read_members.
   + intros i mem;apply Ordinals.below in mem as(l & lt & ->);destruct(cover l lt)as(z & nz);rewrite <-nz;apply F.bound.
   + intro z;exact(iff_trans (hu z)(rhs z)).
 - intros nc z;pose proof(rhs z)as eq;rewrite <-nc in eq;exact(iff_sym eq).
Qed.
Theorem read d f (graph:ReverseSeedSyntax.recursion k d f) a x (na:name a x):
 forall y b c,name b y -> rel f a b c -> name c (x+y).
Proof.
 induction y as[y ih]using lt_wf_ind;intros b c nb edge.
 destruct(proj1(graph a b c)edge) as(_ & _ & _ & down & union).
 exact(proj1(union_value d f a b c x y na nb (fun j u r lt nu rr=>ih j lt u r nu rr) down)union).
Qed.
Section Build.
Variable d:nat.
Hypothesis room:4+d<=k.
Let D:=slot d.
Let f:=ReverseSeedTable.carrier k d Nat.add.
Lemma canonical:ReverseSeedSyntax.spec k D f.
Proof.
 pose proof(named d ltac:(lia)) as nd.
 split;[apply (Ordinals.ord_value k D d nd)|]. split;[apply ReverseSeedTable.clean,room|].
 split;[apply ReverseSeedTable.functional,room|].
 intros a b c;split.
 - intro edge;apply(ReverseSeedTable.entries k d Nat.add room)in edge as(x & y & hx & hy & hz & na & nb & nc).
   assert(down:hna_bounded_down M D f a b).
   { intros u ub;apply(below _ _ _ nb)in ub as(j & lt & nu);pose(r:=slot(x+j)).
     assert(nr:name r(x+j))by(apply named;lia).
     exists r;split;[apply(proj2(below _ _ _ nd));exists(x+j);split;[lia|exact nr]|].
     apply(proj2(ReverseSeedTable.known k d Nat.add room a x u j r na nu));cbn;repeat split;try lia;assumption. }
   split;[apply(proj2(below _ _ _ nd));eauto|]. split;[apply(proj2(below _ _ _ nd));eauto|].
   split;[apply(proj2(below _ _ _ nd));eauto|]. split;[exact down|].
   assert(values:forall j u r,j<y->name u j->rel f a u r-> name r(x+j)).
   { intros j u r lt nu rr;apply (ReverseSeedTable.known k d Nat.add room a x u j r na nu) in rr;tauto. }
   exact(proj2(union_value D f a b c x y na nb values down)nc).
 - intros(ad & bd & cd & down & hu).
   apply(below _ _ _ nd) in ad as(x & hx & na);apply(below _ _ _ nd) in bd as(y & hy & nb).
   apply(below _ _ _ nd) in cd as(z & hz & nc).
   assert(values:forall j u r,j<y->name u j->rel f a u r-> name r(x+j)).
   { intros j u r lt nu rr;apply (ReverseSeedTable.known k d Nat.add room a x u j r na nu) in rr;tauto. }
   pose proof(proj1(union_value D f a b c x y na nb values down)hu)as sum.
   pose proof(ReverseSeedTable.index k c _ _ nc sum).
   apply(proj2(ReverseSeedTable.known k d Nat.add room a x b y c na nb));cbn;repeat split;lia || assumption.
Qed.
End Build.
Theorem seed a b c x y (na:name a x)(nb:name b y) :
 (ReverseSeedSyntax.interior k a b c -> name c (x+y)) /\
 (x+y+5<=k -> name c(x+y) -> ReverseSeedSyntax.interior k a b c).
Proof.
 split.
 - intros(d & ord & margin & f & [_ [_ [_ rec]]] & row);exact(read d f rec a x na y b c nb row).
 - intros room nc;pose(d:=S(x+y));pose(D:=slot d);assert(size:4+d<=k)by(unfold d;lia).
   assert(nd:name D d)by(apply named;lia).
   exists D;split;[exact(Ordinals.ord_value k _ _ nd)|]. split.
   + replace D with (F.ordinal_element k d ltac:(lia)) by (apply F.ext;symmetry;exact nd).
     apply Ground.room_for_margin;lia.
   + exists(ReverseSeedTable.carrier k d Nat.add);split;[apply canonical,size|].
     apply(proj2(ReverseSeedTable.known k d Nat.add size a x b y c na nb));unfold d;cbn [Nat.add] in *;repeat split;lia || assumption.
Qed.
End Level.
Print Assumptions read.
Print Assumptions canonical.
Print Assumptions seed.
