From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph ClosedTarget.
From PTSrk.ExplicitPTS.research Require RadixViewPieces RadixGroupOrder RadixCatalog OccurrenceViews SparseViewNames.
Import ListNotations.
Set Implicit Arguments.
Module P:=RadixViewPieces.
Definition starts x t p:=RadixGroupOrder.addresses x(OccurrenceViews.roots t p).
Definition intervals x ps:=map(fun p=>(p,p+ClosedTarget.size x))ps.
Lemma binary_starts x op l r p:starts x(ClosedTarget.node op l r)p=
 (if tree_eq x(ClosedTarget.node op l r)then [p]else[])++starts x l(S p)++starts x r(S p+size l).
Proof. unfold starts,RadixGroupOrder.addresses;cbn [OccurrenceViews.roots filter fst];destruct(tree_eq x(ClosedTarget.node op l r));
 cbn[map snd List.app];rewrite filter_app,map_app;reflexivity. Qed.
Lemma positive(t:tree):0<size t. Proof. destruct t;cbn;lia. Qed.
Lemma absent x t:size t<size x->forall p,starts x t p=[].
Proof. induction t as[n|n|n|op l IL r IR];intros Bound p.
 all:try solve[unfold starts,RadixGroupOrder.addresses;cbn[OccurrenceViews.roots filter fst];destruct(tree_eq _ _)as[Eq|N];[subst;lia|reflexivity]].
 rewrite binary_starts;destruct(tree_eq x(ClosedTarget.node op l r))as[->|N];[lia|];cbn [List.app].
 rewrite IL,IR by(cbn[size]in Bound;lia);reflexivity.
Qed.
Lemma lower hs:forall i j lim,i<=j->P.ordered j lim hs->P.ordered i lim hs.
Proof. destruct hs as[|[s e]hs];intros i j lim LE H;cbn[P.ordered]in *;[lia|destruct H as[C[E T]];split;[lia|auto]]. Qed.
Lemma join a:forall b cur mid lim,P.ordered cur mid a->P.ordered mid lim b->P.ordered cur lim(a++b).
Proof. induction a as[|[s e]a IH];intros b cur mid lim A B.
 - cbn[List.app];apply(@lower b cur mid lim A B).
 - destruct A as[X[Y Z]];cbn[P.ordered List.app];split;[exact X|split;[exact Y|eapply IH;eassumption]].
Qed.
Theorem disjoint x t:forall start,P.ordered start(start+size t)(intervals x(starts x t start)).
Proof. induction t as[n|n|n|op l IL r IR];intro p.
 all:try solve[unfold starts,RadixGroupOrder.addresses,intervals;cbn[OccurrenceViews.roots filter fst];
 destruct(tree_eq _ _)as[->|N];cbn[P.ordered map snd size];lia].
 rewrite binary_starts;destruct(tree_eq x(ClosedTarget.node op l r))as[->|N].
 - rewrite !absent by(cbn[size];lia);cbn[List.app intervals map P.ordered];pose proof(positive(ClosedTarget.node op l r));lia.
 - cbn[List.app];unfold intervals;rewrite map_app;apply(@join _ _ p(S p+size l)(p+size(ClosedTarget.node op l r))).
   + eapply lower;[|apply IL];lia.
   + replace(p+size(ClosedTarget.node op l r))with(S p+size l+size r)by(cbn[size];lia);apply IR.
Qed.
Lemma pieces x pin ps:forall cur lim,P.gaps pin cur lim(intervals x ps)=OccurrenceViews.pieces pin(size x)cur lim ps.
Proof. induction ps;intros;[reflexivity|cbn[intervals map P.gaps OccurrenceViews.pieces];f_equal;f_equal;apply IHps]. Qed.
Theorem occurrence_view {A:Set} f x t start pin (bank:list nat) cap(o:term P.label A):start+size t<2^f->cap<2^f->size t<=cap->
 let ps:=RadixCatalog.hits x(RadixCatalog.group_roots(OccurrenceViews.roots t start))in
 let goal:=OccurrenceViews.pieces pin(size x)start(start+size t)ps in
 exists d,P.W.path P.pos P.table(P.ctl f(intervals x ps)start 0(start+size t)pin(length bank)cap [] o)d d
 (P.output f(SparseViewNames.pad_view bank cap goal)pin cap(SparseViewNames.extent goal)o) /\ d<=(8*f+12)*length ps+9*f+14.
Proof. intros Bound Fit Size ps goal;assert(Ord:P.ordered start(start+size t)(intervals x ps)).
 { unfold ps;rewrite RadixGroupOrder.lookup_hits;apply disjoint. }
 destruct(@P.padded_view A f (intervals x ps)start(start+size t)pin(length bank)cap o Ord Bound Fit ltac:(lia))as[d[Run C]].
 exists d;rewrite pieces in Run;split;[exact Run|unfold intervals in C;now rewrite length_map in C].
Qed.
Print Assumptions occurrence_view.
Print Assumptions disjoint.
