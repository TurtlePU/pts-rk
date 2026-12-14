From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals.
From PTSrk.ExplicitPTS.research Require Import AdaptiveMarker.
From PTSrk.ExplicitPTS.research Require RadixVerdictFile RadixCatalogChoice RadixVerdictCatalog RadixAddressed RadixClassGroups RadixGroupOrder.
Import ListNotations.
Set Implicit Arguments.

Lemma fill_absent t : RadixAddressed.contains_marker t=false -> forall x y,fill x t=fill y t.
Proof. induction t as[r|i|k|o l L t R];cbn[RadixAddressed.contains_marker fill];intros H x y;try reflexivity.
 - destruct i;[discriminate|reflexivity].
 - apply orb_false_iff in H as[A B];now rewrite (L A x y),(R B x y). Qed.

Lemma marker_roots t : forall p,
 RadixAddressed.contains_marker t=true <-> In marker(map (@fst tree nat)(OccurrenceViews.roots t p)).
Proof. induction t as[r|i|k|o l L t R];intro p;cbn[OccurrenceViews.roots RadixAddressed.contains_marker map fst In];unfold marker in *.
 - split;[discriminate|intros[E|[]];discriminate].
 - destruct i;cbn;intuition congruence.
 - split;[discriminate|intros[E|[]];discriminate].
 - rewrite map_app,in_app_iff,orb_true_iff,(L(S p)),(R(S p+size l));intuition discriminate. Qed.

Definition old ts:=RadixLevelGather.gathered_levels(RadixCatalog.catalog_bank ts)0(RadixCatalog.padded_atlas ts)(RadixCatalog.exponent ts).
Lemma selected_truth ts i j a b v : nth_error ts i=Some a ->nth_error ts j=Some b ->
 (RadixVerdictRoots.agree(old ts)(RadixVerdictFile.selected ts i j v)=true <->fill v a=fill v b).
Proof. intros A B;unfold RadixVerdictFile.selected;rewrite RadixVerdictCatalog.agreement.
 - change(RadixCatalog.equal_queries(RadixCatalog.prepare ts)i j v v=true <->fill v a=fill v b);rewrite(@RadixCatalog.equal_queries_exact ts i j a b v v A B);apply marker_equality.
 - split;cbn;apply nth_error_Some;congruence. Qed.

(** The argument class may be used for both queries even when the argument
    is open, as long as neither indexed tree contains a marker. *)
Definition row ts i j v marked closed:=if andb marked(negb closed)then RadixVerdictFile.guard false else RadixVerdictFile.selected ts i j v.
Lemma application ts i j b t v closed : nth_error ts i=Some(mark 0 b) -> nth_error ts j=Some(embed t) ->
 RadixVerdictRoots.agree(old ts)(row ts i j v(RadixAddressed.contains_marker(mark 0 b))closed)=
 RadixAddressed.flagged_application(RadixCatalog.prepare ts)i j v(RadixAddressed.contains_marker(mark 0 b))closed.
Proof. intros I J;assert(C:forall x,RadixVerdictRoots.agree(old ts)(RadixVerdictFile.selected ts i j x)=
 RadixCatalog.equal_queries(RadixCatalog.prepare ts)i j x x).
 { intro x;unfold RadixVerdictFile.selected;rewrite RadixVerdictCatalog.agreement;[reflexivity|split;cbn;apply nth_error_Some;congruence]. }
 unfold row,RadixAddressed.flagged_application;destruct(RadixAddressed.contains_marker(mark 0 b))eqn:M.
 - destruct closed;[apply C|apply RadixVerdictFile.guard_exact].
 - cbn;rewrite <-C;apply Bool.eq_true_iff_eq;rewrite (@selected_truth ts i j _ _ v I J),(@selected_truth ts i j _ _ (rank 0)I J),!fill_embed,(@fill_absent _ M v(rank 0));reflexivity. Qed.
Print Assumptions application.
