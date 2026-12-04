(** In ordinary arithmetic, the arithmetic search selects the genuine
    Appendix A rank. The fallback is unreachable on both intended carriers. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes FiniteModel.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Standard Arithmetic.
Import FirstOrder FunctionalSyntax Standard.
Definition inside (b:option nat) x := match b with Some cap=>x<cap | None=>True end.
Definition bound {n} e (c:Carrier.carrier n) :=
 match c with Carrier.segment cap=>Some(number e cap) | Carrier.cut=>None end.
Lemma bound_up {n} e (c:Carrier.carrier n) v : bound (fin_match v e) (Carrier.lift c)=bound e c.
Proof. destruct c;cbn [Carrier.lift bound];[rewrite lift|];reflexivity. Qed.
Lemma base {n} e c (x:term n) : sat e(Carrier.domain c x)<->inside (bound e c)(number e x).
Proof. destruct c;[cbn;lia|split;[intros;exact I|intros;apply good_value]]. Qed.
Lemma slot {n} e c (x h:term n) : sat e(Graphs.self_band c x h) <->
 inside (bound e c)(number e h) /\ band (number e x)(number e h).
Proof. unfold Graphs.self_band;cbn [sat];rewrite base,!band_value;
 split;[tauto|intros [hh b];split;[exact hh|];split;[exact b|exact (complete_rank _ _ b)]]. Qed.
Lemma only {n} e c (x h:term n) : band (number e x)(number e h) -> sat e(Graphs.only_band c x h).
Proof. intro bh;intros j hit. apply slot in hit. destruct hit as [_ read].
 rewrite lift in read;cbn [number fin_match] in read. change (j=number (fin_match j e)(trename fsucc h)).
 rewrite lift. exact (band_unique _ _ _ read bh). Qed.
Lemma selected {n} e c (x h:term n) : sat e(Graphs.selected_band c x h) <->
 inside (bound e c)(number e h) /\ band (number e x)(number e h).
Proof. split;[intros [one _];apply slot,one|]. intros [fit bh]. split;[apply slot;auto|].
 split;apply only;[exact bh|exact (complete_rank _ _ bh)]. Qed.
Lemma found {n} e c (x:term n) :
 sat e(Graphs.any_band c x) <-> exists h,inside (bound e c) h /\ band (number e x) h.
Proof.
 split;intros [h hit];exists h.
 - apply selected in hit;rewrite bound_up,lift in hit;exact hit.
 - apply selected;rewrite bound_up,lift;exact hit.
Qed.
Lemma rank_row {n} e c (x h:term n) s
 (real:inside (bound e c) s) (bh:band (number e x) s) :
 sat e(Graphs.row c x h) <-> inside (bound e c)(number e x) /\ number e h=s.
Proof.
 unfold Graphs.row;cbn [sat];rewrite base,selected.
 split.
 - intros [ix [[_ candidate]|[_ miss]]];split;auto.
   + exact (band_unique _ _ _ candidate bh).
   + exfalso;apply miss, found;now exists s.
 - intros [ix same];split;[exact ix|]. left;now rewrite same.
Qed.
Theorem admitted_rank {n} e c (x h:term n) s
 (real:inside (bound e c) s) (bh:band (number e x) s) :
 sat e(Graphs.admitted c x h) <-> inside (bound e c)(number e x) /\ number e h=s.
Proof.
 unfold Graphs.admitted;cbn [sat];rewrite(rank_row _ c x h s real bh).
 split;[tauto|]. intros [ix same];split;[auto|].
 apply (rank_row _ c h h s real);[rewrite same;apply (complete_rank _ _ bh)|rewrite same;auto].
Qed.
Theorem finite_fiber {n} e (cap x h:term n) k
 (size:number e cap=FiniteCodes.tower (S k)) (valid:number e x<number e cap):
 sat e(Graphs.admitted (Carrier.segment cap) x h) <-> number e h=FiniteCodes.hull (S k) (number e x).
Proof.
 rewrite admitted_rank with (s:=FiniteCodes.hull (S k) (number e x)).
 - cbn [bound inside];tauto.
 - change (FiniteCodes.hull (S k) (number e x)<number e cap). rewrite size in *;apply FiniteCodes.hull_bound,valid.
 - apply hull_band;now rewrite <-size.
Qed.
Definition rank x := FiniteCodes.hull (S(S x)) x.
Theorem cut_fiber {n} e (x h:term n) :
 sat e(Graphs.admitted Carrier.cut x h) <-> number e h=rank(number e x).
Proof.
 rewrite admitted_rank with (s:=rank(number e x));[cbn [bound inside];tauto|exact I|apply hull_total].
Qed.
Lemma rank_fixed x : rank(rank x)=rank x.
Proof. eapply band_unique;[apply hull_total|apply complete_rank with (x:=x),hull_total]. Qed.
Lemma rank_at k x (fit:x<FiniteCodes.tower k) : rank x=FiniteCodes.hull k x.
Proof. eapply band_unique;[apply hull_total|apply hull_band,fit]. Qed.
Lemma tier_member x y : FiniteCodes.member x y <-> rank x < rank y /\ (y=rank y \/ FiniteCodes.member x y).
Proof. apply band_bit;apply hull_total. Qed.
Example distinguishes : rank 2=3 /\ rank 1=1 /\ FiniteCodes.member 0 (rank 2) /\ ~FiniteCodes.member 0 2.
Proof.
 assert (r:rank 2=FiniteCodes.hull 3 2) by (apply rank_at;cbv;lia).
 assert (s:rank 1=FiniteCodes.hull 2 1) by (apply rank_at;cbv;lia).
 rewrite r,s. vm_compute;intuition discriminate.
Qed.
Print Assumptions finite_fiber.
Print Assumptions cut_fiber.
Print Assumptions distinguishes.
