(** In every sufficiently late split factor, the real stopped carrier
    admits a point of positive complete rank with no incoming edge. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Uniform Require Language.
From HierarchyTest Require Graphs Arithmetic Standard Readback.
From RankCountermodel Require Import Split Geometry.
From RankCountermodel Require Cofinal.
Import FirstOrder FunctionalSyntax.
Local Abbreviation tower := FiniteCodes.tower.
Local Abbreviation rank := Readback.rank.

Definition bits N x y := holds N (fun i=>if i=?16 then y else x) Graphs.bit_template.
Definition member N x h y k :=
 (leq N h k /\ h<>k) /\ (y=k \/ bits N x y).
Lemma literal_member N {n} rho (x h y k:term n) :
 sat N rho (Graphs.member x h y k) <->
 member N (eval N rho x)(eval N rho h)(eval N rho y)(eval N rho k).
Proof.
 unfold Graphs.member,member. cbn [sat]. unfold Graphs.bit,bits.
 rewrite (expansion N _ rho _ (fun i=>if i=?16 then eval N rho y else eval N rho x)).
 - reflexivity.
 - intro i;destruct(i=?16);reflexivity.
Qed.
Lemma no_bit N x : ~ bits N x ghost.
Proof.
 intros [p [_ [_ [q [_ [r [_ [_ result]]]]]]]].
 discriminate result.
Qed.
Lemma distinct_rank N h : h<>ghost -> forall x k,~member N x k ghost h.
Proof.
 intros apart x k [_ [eqn|bit]];[congruence|exact(no_bit N x bit)].
Qed.
Lemma inside_less N b x : pi N x<pi N b -> inside N b x.
Proof. unfold inside,leq;intro small;split;[lia|intros ->;lia]. Qed.
Lemma row_at N (Snd:sound N) b x h
 (X:inside N b x)(H:inside N b h)(A:raw_band N x h)(B:raw_band N h h)
 (apart:pi N h<>N) : admitted N b x h.
Proof.
 assert (fixed:forall u, raw_band N u h -> forall y,cell N b u y -> y=h).
 { intros u band y [_ [found _]].
   pose proof(Standard.band_unique _ _ _ (band_sound N Snd _ _ found) (band_sound N Snd _ _ band)) as E.
   rewrite (canonical_fiber N y _ apart E), (canonical_fiber N h _ apart eq_refl);reflexivity. }
 split;split;auto;left;split.
 - exact(conj H (conj A B)).
 - exact(conj(fixed _ A)(fixed _ B)).
 - exact(conj H (conj B B)).
 - exact(conj(fixed _ B)(fixed _ B)).
Qed.

Theorem at_capacity k (cap:point)
 (Snd:sound(Cofinal.code k)) (Make:realizes(Cofinal.code k))
 (size:pi (Cofinal.code k) cap=tower(Cofinal.code k)) :
 let N:=Cofinal.code k in let h:=canonical(rank N) in let z:=canonical 0 in
 admitted N cap ghost h /\ admitted N cap z z /\
 member N z z h h /\ (forall x u,~member N x u ghost h).
Proof.
 cbv zeta. set (N:=Cofinal.code k) in *.
 pose proof (Cofinal.past k) as [_ pos];fold N in pos.
 pose proof (Cofinal.rank_gap k) as gap;fold N in gap.
 pose proof (Cofinal.rank_inside k) as fit;fold N in fit.
 assert (ih:inside N cap (canonical(rank N))) by
   (apply inside_less;change(rank N<pi N cap);lia).
 assert (ig:inside N cap ghost) by (apply inside_less;change(N<pi N cap);lia).
 assert (iz:inside N cap (canonical 0)) by (apply inside_less;change(0<pi N cap);lia).
 assert (at_zero:raw_band N (canonical 0)(canonical 0)) by (split;[apply Nat.le_succ_diag_r|left;auto]).
 assert (zero_adm:admitted N cap (canonical 0)(canonical 0)) by
   (apply (row_at N Snd);auto;change(0<>N);lia).
 destruct (Standard.hull_total N)as [j [[lower upper] eqr]].
 change (S(rank N)=tower(S j)) in eqr.
 assert (j<N).
 { pose proof(Arithmetic.height_le j).
   pose proof(proj1(Cofinal.tower_gap k j)) as off;change (N<>tower j) in off;lia. }
 destruct j as [|i];[change (N<1) in upper;lia|].
 assert (A:raw_band N ghost (canonical(rank N))).
 { apply (band_build N Make i);cbn [pi canonical ghost];lia. }
 assert (B:raw_band N (canonical(rank N)) (canonical(rank N))).
 { apply (band_build N Make i);cbn [pi canonical];lia. }
 split;[apply (row_at N Snd);auto;change(rank N<>N);lia|].
 split;[exact zero_adm|]. split.
 - split;[split;[change (0<=rank N);lia|unfold canonical;intros E;injection E;lia] |left;reflexivity].
 - apply distinct_rank;discriminate.
Qed.
Print Assumptions literal_member.
Print Assumptions no_bit.
Print Assumptions at_capacity.
