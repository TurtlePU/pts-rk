(** Read the concrete quotient/remainder and tower certificates in the
    standard arithmetic structure. Quantified certificate codes are arbitrary. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From AppendixA Require FiniteCodes.
From Uniform Require Import Language GroundLogic Certificates FiniteTable Validation.
From HierarchyTest Require Graphs.

Ltac table_row :=
 unfold power,rank; rewrite Validation.row_iff by (first [discriminate|intros;reflexivity]).

Local Definition represents v c b (f:nat->nat) :=
 forall i u, i<=v 1 -> u<=v 1 -> entry (v c) (v b) i u <-> u=f i.
Local Lemma functionality v c b f (codes:c=2 \/ c=4)(values:b=3 \/ b=5)
 (rep:represents v c b f) :
 holds v (functional 6 7 8 (fun i u=>row(V c)(V b)i u)(V 1)).
Proof.
 intros i I x X y Y [rx ry].
 destruct codes as [->| ->], values as [->| ->];
 rewrite row_iff in rx,ry by (first [discriminate|intros;reflexivity]);
 exact (eq_trans ((proj1 (rep i x I X)) rx) (eq_sym ((proj1 (rep i y I Y)) ry))).
Qed.
Local Lemma doubling v stop (st:stop=0 \/ stop=9)
 (last:v stop<=v 1)(enough:2^(v stop)<=v 1)
 (rep:represents v 2 3 (fun i=>Nat.min (v 1) (2^i))) :
 holds v (increment power (fun a b=>Eq b (Plus a a)) (V stop) (V 1)).
Proof.
 intros i I different. assert (incl:i<=v stop) by (destruct st as [->| ->];exact I).
 assert (i<>v stop) as neq by (destruct st as [->| ->];exact different).
 assert (i<v stop) by lia.
 assert (2^S i<=v 1) as sn by (eapply Nat.le_trans with (m:=2^(v stop));[apply Nat.pow_le_mono_r;lia|exact enough]).
 assert (2^i<=v 1) as pn by (eapply Nat.le_trans with (m:=2^(v stop));[apply Nat.pow_le_mono_r;lia|exact enough]).
 exists (2^i);split;[exact pn|]. exists (2^S i);split;[exact sn|].
 split;[|split].
 - table_row;apply (rep i (2^i) ltac:(lia) pn);symmetry;apply Nat.min_r,pn.
 - table_row;apply (rep (S i) (2^S i) ltac:(lia) sn);symmetry;apply Nat.min_r,sn.
 - change (2^S i=2^i+2^i);cbn;lia.
Qed.
Local Lemma read_doubling v :
 holds v (increment power (fun a b=>Eq b (Plus a a)) (V 0) (V 1)) ->
 follows (v 1) (v 0) (entry (v 2) (v 3)) (fun x y=>y=x+x).
Proof.
 intros h i inside. destruct (h i ltac:(change(i<=v 0);lia) ltac:(change(i<>v 0);lia))
 as [x [X [y [Y [A [B C]]]]]]. exists x,y;repeat split;try assumption;unfold power in *.
 - apply row_iff in A;try exact A;try discriminate;intros;reflexivity.
 - apply row_iff in B;try exact B;try discriminate;intros;reflexivity.
Qed.
Theorem power_exact v : holds v Graphs.power_table <-> v 1=2^(v 0).
Proof.
 split.
 - intros [pos [fit [c [b [funrow [zero [last steps]]]]]]].
   set (e:=set(set v 2 c)3 b) in *. pose proof (function_read e 2 3 (or_introl eq_refl) (or_introl eq_refl) funrow) as fn.
   unfold power in zero,last; rewrite row_iff in zero,last by (first [discriminate|intros;reflexivity]).
   pose proof (read_power (v 1)(v 0)(entry c b) fit pos fn zero (read_doubling e steps)
     (v 0)(Nat.le_refl _)) as [range readback].
   exact (fn (v 0)(v 1)(2^(v 0)) fit (Nat.le_refl _) range last readback).
 - intro exactp. pose proof (Nat.pow_gt_lin_r 2 (v 0) ltac:(lia)) as bigger.
   split;[change(1<=v 1);lia|]. split;[change(v 0<=v 1);lia|].
   destruct (encode (v 1) (v 1) (fun i=>Nat.min (v 1)(2^i)) (fun i _=>Nat.le_min_l _ _)) as [c [b rep]].
   exists c,b. set(e:=set(set v 2 c)3 b).
   assert (R:represents e 2 3 (fun i=>Nat.min (e 1)(2^i))) by exact rep.
   split;[apply (functionality e 2 3 _ (or_introl eq_refl) (or_introl eq_refl) R)|].
   split;[table_row;apply(rep 0 1 ltac:(lia) ltac:(lia));cbn;rewrite Nat.min_r;lia|].
   split;[table_row;apply(rep (v 0)(v 1) ltac:(lia) ltac:(lia));rewrite <-exactp,Nat.min_id;reflexivity|].
   apply (doubling e 0 (or_introl eq_refl));[change(v 0<=v 1);lia|change(2^v 0<=v 1);lia|exact R].
Qed.

Theorem bit_exact v : holds v Graphs.bit_template <-> FiniteCodes.member (v 0) (v 16).
Proof.
 set(i:=v 0);set(y:=v 16).
 split.
 - intros [p [P [tab [q [Q [r [R [rem value]]]]]]]].
   apply power_exact in tab. change (p=2^i) in tab. change(S r<=p) in rem.
   change (y=S(q+q)*p+r) in value. unfold FiniteCodes.member.
   apply Nat.testbit_true. assert (y/(2^i)=S(q+q)) as div.
   { symmetry. apply Nat.div_unique with r;lia || nia. }
   rewrite div. replace (S(q+q)) with (1+q*2) by lia. rewrite Nat.Div0.mod_add. reflexivity.
 - unfold FiniteCodes.member. intro bit.
   pose proof (Nat.testbit_spec y i) as [r [q [rem eqn]]]. rewrite bit in eqn.
   change (y=r+(1+2*q)*2^i) in eqn. exists (2^i);split;[change(2^i<=y);nia|].
   split;[apply power_exact;reflexivity|]. exists q;split;[change(q<=y);nia|].
   exists r;split;[change(r<=y);nia|]. split;[exact (proj2 rem)|]. change(y=S(q+q)*2^i+r);nia.
Qed.
Print Assumptions power_exact.
Print Assumptions bit_exact.

Local Abbreviation tower := FiniteCodes.tower.
Lemma height_le k : k<=tower k.
Proof. induction k;[reflexivity|pose proof(FiniteCodes.tower_step k);lia]. Qed.
Theorem level_exact v : holds v level_template <-> v 1=tower(S(v 0)).
Proof.
 split;[apply level_size|]. intro eqcap. set(m:=v 0);set(cap:=v 1).
 assert (cap=tower(S m)) as eqc by exact eqcap.
 pose proof (FiniteCodes.tower_step m) as grow;pose proof(height_le m) as large.
 split.
 { split;[change(m<=cap);lia|]. split;[change(1<=cap);lia|]. split;[apply Nat.le_refl|].
   intros x _ y _;apply Nat.le_ge_cases. }
 pose(p:=fun i=>Nat.min cap (2^i)). pose(t:=fun i=>Nat.min cap(tower i)).
 destruct(encode cap cap p (fun i _=>Nat.le_min_l _ _)) as [cp [bp P]].
 destruct(encode cap cap t (fun i _=>Nat.le_min_l _ _)) as [ct [bt T]].
 exists cp,bp,ct,bt,(tower m);split;[change(tower m<=cap);lia|].
 set(e:=set(set(set(set(set v 2 cp)3 bp)4 ct)5 bt)9(tower m)).
 assert (pfile:represents e 2 3 p) by exact P.
 assert (tfile:represents e 4 5 t) by exact T.
 split;[exact(functionality e 2 3 _ (or_introl eq_refl)(or_introl eq_refl)pfile)|].
 split;[exact(functionality e 4 5 _ (or_intror eq_refl)(or_intror eq_refl)tfile)|].
 split;[table_row;apply(P 0 1 ltac:(lia) ltac:(lia));unfold p;cbn;rewrite Nat.min_r;lia|].
 split;[table_row;apply(T 0 0 ltac:(lia) ltac:(lia));unfold t;cbn;rewrite Nat.min_r;lia|].
 split;[table_row;apply(T m (tower m) ltac:(lia) ltac:(lia));unfold t;rewrite Nat.min_r;lia|].
 split;[table_row;apply(P (tower m) cap ltac:(lia) ltac:(lia));unfold p;change(cap=Nat.min cap(tower(S m)));rewrite <-eqc,Nat.min_id;reflexivity|].
 split;[eapply (doubling e 9 (or_intror eq_refl));[change (tower m<=cap);lia|change(tower(S m)<=cap);lia|exact P]|].
 intros i I different. change(i<=m) in I. change(i<>m) in different.
 assert (S i<=m) as le by lia.
 pose proof (FiniteCodes.tower_mono (S i) m le) as next.
 pose proof (FiniteCodes.tower_mono i m I) as old.
 exists(tower i);split;[change(tower i<=cap);lia|].
 exists(tower(S i));split;[change(tower(S i)<=cap);lia|].
 split;[table_row;apply(T i(tower i) ltac:(lia) ltac:(lia));unfold t;rewrite Nat.min_r;lia|].
 split;[table_row;apply(T (S i)(tower(S i)) ltac:(lia) ltac:(lia));unfold t;rewrite Nat.min_r;lia|].
 split;[exact old|]. split;[exact next|]. table_row.
 apply(P (tower i)(tower(S i)) ltac:(lia) ltac:(lia));unfold p;change(tower(S i)=Nat.min cap(tower(S i)));rewrite Nat.min_r;lia.
Qed.
Print Assumptions level_exact.
