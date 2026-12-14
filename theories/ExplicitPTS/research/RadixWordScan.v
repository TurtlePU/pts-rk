From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixScan RadixScanPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A fixed-width word uses one bit plane per digit and a validity plane.
    All planes have the same supplied rope shape. Distinct natural-number
    output ports keep the planes independent during the synchronous sweep. *)
Definition word := option (list bool).
Definition bit_at (j:nat) (v:word) : tag :=
  option_map (fun bits=> match j with 0=>true | S i=>nth i bits false end) v.
Fixpoint plane (j:nat) (t:RadixPartition.rope word) : RadixScan.bank :=
  match t with RadixPartition.Leaf x=>Lane (bit_at j x)
  | RadixPartition.Fork l r=>RadixScan.Fork None (plane j l) (plane j r) end.
Definition answer (j:nat) (t:RadixPartition.rope word) (init:word) :=
  traverse (Down (bit_at j init)) (snd (traverse Up (plane j t))).
Definition output (j:nat) t init :=
  draw (Returned(answer j t init)) (var j).
Fixpoint forest (f:nat->graph symbol nat) j := match j with
  | 0=>empty | S k=>beside (f k) (forest f k) end.

Lemma plane_shape t : forall j,
  RadixScan.leaves (plane j t)=RadixPartition.leaves t /\
  RadixScan.height (plane j t)=RadixPartition.height t.
Proof. induction t;intro j;[split;reflexivity|];destruct (IHt1 j),(IHt2 j);cbn;split;congruence. Qed.
Lemma plane_contents j t :
  RadixScan.seq_of (plane j t)=map (bit_at j) (RadixPartition.seq_of t).
Proof. induction t;cbn;rewrite ?map_app,?IHt1,?IHt2;reflexivity. Qed.
Definition latest old (x:word) := match x with Some _=>x | None=>old end.
Fixpoint scan_words init (xs:list word) : list word := match xs with
  | []=>[] | x::tl=>let v:=latest init x in v::scan_words v tl end.
Lemma map_scan j xs : forall init,
  scan_list (bit_at j init) (map (bit_at j) xs)=map (bit_at j) (scan_words init xs).
Proof. induction xs as [|[x|] xs IH];intro init;cbn;[reflexivity| |];rewrite <-IH;reflexivity. Qed.
Theorem plane_readback j t init :
  RadixScan.seq_of (snd(answer j t init))=map (bit_at j) (scan_words init (RadixPartition.seq_of t)).
Proof. unfold answer;rewrite scan_contents,plane_contents;apply map_scan. Qed.

Lemma combine_round {A:Set} (g u h v:graph symbol A) a b :
  round positive table g a u -> round positive table h b v ->
  round positive table (beside g h) (a+b) (beside u v).
Proof.
  intros L R;inversion L;subst;inversion R;subst.
  eapply sweep;[apply components;eassumption|split;assumption|apply independent;eassumption|apply components;eassumption].
Qed.
Lemma combine_path {A:Set} d (g u:graph symbol A) a :
  path positive table g d a u -> forall h v b, path positive table h d b v ->
  path positive table (beside g h) d (a+b) (beside u v).
Proof.
  induction 1 as [g|g u k d w end_g One _ IH];intros h v b Right.
  - inversion Right;subst;constructor.
  - inversion Right as [|h' u' k' d' w' end_h Two Trail];subst.
    replace (k+w+(k'+w')) with ((k+k')+(w+w')) by lia.
    eapply step;[apply combine_round;eassumption|now apply IH].
Qed.
Lemma passive j t init n : path positive table (output j t init) n 0 (output j t init).
Proof.
  induction n;[constructor|]. change (path positive table (output j t init) (1+n) (0+0) (output j t init)).
  eapply step;[|exact IHn]. unfold output;cbn [draw];eapply sweep;[constructor|exact I|apply skip;reflexivity|constructor].
Qed.
Lemma one_plane j t init : exists v,
  path positive table (start (plane j t) (bit_at j init) (var j)) (6*RadixPartition.height t+3) v (output j t init) /\
  v+5=8*RadixPartition.leaves t.
Proof.
  destruct (traverse_run (plane j t) Up) as [d [v [Go [D V]]]].
  set (a:=traverse Up (plane j t)).
  destruct (traverse_run (snd a) (Down (bit_at j init))) as [e [u [Finish [E U]]]].
  destruct (shape (plane j t) Up) as [L H].
  destruct (plane_shape t j) as [LP HP]. fold a in H,L. rewrite H,HP in E. rewrite HP in D.
  exists (v+(1+u));split;[|rewrite L,LP in U;rewrite LP in V;lia].
  set (slack:=6*RadixPartition.height t+3-(d+(1+e))).
  replace (6*RadixPartition.height t+3) with (d+(1+e)+slack) at 1 by (unfold slack;lia).
  replace (v+(1+u)) with (v+(1+u)+0) by lia.
  apply link with (h:=output j t init);[|apply passive].
  unfold start,output,answer;eapply link;[apply trace,Go|]. eapply step;[|apply trace,Finish].
  apply firing;reflexivity.
Qed.
Lemma empty_steps n : path positive table (@empty symbol nat) n 0 empty.
Proof.
  induction n;[constructor|]. change (path positive table (@empty symbol nat) (1+n) (0+0) empty).
  eapply step;[|exact IHn];eapply sweep;[constructor|exact I|apply no_edges|constructor].
Qed.
Lemma planes_run n t init : exists w,
  path positive table (forest (fun j=>start (plane j t) (bit_at j init) (var j)) n)
    (6*RadixPartition.height t+3) w (forest (fun j=>output j t init) n) /\
  w+5*n=8*RadixPartition.leaves t*n.
Proof.
  induction n as [|n [v [T W]]];[exists 0;split;[apply empty_steps|lia]|].
  destruct (one_plane n t init) as [c [One C]]. exists (c+v);split.
  - apply combine_path;assumption.
  - rewrite !Nat.mul_succ_r;lia.
Qed.
Theorem verified_word_scan width (t:RadixPartition.rope word) init :
  exists w, path positive table
    (forest (fun j=>start (plane j t) (bit_at j init) (var j)) (S width))
    (6*RadixPartition.height t+3) w (forest (fun j=>output j t init) (S width)) /\
  w+5*(S width)=8*RadixPartition.leaves t*(S width) /\
  forall j,j<=width -> RadixScan.seq_of (snd(answer j t init)) =
    map (bit_at j) (scan_words init (RadixPartition.seq_of t)).
Proof. destruct (planes_run (S width) t init) as [v [Run Work]].
  exists v;split;[exact Run|];split;[exact Work|intros;apply plane_readback].
Qed.

Print Assumptions verified_word_scan.
