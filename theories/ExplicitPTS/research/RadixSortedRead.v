From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixOrder RadixWork
  RadixPorts RadixScan RadixPrepare RadixPreparePorts RadixWordScan RadixReadPorts.
Import ListNotations.
Set Implicit Arguments.
Unset Universe Polymorphism.
Local Abbreviation host := RadixPreparePorts.symbol.
Local Abbreviation pos := RadixPreparePorts.positive.
Local Abbreviation rules := RadixPreparePorts.table.

Fixpoint rmap {A B} (f:A->B)(t:rope A):rope B:=match t with
  | Leaf a=>Leaf(f a)|RadixPartition.Fork l r=>RadixPartition.Fork (rmap f l)(rmap f r) end.
Lemma mapped_contents {A B} (f:A->B)t:RadixPartition.seq_of(rmap f t)=map f (RadixPartition.seq_of t).
Proof. induction t;cbn;rewrite ?map_app,?IHt1,?IHt2;reflexivity. Qed.
Lemma mapped_shape {A B}(f:A->B)t:
  RadixPartition.leaves(rmap f t)=RadixPartition.leaves t /\ RadixPartition.height(rmap f t)=RadixPartition.height t.
Proof. induction t;[split;reflexivity|];destruct IHt1,IHt2;cbn;split;congruence. Qed.
Lemma positive_leaves {A}(t:rope A):0<RadixPartition.leaves t.
Proof. induction t;cbn;lia. Qed.
Definition emit (x:row) := fst x::snd x.
Definition row_of (bs:list bool):row:=match bs with []=>(false,[])|b::tl=>(b,tl)end.
Lemma decode_emit x : row_of(emit x)=x. Proof. destruct x;reflexivity. Qed.
Definition cursor_tree (key:row->list bool) := rmap (fun x:row=>(key x,emit x)).
Definition clean (a:cursor bytes):=fst a=[] /\ emit(row_of(snd a))=snd a.
Fixpoint decoded_tree (t:rope(cursor bytes)) : rope row :=match t with
  | Leaf a=>Leaf(row_of(snd a))
  | RadixPartition.Fork l r=>RadixPartition.Fork (decoded_tree l)(decoded_tree r) end.
Lemma decoded_contents t : RadixPartition.seq_of(decoded_tree t)=map (fun a:cursor bytes=>row_of(snd a)) (RadixPartition.seq_of t).
Proof. induction t;cbn;rewrite ?map_app,?IHt1,?IHt2;reflexivity. Qed.
Lemma decoded_shape t : RadixPartition.leaves(decoded_tree t)=RadixPartition.leaves t /\
  RadixPartition.height(decoded_tree t)=RadixPartition.height t.
Proof. induction t;[split;reflexivity|];destruct IHt1,IHt2;cbn;split;congruence. Qed.
Lemma prepared_tree {A:Set} t : Forall clean (RadixPartition.seq_of t) ->
  rename Sort (@RadixPorts.tree A t)=rows(decoded_tree t).
Proof.
  induction t as [[k x]|l L r R];intro C.
  - inversion C as [|? ? [K Good] _];cbn [fst snd] in K,Good;subst k.
    destruct x as [|b bs];[discriminate|reflexivity].
  - apply Forall_app in C as [Cl Cr]. cbn [RadixPorts.tree fork_term rename map decoded_tree rows].
    rewrite L,R by assumption;reflexivity.
Qed.
Lemma iter_shape n t :
  let out:=Nat.iter n (pass_map (@pop_bit bytes)) t in
  opt_leaves out=opt_leaves t /\ opt_height out<=opt_height t+n.
Proof. induction n;[cbn;lia|]. set (u:=Nat.iter n (pass_map (@pop_bit bytes)) t) in *;change (opt_leaves(pass_map pop_bit u)=opt_leaves t /\ opt_height(pass_map pop_bit u)<=opt_height t+S n);destruct IHn as [L H].
  rewrite pass_map_leaves,L;split;[reflexivity|].
  eapply Nat.le_trans;[apply pass_map_height|lia].
Qed.
Definition physical_input {A:Set} key width t (o:term host A) :=
  sort_box (Loop width (Some (cursor_tree key t))) (node(Prep Begin)[node(Prep Launch)[o]]).
Definition ordered (key:row->list bool) kw t :=
  sorted_values (fun bs=>key(row_of bs)) kw (map emit (RadixPartition.seq_of t)).
Definition read_words key kw t := scan_words None (map (fun bs=>as_word(row_of bs)) (ordered key kw t)).

(** A complete stable-sort / last-write-prefix computation, beginning with
    private row keys and ordinary linked, fixed-width payload fields. The
    connected output is a list of validity and digit planes in sorted order. *)
Theorem verified_sorted_read {A:Set} (key:row->list bool) kw (t:rope row) width (o:term host A) :
  Forall (fun x=>length(key x)<=kw) (RadixPartition.seq_of t) -> fixed width t ->
  let K:=RadixPartition.leaves t in let H:=RadixPartition.height t in let G:=H+kw in
  exists planes d w, RAMPortTrace.path pos rules (physical_input key kw t o) d w (ret (vec planes) o) /\
   d<=1+kw*(3*G+4)+(G+1)*(3*width+10)+2+(width+1)*(6*G+5) /\
   w<=1+kw*(5*K+3)+K*(12*width+21)+2 /\
   map RadixScan.seq_of planes=map(fun j=>map(bit_at j)(read_words key kw t))(seq 0 (S width)).
Proof.
  intros Keys Width K H G. set (input:=Some(cursor_tree key t)).
  set (xs:=map emit (RadixPartition.seq_of t)). set (k:=fun bs=>key(row_of bs)).
  assert (C:opt_contents input=map (RadixOrder.pending k 0) xs).
  { unfold input,cursor_tree,xs;cbn [opt_contents];rewrite mapped_contents,map_map;apply map_ext.
    intros x;unfold RadixOrder.pending,k;rewrite decode_emit;reflexivity. }
  destruct (sort_execution kw input) as [ds [v [Exec [D [_ V]]]]].
  pose proof (@cursor_sort_contents bytes k kw input xs C) as Contents.
  set (out:=Nat.iter kw (pass_map (@pop_bit bytes)) input) in *.
  pose proof (iter_shape kw input) as [Count Hgt];fold out in Count,Hgt.
  pose proof (mapped_shape (fun x:row=>(key x,emit x)) t) as [Kin Hin].
  change (opt_leaves input=K) in Kin;change (opt_height input=H) in Hin. change (opt_leaves out=opt_leaves input) in Count;change (opt_height out<=opt_height input+kw) in Hgt. change (v<=1+kw*(5*opt_leaves input+3)) in V; change (ds<=1+kw*(3*(opt_height input+kw)+4)) in D. rewrite Kin in Count,V;rewrite Hin in Hgt,D.
  assert (Out:Nat.iter kw (pass_map (@pop_bit bytes)) input=out) by reflexivity. destruct out as [u|].
  2:{ cbn [opt_leaves] in Count;pose proof (positive_leaves t);unfold K in Count;lia. }
  change (RadixPartition.seq_of u=map (RadixOrder.pending k kw) (sorted_values k kw xs)) in Contents.
  assert (Valid: Forall (fun x=>length(k x)<=kw /\ emit(row_of x)=x /\ length(snd(row_of x))=width)
                   (sorted_values k kw xs)).
  { eapply (Permutation_Forall (sorted_permutation k kw xs)).
    unfold xs;rewrite Forall_map;apply Forall_forall;intros x I.
    specialize (proj1(Forall_forall _ _)Keys x I) as Key.
    specialize (proj1(Forall_forall _ _)Width x I) as Field.
    unfold k;rewrite decode_emit;auto. }
  set (rt:=decoded_tree u).
  assert (Clean:Forall clean (RadixPartition.seq_of u)).
  { rewrite Contents,Forall_map;eapply Forall_impl;[|exact Valid].
    intros x [Len [E _]];unfold clean,RadixOrder.pending;cbn [fst snd];rewrite skipn_all2 by lia;auto. }
  assert (Rows:RadixPartition.seq_of rt=map row_of (sorted_values k kw xs)).
  { unfold rt;rewrite decoded_contents;pose proof (f_equal (map(fun a:cursor bytes=>row_of(snd a))) Contents) as E0;rewrite map_map in E0;exact E0. }
  assert (F:fixed width rt).
  { unfold fixed;rewrite Rows,Forall_map;eapply Forall_impl;[|exact Valid];intros x [_ [_ Vx]];exact Vx. }
  destruct (@verified_row_scan A rt width o F) as [dt [z [Read [Dt [Z Lane]]]]].
  set (cont:=node(Prep Begin)[node(Prep Launch)[o]]).
  destruct (sorting_trace cont Exec) as [e [E SortRun]]. change (RAMPortTrace.path pos rules (sort_box (Loop kw input) cont) e v (sort_box (Answer(Nat.iter kw (pass_map (@pop_bit bytes)) input)) cont)) in SortRun. rewrite Out in SortRun.
  assert (Bridge:equivalent (sort_box (Answer (Some u)) cont) (row_start rt o)).
  { eapply across;[apply finally_sorted|].
    change (equivalent (equation (rename Sort (RadixPorts.tree u)) cont) (equation (rows rt) cont)).
    rewrite (@prepared_tree A u Clean);apply same. }
  assert (Pos:dt<>0).
  { intro Eq;subst dt;destruct rt as [[b bs]|l r];inversion Read. }
  exists (result_planes width rt),(e+dt),(v+z);split.
  - eapply link;[exact SortRun|]. eapply adjust;[exact Read|exact Pos|exact Bridge|constructor].
  - pose proof (decoded_shape u) as [Kr Hr].
    fold rt in Kr,Hr;cbn [opt_leaves] in Count;cbn [opt_height] in Hgt.
    assert (Hk:RadixPartition.leaves rt=K) by (etransitivity;[exact Kr|exact Count]). rewrite Hk in Z.
    assert (Hg:RadixPartition.height rt<=G) by (eapply Nat.le_trans;[apply Nat.eq_le_incl;exact Hr|exact Hgt]).
    assert (First:(RadixPartition.height rt+1)*(3*width+10)<=(G+1)*(3*width+10)) by (apply Nat.mul_le_mono_r;lia).
    assert (Second:(width+1)*(6*RadixPartition.height rt+5)<=(width+1)*(6*G+5)) by (apply Nat.mul_le_mono_l;lia).
    fold G in D.
    split;[clear -E D Dt First Second;lia|]. split;[clear -V Z;lia|].
    unfold result_planes;rewrite map_map;apply map_ext_in;intros j J.
    apply in_seq in J. rewrite Lane by lia. unfold read_words,ordered.
    rewrite Rows,map_map;reflexivity.
Qed.
Print Assumptions verified_sorted_read.
