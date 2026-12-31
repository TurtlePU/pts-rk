From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixOrder RadixPorts
  RadixPortSort RadixOccurrenceGroups RadixWordScan.
Import ListNotations.
Set Implicit Arguments.

(** A payload starts with one tag bit, then fixed-width offset and group
    fields (low bits first). Its trailing bytes contain the stored value or
    the requester's return address. Absent high bits have value zero. *)
Definition key w (x:bytes) := firstn (S w) x.
Definition ask (x:bytes) := hd false x.
Definition address w (x:bytes) := number (firstn w (tl x)).
Definition code w (x:bytes) := value (key w) x.
Lemma keyed w x : code w x=2*address w x + Nat.b2n (ask x).
Proof. unfold code,key,value,address,ask;destruct x as [|[|] xs];cbn;try lia. now rewrite firstn_nil. Qed.

Definition last_item {A} (xs:list A) := hd_error(rev xs).
Lemma last_append {A} (ys xs:list A) x : last_item (xs++[x]++ys) =
 match last_item ys with Some y=>Some y | None=>Some x end.
Proof. unfold last_item;rewrite !rev_app_distr;cbn [rev];destruct (rev ys);reflexivity. Qed.
Lemma last_snoc {A} (xs:list A) x : last_item(xs++[x])=Some x.
Proof. unfold last_item;rewrite rev_app_distr;reflexivity. Qed.

Definition eligible w a x := negb (ask x) && (address w x <=? a).
Definition highest w (xs:list bytes) := fold_right Nat.max 0 (map (address w) xs).
Lemma highest_bound w xs cap :
  (forall x,In x xs -> address w x<=cap) -> highest w xs<=cap.
Proof. induction xs;intro H;[cbn;lia|]. unfold highest in *;cbn;apply Nat.max_lub;[apply H;now left|apply IHxs;intros;apply H;now right]. Qed.
Lemma highest_ge w xs x : In x xs -> address w x<=highest w xs.
Proof. unfold highest;induction xs;[contradiction|];intros [<-|M];cbn;lia || (specialize(IHxs M);lia). Qed.
Lemma highest_perm w xs ys : Permutation xs ys -> highest w xs=highest w ys.
Proof. induction 1;unfold highest in *;cbn;lia. Qed.

(** Choose the greatest writable address at most [a], resolving duplicate
    writes at that address by their original input order. *)
Definition predecessor w (xs:list bytes) a :=
  let n:=highest w (filter (eligible w a) xs) in
  last_item (filter (fun x=>code w x =? 2*n) xs).
Definition group_of offwidth w x := address w x / 2^offwidth.
Definition check_source (equal:bool) (w offwidth:nat) (q:bytes) (v:option bytes) :=
 match v with Some x =>
  if (if equal then address w q =? address w x else group_of offwidth w q =? group_of offwidth w x)
  then Some x else None | None=>None end.
Definition reference equal w fw xs q := check_source equal w fw q (predecessor w xs (address w q)).

Lemma filter_filter {A} (p q:A->bool) xs :
 filter p (filter q xs)=filter (fun x=>q x && p x) xs.
Proof. induction xs;[reflexivity|];cbn;destruct(q a),(p a) eqn:E;cbn;rewrite ?E,IHxs;reflexivity. Qed.
Lemma filter_empty {A} (p:A->bool) xs : (forall x,In x xs -> p x=false)->filter p xs=[].
Proof. intro F;rewrite <- (filter_false xs);now apply filter_ext_in. Qed.
Lemma perm_filter {A} (p:A->bool) xs ys : Permutation xs ys -> Permutation (filter p xs) (filter p ys).
Proof.
  induction 1 as [|x l l' P IH|x y l|l l' l'' P IH Q J];cbn.
  - constructor.
  - destruct (p x);auto using perm_skip.
  - destruct (p x),(p y);auto using perm_swap,Permutation_refl.
  - eapply Permutation_trans;eassumption.
Qed.

Lemma group_max_filter w a xs : let ok:=eligible w a in
  let n:=highest w (filter ok xs) in
  filter (fun x=>code w x =? 2*n) xs =
  filter (fun x=>address w x =? n) (filter ok xs).
Proof.
  intros ok n;rewrite filter_filter.
  assert (M:n<=a).
  { apply highest_bound;intros x H;apply filter_In in H as [_ Y].
    unfold ok,eligible in Y;apply andb_true_iff in Y as [_ Z];now apply Nat.leb_le. }
  apply filter_ext;intro x;unfold ok,eligible;rewrite keyed.
  destruct (ask x);cbn [negb Nat.b2n andb];destruct (Nat.eqb_spec (address w x) n),
    (Nat.leb_spec (address w x) a);apply eq_true_iff_eq;rewrite ?andb_true_iff,?Nat.eqb_eq;intuition lia.
Qed.

Lemma sorted_eligible w a xs : StronglySorted Nat.le (map(code w) xs) ->
  StronglySorted Nat.le (map(address w) (filter (eligible w a) xs)).
Proof.
  induction xs as [|x xs IH];intro S;[constructor|];inversion S as [|? ? T F];subst.
  cbn [filter];destruct (eligible w a x) eqn:E;[|auto].
  cbn [map];constructor;[exact (IH T)|].
  apply Forall_forall;intros b Y;apply in_map_iff in Y as [y [<- Y]].
  apply filter_In in Y as [Y K]. rewrite Forall_forall in F;specialize (F _ (in_map _ _ _ Y)).
  rewrite !keyed in F;destruct (ask x),(ask y);cbn in F;lia.
Qed.
Lemma sorted_last_group w xs : StronglySorted Nat.le (map (address w) xs) ->
 last_item (filter (fun x=>address w x =? highest w xs) xs)=last_item xs.
Proof.
  induction xs as [|x xs IH] using rev_ind;intro S;[reflexivity|].
  assert (M:highest w (xs++[x]) = address w x).
  { apply Nat.le_antisymm;[|apply highest_ge,in_or_app;right;now left].
    apply highest_bound;intros y Y;apply in_app_or in Y as [Y|[<-|[]]];[|lia].
    rewrite map_app in S;cbn [map] in S.
    clear IH. induction xs as [|z zs IZ];[contradiction|].
    cbn [map app] in S;inversion S as [|? ? T F];subst.
    destruct Y as [<-|N];[rewrite Forall_forall in F;apply F,in_or_app;right;now left|auto]. }
  rewrite M,filter_app;cbn [filter];rewrite Nat.eqb_refl,!last_snoc;reflexivity.
Qed.
Lemma sorted_reference w xs a : StronglySorted Nat.le (map(code w) xs) ->
 predecessor w xs a=last_item(filter (eligible w a) xs).
Proof. intro S;unfold predecessor;rewrite (group_max_filter w a xs);apply sorted_last_group,sorted_eligible,S. Qed.

Lemma stable_reference w xs ys a : Permutation xs ys ->
 (forall k,filter (fun x=>code w x =? k) ys=filter(fun x=>code w x =? k) xs) ->
 predecessor w xs a=predecessor w ys a.
Proof.
  intros P St;unfold predecessor;rewrite (highest_perm w (perm_filter (eligible w a) P)).
  now rewrite St.
Qed.

Definition emit (x:bytes):RadixWordScan.word := if ask x then None else Some x.
Lemma carry_run xs : forall p q rest,
 nth_error (scan_words p (map emit (xs++q::rest))) (length xs)=
 Some (latest (match last_item (filter (fun x=>negb(ask x)) xs) with Some y=>Some y|None=>p end) (emit q)).
Proof.
  induction xs as [|x xs IH];intros p q rest;[reflexivity|].
  cbn [app map scan_words length nth_error];rewrite IH.
  cbn [filter];unfold emit at 1;destruct (ask x);cbn [negb latest];[reflexivity|].
  unfold last_item;cbn [rev];destruct (rev (filter (fun x=>negb(ask x)) xs));reflexivity.
Qed.

Lemma sorted_around {A} (f:A->nat) before x after :
 StronglySorted Nat.le (map f (before++x::after)) ->
 (forall y,In y before -> f y <= f x) /\ (forall y,In y after -> f x<=f y).
Proof.
  induction before as [|a before IH];intro S;cbn [map app] in S;inversion S as [|? ? T F];subst.
  - split;[contradiction|intros y Y;rewrite Forall_forall in F;apply F;now apply in_map].
  - destruct (IH T) as [L R];split;[|exact R];intros y [<-|Y];[|auto].
    rewrite Forall_forall in F;apply F;apply in_map,in_or_app;right;now left.
Qed.

Lemma write_prefix w before q after : ask q=true ->
 StronglySorted Nat.le (map (code w) (before++q::after)) ->
 filter (eligible w (address w q)) (before++q::after) =filter (fun x=>negb (ask x)) before.
Proof.
  intros Ask Ord;destruct (sorted_around _ _ _ _ Ord) as [L R];rewrite filter_app.
  assert (B:filter (eligible w (address w q)) before=filter (fun x=>negb(ask x)) before).
  { apply filter_ext_in;intros y Y;specialize(L y Y);unfold eligible;rewrite !keyed,Ask in L.
    destruct (ask y);cbn [negb andb Nat.b2n] in *;[reflexivity|apply (proj2 (Nat.leb_le _ _));lia]. }
  rewrite B;cbn [filter];unfold eligible at 1;rewrite Ask;cbn [negb andb].
  assert (Z:filter (eligible w (address w q)) after=[]). { apply filter_empty.
  intros y Y;specialize (R y Y);unfold eligible;rewrite !keyed,Ask in R.
  destruct (ask y);cbn [negb andb Nat.b2n] in *;[reflexivity|apply Nat.leb_gt;lia]. } now rewrite Z,app_nil_r.
Qed.

Theorem dispatch_exact equal w fw xs ys before q after :
 Permutation xs ys -> StronglySorted Nat.le (map(code w) ys) ->
 (forall k,filter (fun x=>code w x =? k) ys=filter (fun x=>code w x =? k) xs) ->
 ys=before++q::after -> ask q=true ->
 option_map (check_source equal w fw q) (nth_error (scan_words None (map emit ys)) (length before)) =
 Some (reference equal w fw xs q).
Proof.
  intros P Ord St E Q. unfold reference;rewrite (@stable_reference w xs ys (address w q) P St), sorted_reference by exact Ord.
  subst ys;rewrite carry_run,write_prefix by assumption;unfold emit;rewrite Q.
  cbn [latest];destruct (last_item (filter (fun x=>negb (ask x)) before));reflexivity.
Qed.

Lemma last_member {A} (xs:list A) x : last_item xs=Some x -> In x xs.
Proof. unfold last_item;rewrite in_rev;destruct (rev xs);cbn;[discriminate|intro E;injection E as <-;auto]. Qed.
Lemma last_none {A} (xs:list A) : last_item xs=None -> xs=[].
Proof. destruct xs as [|x xs] using rev_ind;[reflexivity|rewrite last_snoc;discriminate]. Qed.
Lemma same_key w x a : code w x=2*a <-> ask x=false /\ address w x=a.
Proof. rewrite keyed;destruct (ask x);cbn;intuition lia. Qed.

Theorem exact_read w fw xs q : reference true w fw xs q =
 last_item (filter (fun x=>code w x =? 2*address w q) xs).
Proof.
  unfold reference,predecessor.
  set (a:=address w q);set (n:=highest w (filter (eligible w a) xs)).
  pose proof (@highest_bound w (filter (eligible w a) xs) a) as Cap.
  assert (B:n<=a).
  { apply Cap;intros x H;apply filter_In in H as [_ Y];apply andb_true_iff in Y as [_ Z];now apply Nat.leb_le. }
  destruct (Nat.eq_dec n a) as [->|N].
  - destruct (last_item (filter (fun x=>code w x =? 2*a) xs)) as [x|] eqn:H;[|reflexivity].
    apply last_member,filter_In in H as [_ K];apply Nat.eqb_eq,same_key in K as [_ V].
    unfold check_source;fold a;now rewrite V,Nat.eqb_refl.
  - assert (Z:filter(fun x=>code w x =? 2*a) xs=[]).
    { apply filter_empty;intros y Y;apply Nat.eqb_neq;intro E;apply same_key in E as [D A].
      assert (In y (filter (eligible w a) xs)) by (apply filter_In;split;[exact Y|unfold eligible;now rewrite D,A,Nat.leb_refl]).
      pose proof (@highest_ge w _ y H);unfold n in *;lia. }
    rewrite Z;destruct (last_item (filter (fun x=>code w x =? 2*n) xs)) as [x|] eqn:H;[|reflexivity].
    apply last_member,filter_In in H as [_ K];apply Nat.eqb_eq,same_key in K as [_ V].
    unfold check_source;fold a;rewrite V;destruct (Nat.eqb_spec a n);[congruence|reflexivity].
Qed.

Lemma carry_before w xs ys before q after :
 Permutation xs ys -> StronglySorted Nat.le (map(code w) ys) ->
 (forall k,filter (fun x=>code w x =? k) ys=filter(fun x=>code w x =? k) xs) ->
 ys=before++q::after -> ask q=true ->
 nth_error (scan_words None (map emit ys)) (length before) =Some (predecessor w xs (address w q)).
Proof.
  intros P O S E Q;rewrite (@stable_reference w xs ys _ P S),sorted_reference by exact O.
  subst ys;rewrite carry_run,write_prefix by assumption;unfold emit;rewrite Q;cbn [latest].
  destruct(last_item(filter (fun x=>negb(ask x)) before));reflexivity.
Qed.

Fixpoint scan_layout (t:rope(cursor bytes)) : rope word :=
 match t with Leaf (_,x)=>Leaf(emit x) | RadixPartition.Fork l r=>RadixPartition.Fork (scan_layout l) (scan_layout r) end.
Lemma layout_contents t : RadixPartition.seq_of(scan_layout t) =
 map emit (map (@snd bytes bytes) (RadixPartition.seq_of t)).
Proof. induction t as [[k x]|l L r R];cbn;rewrite ?map_app,?L,?R;reflexivity. Qed.

Definition scan_result w bits xs (out:RadixInteraction.bank bytes) :=
 match out with
 | None=>True
 | Some t=>
    let ys:=map (@snd bytes bytes) (RadixPartition.seq_of t) in
    let lanes:=scan_layout t in
    exists work,
      RAMPortTrace.path RadixScanPorts.positive RadixScanPorts.table
        (forest (fun j=>RadixScanPorts.start (plane j lanes) None (var j)) (S bits))
        (6*RadixPartition.height lanes+3) work (forest (fun j=>output j lanes None) (S bits)) /\
      work+5*(S bits)=8*RadixPartition.leaves lanes*(S bits) /\
      forall before q after,ys=before++q::after -> ask q=true ->
      forall j,j<=bits ->
      nth_error (RadixScan.seq_of (snd(answer j lanes None))) (length before)=
       Some (bit_at j (predecessor w xs (address w q)))
 end.

Theorem physical_dispatch w bits xs (input:RadixInteraction.bank bytes) :
 opt_contents input=map (RadixOrder.pending (key w) 0) xs ->
 forall (A:Set) (i:A),exists out d work,
  RAMPortTrace.path RadixPorts.positive RadixPorts.table (diagram (Loop (S w) input) (var i)) d work
    (diagram (Answer out) (var i)) /\
  d<=1+S w*(3*(opt_height input+S w)+4) /\ work<=1+S w*(5*length xs+3) /\
  let ys:=map (@snd bytes bytes) (opt_contents out) in
  Permutation xs ys /\ StronglySorted Nat.le (map(code w) ys) /\
  (forall k,filter (fun x=>code w x =? k) ys=filter(fun x=>code w x =? k) xs) /\
  (forall equal fw before q after,ys=before++q::after -> ask q=true ->
    option_map (check_source equal w fw q) (nth_error (scan_words None (map emit ys)) (length before)) =
     Some(reference equal w fw xs q)) /\ scan_result w bits xs out.
Proof.
  intros C A i;assert (W:Forall (fun a=>length(key w a)<=S w) xs).
  { apply Forall_forall;intros x _;unfold key;rewrite length_firstn;lia. }
  destruct (@verified_sort (key w) (S w) input xs C W A i)
    as [out [d [v [Go [D [Cost [P [O St]]]]]]]].
  exists out,d,v;split;[exact Go|];split;[exact D|].
  assert (K:opt_leaves input=length xs) by (rewrite <-opt_length,C,length_map;reflexivity).
  split;[lia|];split;[exact P|];split;[exact O|];split;[exact St|];split.
  - intros;eapply dispatch_exact; [exact P|exact O|exact St|eassumption|assumption].
  - destruct out as [t|];[|exact I].
    destruct (@verified_word_scan bits (scan_layout t) None) as [u [Path [Cost' Read]]].
    exists u;split;[exact Path|];split;[exact Cost'|].
    intros before q after E Q j J;rewrite Read,layout_contents,nth_error_map by assumption.
    pose proof (@carry_before w xs _ before q after P O St E Q) as K0;exact (f_equal (option_map (bit_at j)) K0).
Qed.


Lemma eligible_bound w xs a : highest w (filter (eligible w a) xs)<=a.
Proof. apply highest_bound;intros x H;apply filter_In in H as [_ Y];apply andb_true_iff in Y as [_ Z];now apply Nat.leb_le. Qed.
Lemma maximum_member w xs : xs<>[] -> exists x, In x xs /\ address w x=highest w xs.
Proof.
  induction xs as [|x xs IH];[contradiction|];intro N.
  destruct xs as [|y ys];[exists x;split;[now left|unfold highest;cbn;lia]|].
  destruct (IH ltac:(discriminate)) as [z [Z E]];unfold highest;cbn [map fold_right].
  destruct (Nat.le_gt_cases (address w x) (highest w (y::ys))) as [L|G].
  - exists z;split;[now right|unfold highest in *;cbn in *;lia].
  - exists x;split;[now left|unfold highest in *;cbn in *;lia].
Qed.
Lemma no_predecessor w xs a : predecessor w xs a=None <-> filter(eligible w a) xs=[].
Proof.
  unfold predecessor;rewrite (group_max_filter w a xs);set (ys:=filter (eligible w a) xs).
  destruct ys as [|x ys];[split;reflexivity|]. split;[|discriminate].
  intro H;apply last_none in H;destruct (@maximum_member w (x::ys) ltac:(discriminate)) as [y [Y N]].
  assert (In y (filter (fun t=>address w t =? highest w (x::ys)) (x::ys)))
    by (apply filter_In;split;[exact Y|now apply Nat.eqb_eq]).
  rewrite H in H0;contradiction.
Qed.

Definition group_candidate w fw q x :=
 ask x=false /\ address w x<=address w q /\ group_of fw w x=group_of fw w q.
Theorem group_predecessor_total w fw xs q :
 (reference false w fw xs q=None <-> forall x, In x xs -> ~group_candidate w fw q x) /\
 (forall x,reference false w fw xs q=Some x -> In x xs /\ group_candidate w fw q x /\
    forall y,In y xs -> group_candidate w fw q y -> address w y<=address w x).
Proof.
  set (a:=address w q). set (ys:=filter (eligible w a) xs).
  assert (U:highest w ys<=a) by apply eligible_bound.
  assert (Y:forall x, In x xs -> group_candidate w fw q x -> In x ys).
  { intros x H [W [B G]];apply filter_In;split;[exact H|unfold eligible;rewrite W;apply Nat.leb_le;exact B]. }
  unfold reference;fold a;destruct (predecessor w xs a) as [v|] eqn:C.
  - pose proof C as V;unfold predecessor in V;fold ys in V;apply last_member,filter_In in V as [M E].
    apply Nat.eqb_eq,same_key in E as [D F].
    unfold check_source;destruct (Nat.eqb_spec (group_of fw w q) (group_of fw w v)) as [G|N].
    + split.
      * split;[discriminate|intro All;exfalso;eapply (All v M);unfold group_candidate;intuition lia].
      * intros x Eq;injection Eq as <-;split;[exact M|];split;[unfold group_candidate;intuition lia|].
        intros y H B;rewrite F;apply highest_ge;now apply Y.
    + split;[|intros x E;discriminate]. split;[|reflexivity]. intros _ x X Good;apply N.
      pose proof (@highest_ge w ys x (Y x X Good)) as Lower. destruct Good as [W [B G]].
      unfold group_of in G |- *;change (address w x / 2^fw=a / 2^fw) in G;change (a / 2^fw=address w v / 2^fw);rewrite F.
      pose proof (Nat.pow_nonzero 2 fw ltac:(lia)) as Pos.
      pose proof (Nat.Div0.div_le_mono _ _ (2^fw) Lower) as P.
      pose proof (Nat.Div0.div_le_mono _ _ (2^fw) U) as R;lia.
  - apply no_predecessor in C;fold ys in C;split;[|intros x H;discriminate].
    split;[|reflexivity];intros _ x H B;pose proof (Y x H B);rewrite C in H0;contradiction.
Qed.

Definition initial w (xs:list bytes) := pack_rows (Nat.log2_up (S(length xs)))
  (map (RadixOrder.pending (key w) 0) xs).
Lemma initial_contents w xs : opt_contents (initial w xs)=map (RadixOrder.pending (key w) 0) xs.
Proof.
  unfold initial;apply pack_rows_contents;rewrite length_map.
  eapply Nat.le_trans;[apply Nat.le_succ_diag_r|apply Nat.log2_up_le_pow2;lia].
Qed.

(** The reply's low fixed-width field is its home address. The next bit is
    the validity tag. On success the remaining field is the selected source. *)
Definition home_number w h (q:bytes) := number (firstn h (skipn (S w) q)).
Definition home_key h (r:bytes) := firstn h r.
Definition reply w h q (v:option bytes) :=
  digits h (home_number w h q) ++ match v with Some x=>true::x|None=>[false] end.
Lemma reply_home w h q v : value (home_key h) (reply w h q v)=home_number w h q.
Proof.
  unfold value,home_key,reply;rewrite firstn_app,digits_length,Nat.sub_diag,firstn_O,app_nil_r.
  rewrite firstn_all2 by (rewrite digits_length;lia);apply digits_number;unfold home_number.
  eapply Nat.lt_le_trans;[apply word_range|apply Nat.pow_le_mono_r;[lia|rewrite length_firstn;lia]].
Qed.

Fixpoint emitted equal w fw h (ys:list bytes) (carried:list word) : list bytes :=
 match ys, carried with
 | q::rest, v::vs=>let tail:=emitted equal w fw h rest vs in
   if ask q then reply w h q (check_source equal w fw q v)::tail else tail
 | _,_=>[] end.

Definition answers equal w fw h xs ys :=
 map (fun q=>reply w h q (reference equal w fw xs q)) (filter ask ys).
Lemma emitted_pointwise equal w fw h xs ys :
 forall vs,length vs=length ys ->
 (forall i q, nth_error ys i=Some q -> ask q=true ->
    nth_error vs i=Some(predecessor w xs (address w q))) ->
 emitted equal w fw h ys vs=answers equal w fw h xs ys.
Proof.
  unfold answers;induction ys as [|q ys IH];intros [|v vs] L H;try reflexivity;try discriminate.
  cbn [emitted filter];assert (T:emitted equal w fw h ys vs=map (fun q=>reply w h q (reference equal w fw xs q)) (filter ask ys)).
  { apply IH;[cbn in L;lia|intros i q' E Q;exact (H (S i) q' E Q)]. }
  rewrite T;destruct (ask q) eqn:Q;[|reflexivity].
  specialize (H 0 q eq_refl Q);injection H as ->;reflexivity.
Qed.
Lemma scan_length ys : forall init,length(scan_words init ys)=length ys.
Proof. induction ys;intros;cbn;auto. Qed.
Theorem emitted_correct equal w fw h xs ys :
 Permutation xs ys -> StronglySorted Nat.le (map(code w) ys) ->
 (forall k,filter (fun x=>code w x =? k) ys=filter(fun x=>code w x =? k) xs) ->
 Permutation (answers equal w fw h xs xs) (emitted equal w fw h ys (scan_words None(map emit ys))).
Proof.
  intros P O S;rewrite (@emitted_pointwise equal w fw h xs ys).
  - apply Permutation_map;now apply perm_filter.
  - now rewrite scan_length,length_map.
  - intros i q H Q;apply nth_error_split in H as [before [after [E N]]].
    rewrite <-N;eapply carry_before;eassumption.
Qed.

(** The second radix sort restores replies to increasing requester address.
    Sorting the request packets by address is compatible with repeated queries
    and with multiple writes to one address. Each request contributes one reply. *)
Theorem return_replies equal w fw h xs ys :
 Permutation xs ys -> StronglySorted Nat.le (map (code w) ys) ->
 (forall k,filter (fun x => code w x =? k) ys=filter(fun x=>code w x =? k) xs) ->
 let rows:=emitted equal w fw h ys (scan_words None(map emit ys)) in
 let t:=pack_rows (Nat.log2_up(S(length rows))) (map (RadixOrder.pending (home_key h) 0) rows) in
 forall (A:Set)(i:A), exists out d work,
 RAMPortTrace.path RadixPorts.positive RadixPorts.table (diagram (Loop h t) (var i)) d work (diagram (Answer out)(var i)) /\
 d<=1+h*(3*(Nat.log2_up(S(length rows))+h)+4) /\ work<=1+h*(5*length rows+3) /\
 let zs:=map (@snd bytes bytes) (opt_contents out) in
 Permutation (answers equal w fw h xs xs) zs /\ StronglySorted Nat.le (map(value(home_key h)) zs).
Proof.
  intros P O S rows t A i.
  assert (C:opt_contents t=map (RadixOrder.pending (home_key h) 0) rows).
  { apply pack_rows_contents;rewrite length_map;eapply Nat.le_trans;[apply Nat.le_succ_diag_r|apply Nat.log2_up_le_pow2;lia]. }
  assert (W:Forall (fun x=>length(home_key h x)<=h) rows)
    by (apply Forall_forall;intros x _;unfold home_key;rewrite length_firstn;lia).
  destruct (@verified_sort (home_key h) h t rows C W A i)
    as [out [d [v [Go [D [Cost [Perm [Ord _]]]]]]]].
  exists out,d,v;split;[exact Go|];split.
  - eapply Nat.le_trans;[exact D|]. apply Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.mul_le_mono_l,Nat.add_le_mono_r,pack_rows_height.
  - assert (L:opt_leaves t=length rows) by (rewrite <-opt_length,C,length_map;reflexivity).
    split;[rewrite <-L;exact (proj2 Cost)|split;[|exact Ord]];eapply Permutation_trans;[eapply emitted_correct;eassumption|exact Perm].
Qed.

(** Both sorts have concrete initial diagrams. The scan starts on bit
    planes of the first sort's actual output. The return sort starts on
    reply records formed from that scan's readback. *)
Theorem batch_ports equal w fw h bits xs (A:Set) (i:A) :
 let start:=initial w xs in exists sorted d work,
 RAMPortTrace.path RadixPorts.positive RadixPorts.table (diagram (Loop (S w) start) (var i)) d work (diagram (Answer sorted)(var i)) /\
 d<=1+S w*(3*(Nat.log2_up(S(length xs))+S w)+4) /\ work<=1+S w*(5*length xs+3) /\
 scan_result w bits xs sorted /\
 let ys:=map (@snd bytes bytes) (opt_contents sorted) in
 let rows:=emitted equal w fw h ys (scan_words None(map emit ys)) in
 let replies:=pack_rows (Nat.log2_up(S(length rows))) (map (RadixOrder.pending (home_key h) 0) rows) in
 exists out rd rw,
 RAMPortTrace.path RadixPorts.positive RadixPorts.table (diagram (Loop h replies)(var i)) rd rw (diagram (Answer out)(var i)) /\
 rd<=1+h*(3*(Nat.log2_up(S(length rows))+h)+4) /\ rw<=1+h*(5*length rows+3) /\
 let zs:=map (@snd bytes bytes) (opt_contents out) in
 Permutation (answers equal w fw h xs xs) zs /\ StronglySorted Nat.le (map(value(home_key h)) zs).
Proof.
  intro start;destruct (@physical_dispatch w bits xs start (initial_contents w xs) A i)
    as [out [d [v [Go [D [W [Perm [Ord [Stable [Correct Scan]]]]]]]]]].
  exists out,d,v;split;[exact Go|];split.
  - eapply Nat.le_trans;[exact D|]. apply Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.mul_le_mono_l,Nat.add_le_mono_r,pack_rows_height.
  - split;[exact W|];split;[exact Scan|]. exact (@return_replies equal w fw h xs _ Perm Ord Stable A i).
Qed.

Print Assumptions exact_read.
Print Assumptions group_predecessor_total.
Print Assumptions physical_dispatch.
Print Assumptions return_replies.
Print Assumptions batch_ports.
