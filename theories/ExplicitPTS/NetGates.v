From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetALU NetPropagate NetBatch NetMemory NetAccess.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
From PTSrk.ExplicitPTS Require PRAMProgram.
From Equations Require Import Equations.
Import ListNotations.

Lemma encode_bmap {A B h} (f:A->B)(g:B->tree)(t:bank A h) :
  encode g (bmap f t)=encode (fun a=>g(f a)) t.
Proof. induction t;cbn;congruence. Qed.
Lemma zip_trace {A B h} (a:A->tree) (b:B->tree) (x:bank A h) :
  forall y:bank B h, exists d v,trace (Job (Local Zip) (encode a x) [encode b y]) d v
  [encode (fun p=>Cell (a(fst p)) (b(snd p))) (zip x y)] /\ d<=4*S h /\ v+4<=6*2^h.
Proof.
  induction x;intros y.
  - dependent elimination y as [lane z]. exists 2,2;split;[do 2(eapply job;[reflexivity|]);constructor|cbn;lia].
  - dependent elimination y as [fork u v];rename h0 into h.
    destruct (IHx1 u) as [dl [vl [L [Dl Vl]]]],(IHx2 v) as [dr [vr [R [Dr Vr]]]].
    destruct (join_trace Fork1 _ _ _ _ L _ _ _ _ _ R eq_refl) as [dj [J D]].
    exists (S(S dj)),(S(S(2+vl+vr)));split;[do 2(eapply job;[reflexivity|]);exact J|rewrite Nat.pow_succ_r';lia].
Qed.
Definition physical s t := copyable t /\ agents t<=s.
Lemma broadcast_bank {A h} (f:A->tree) (t:bank A h) : forall v s,
  physical s v -> (forall a,physical s (f a)) ->exists d w,
  trace (Job Broadcast (encode f t) [v]) d w [encode (fun _=>v) t] /\
  d<=(h+1)*(3*s+6) /\ w+3*s+6<=(3*s+6)*2^(S h).
Proof.
  intros v s [Cv Av] F;pose proof (height_size _ Cv);induction t.
  - destruct (F a) as [C Ax];destruct (keep_after_erase _ (Leaf v) C) as [d [w [T [D W]]]].
    eexists;eexists;split;[eapply job;[reflexivity|exact T]|cbn [Nat.pow];lia].
  - destruct IHt1 as [dl [vl [L [Dl Vl]]]], IHt2 as [dr [vr [R [Dr Vr]]]].
    destruct (joined_copy _ Cv) as [dc [vc [C [D V]]]], (join_trace Fork1 _ _ _ _ L _ _ _ _ _ R eq_refl) as [dj [J B]].
    eexists;eexists;split;[eapply job;[reflexivity|];eapply wait_trace;[exact C|reflexivity|exact J]|].
    rewrite (Nat.pow_succ_r' 2 (S h));split;nia.
Qed.

Definition cell_operation m x := match m with Normalize => Wait StripZeros (Job ReverseBits x [Nil]) | Halve=>Job HalfWord x [] | Arithmetic op=>Job (Compute op) x []
  | SelectValue=>Job SelectFirst x [] | BlankZero=>Job FillBlank x [] end.
Lemma mapped {A h} m (f g:A->tree) (t:bank A h) s :
  (forall a, exists d w, trace (cell_operation m (f a)) d w [g a] /\ d<=s /\ w<=s) ->
  exists d w,trace (Job (MapLanes m) (encode f t) []) d w [encode g t] /\
  d<=3*h+s+2 /\ w+3<=(s+5)*2^h.
Proof.
  intros Cells;induction t.
  - destruct (Cells a) as [d [v [T [D V]]]];eexists;eexists;split.
    + eapply job;[reflexivity|];eapply wait_trace;[exact T|reflexivity|constructor].
    + cbn [Nat.pow];lia.
  - destruct IHt1 as [dl [vl [L [Dl Vl]]]], IHt2 as [dr [vr [R [Dr Vr]]]].
    destruct (join_trace Fork1 _ _ _ _ L _ _ _ _ _ R eq_refl) as [dj [J B]].
    eexists;eexists;split;[eapply job;[reflexivity|exact J]|rewrite Nat.pow_succ_r';split;[lia|nia]].
Qed.
Lemma choose_value xs l r s : physical s l -> physical s r -> length xs<=s -> exists d v,
  trace (Job SelectFirst (Cell (stream xs) (Cell l r)) []) d v
    [if number xs=?0 then r else l] /\ d<=8*s+10 /\ v<=8*s+10.
Proof.
  intros [L Al] [R Ar] B.
  assert (Go: forall p,length p<=s -> exists d v, trace (Job ChooseWord (stream p) [l;r]) d v
    [if number p=?0 then r else l] /\ d<=length p+6*s+7 /\ v<=length p+6*s+7).
  { induction p as [|[|] tl IH];intros P.
    - destruct (keep_after_erase _ r L) as [d [v [T [D V]]]];eexists;eexists;split;[eapply job;[reflexivity|exact T]|cbn [length];lia].
    - destruct (stream_size tl) as [C At]. assert (Ok:copyable(Cell(stream tl)r)) by (now constructor).
      destruct (keep_after_erase _ l Ok) as [d [v [T [D V]]]];eexists;eexists;split;[eapply job;[reflexivity|exact T]|cbn [length agents] in *;lia].
    - destruct (IH ltac:(cbn [length] in P;lia)) as [d [v [T [D V]]]]. eexists;eexists;split.
      + eapply job;[reflexivity|]. replace (number(false::tl)=?0) with (number tl=?0);[exact T|].
        cbn [number Nat.b2n];destruct (Nat.eqb_spec (number tl) 0), (Nat.eqb_spec (0+2*number tl) 0);try reflexivity;lia.
      + cbn [length];lia. }
  destruct (Go xs B) as [d [v [T [D V]]]];eexists;eexists;split;[do 2(eapply job;[reflexivity|]);exact T|lia].
Qed.

Lemma physical_bank {A h} (f:A->tree) (t:bank A h) cap : (forall x,physical cap (f x)) ->
  copyable(encode f t) /\ height(encode f t)<=h+cap+1 /\ agents(encode f t)+1<=(cap+2)*2^h.
Proof.
  intros B;induction t.
  - destruct (B a) as [C S0];pose proof(height_size _ C);split;[cbn;now constructor|cbn [height encode agents Nat.pow];lia].
  - destruct IHt1 as [C1 [D1 W1]],IHt2 as [C2 [D2 W2]];cbn [encode].
    split;[now constructor|cbn [height agents];rewrite Nat.pow_succ_r';split;[lia|nia]].
Qed.
Definition row_value def (v:option (list bool)) := match v with Some w=>w|None=>def end.
Lemma unwrap_bank {A h} (home:A->list bool) (value:A->option(list bool)) def (t:bank A h) w :
  length def<=w -> (forall a,length(home a)<=w) -> exists d v,
  trace (Job Unwrap (encode (fun a=>Cell(stream(home a))(optional stream(value a))) t) [stream def]) d v
  [encode (fun a=>stream(row_value def(value a))) t] /\
  d<=(h+1)*(6*w+12) /\ v+6*w+12<=(6*w+12)*2^(S h).
Proof.
  intros Len H;destruct (stream_size def) as [C A0];pose proof(height_size _ C).
  induction t.
  - destruct (stream_size (home a)) as [Ch Ah];destruct (joined_erase _ Ch) as [de [ve [E [De Ve]]]];
      pose proof(height_size _ Ch);pose proof(H a);destruct (value a) as [v|] eqn:V.
    + destruct (keep_after_erase _ (Leaf(stream v)) C) as [dc [vc [K [D W]]]].
      assert (T:trace (Job UseDefault (Leaf(stream v)) [stream def]) (S dc) (S vc) [Leaf(stream v)])
        by (eapply job;[reflexivity|exact K]).
      destruct (join_trace DiscardLeft _ _ _ _ E _ _ _ _ _ T eq_refl) as [dj [J B]].
      eexists;eexists;split;[cbn [encode];rewrite V;do 2(eapply job;[reflexivity|]);exact J|cbn [Nat.pow];lia].
    + assert (T:trace (Job UseDefault Nil [stream def]) 1 1 [Leaf(stream def)]) by
        (eapply job;[reflexivity|constructor]).
      destruct (join_trace DiscardLeft _ _ _ _ E _ _ _ _ _ T eq_refl) as [dj [J B]].
      eexists;eexists;split;[cbn [encode];rewrite V;do 2(eapply job;[reflexivity|]);exact J|cbn [Nat.pow];lia].
  - destruct IHt1 as [dl [vl [L [Dl Vl]]]],IHt2 as [dr [vr [R [Dr Vr]]]].
    destruct (joined_copy _ C) as [dc [vc [Cp [Dc Vc]]]],(join_trace Fork1 _ _ _ _ L _ _ _ _ _ R eq_refl) as [dj [J D]].
    eexists;eexists;split;[eapply job;[reflexivity|];eapply wait_trace;[exact Cp|reflexivity|exact J]|].
    rewrite (Nat.pow_succ_r' 2 (S h));split;nia.
Qed.
From PTSrk.ExplicitPTS Require VectorMachine BatchMemory.
Definition fetch_span h w := access_span h w+(h+1)*(10*(w+h+1)+30)+8.
Definition fetch_work h w := access_work h w+(24*(w+h+1)+50)*2^(S h)+8.
Theorem fetch_words {h} w (m q:bank (list bool) h) def :
  bounded_bits w m -> bounded_bits w q -> length def<=w ->
  exists d v (out:bank (list bool) h),
  trace (Job FetchPair (Cell(encode stream m)(Cell(encode stream q)(stream def))) []) d v [encode stream out] /\
  (forall i,i<2^h -> number(read out i)=VectorMachine.lookup (bmap number m) (number def) (number(read q i))) /\
  bounded_bits (w+h+1) out /\ d<=fetch_span h w /\ v<=fetch_work h w.
Proof.
  intros M Q Ldef;set (k:=w+h+1).
  destruct (read_batch _ _ _ _ M Q) as [da [va [bankout [A [Val [Da Va]]]]]].
  set (home:=fun p:packet*option packet=>clip k homebits (fst p)).
  set (value:=fun p:packet*option packet=>answer ask (clip k addr) (clip k contents) (fst p)(snd p)).
  set (repr:=fun p=>Cell (stream(home p)) (optional stream(value p))).
  change (trace (Job Access (encode stream m) [encode stream q]) da va [encode repr bankout]) in A.
  assert (Hv:forall p,match value p with None=>True|Some a=>length a<=k end).
  { intros [x y];unfold value,answer;cbn [fst snd];destruct (ask x),y; cbn;
    unfold clip;try rewrite length_firstn;repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn;try rewrite length_firstn;auto;lia. }
  assert (Hw:forall p,length(home p)<=k) by (intro;unfold home,clip;rewrite length_firstn;lia).
  assert (Cap:forall p,physical (2*k+4) (repr p)).
  { intros p;unfold repr; destruct (stream_size(home p)) as [Ch Ah];pose proof(Hw p);
    specialize (Hv p);destruct (value p) as [x|]; cbn [optional];
    try destruct (stream_size x) as [Cx Ax];unfold physical;split;try (repeat constructor;assumption);
    cbn [agents];lia. }
  dependent elimination bankout as [fork lo hi];rename h0 into h.
  destruct (physical_bank repr lo _ Cap) as [C [HC AC]],(joined_erase _ C) as [de [ve [E [De Ve]]]].
  destruct (unwrap_bank home value def hi k ltac:(unfold k;lia) Hw) as [du [vu [U [Du Vu]]]].
  destruct (join_trace DiscardLeft _ _ _ _ E _ _ _ _ _ U eq_refl) as [dj [J Dj]].
  eexists;eexists;exists (bmap (fun p=>row_value def(value p)) hi);split.
  - do 2(eapply job;[reflexivity|]);eapply wait_trace;[exact A|reflexivity|]. rewrite encode_bmap.
    eapply job;[reflexivity|exact J].
  - split.
    + intros i I;specialize (Val (i+2^h) ltac:(rewrite Nat.pow_succ_r';lia));rewrite read_r in Val.
      rewrite bmap_read;apply (f_equal snd) in Val.
      change (option_map number (value (read hi i))=BatchMemory.source_value (bmap number m)(bmap number q)(i+2^h)) in Val.
      unfold BatchMemory.source_value in Val;destruct (Nat.ltb_spec0 (i+2^h) (2^h));[lia|].
      replace (i+2^h-2^h) with i in Val by lia;rewrite bmap_read in Val.
      unfold VectorMachine.lookup;destruct (value (read hi i)),(BatchMemory.fetch _ _);cbn in *;congruence.
    + split.
      * intros i I;rewrite bmap_read;specialize (Hv (read hi i));destruct (value (read hi i));cbn in *;unfold k in *;lia.
      * unfold fetch_span,fetch_work;fold k. rewrite Nat.pow_succ_r' in Vu |- *.
        split;[clear -Dj De Du Da HC;unfold k in *;nia|clear -Ve AC Vu Va;nia].
Qed.

Lemma map_relation {A B} h m (f:A->tree) (g:B->tree) (R:A->B->Prop) (s:nat) (t:bank A h) :
  (forall i,i<2^h ->exists y d v,trace (cell_operation m (f(read t i))) d v [g y] /\
    R (read t i) y /\ d<=s /\ v<=s) ->
  exists (out:bank B h) d v,trace (Job (MapLanes m) (encode f t) []) d v [encode g out] /\
    (forall i,i<2^h -> R (read t i)(read out i)) /\ d<=3*h+s+2 /\ v+3<=(s+5)*2^h.
Proof.
  induction t as [x|h l L r Right];intros P.
  - destruct (P 0 ltac:(cbn;lia)) as [y [d [v [T [Y [D V]]]]]].
    exists(lane y);eexists;eexists;split;[eapply job;[reflexivity|];eapply wait_trace;[exact T|reflexivity|constructor]|].
    split;[intros;exact Y|cbn [Nat.pow];lia].
  - assert (Pl:forall i,i<2^h ->exists y d v,trace (cell_operation m (f(read l i))) d v [g y] /\
        R (read l i) y /\ d<=s /\ v<=s).
    { intros i I;specialize(P i ltac:(rewrite Nat.pow_succ_r';lia));now rewrite !read_l in P by lia. }
    assert (Pr:forall i,i<2^h ->exists y d v,trace (cell_operation m (f(read r i))) d v [g y] /\
        R (read r i) y /\ d<=s /\ v<=s).
    { intros i I;specialize(P (i+2^h) ltac:(rewrite Nat.pow_succ_r';lia));now rewrite !read_r in P. }
    destruct (L Pl) as [a [dl [vl [TL [OL [Dl Vl]]]]]],(Right Pr) as [b [dr [vr [TR [OR [Dr Vr]]]]]].
    destruct (join_trace Fork1 _ _ _ _ TL _ _ _ _ _ TR eq_refl) as [dj [J D]].
    exists(fork a b);eexists;eexists;split;[eapply job;[reflexivity|exact J]|]. split.
    + intros i I;destruct (Nat.lt_ge_cases i (2^h));[rewrite !read_l by lia;apply OL;lia|].
      replace i with ((i-2^h)+2^h) by lia;rewrite !read_r;apply OR;rewrite Nat.pow_succ_r' in I;lia.
    + rewrite Nat.pow_succ_r';split;[lia|nia].
Qed.
Lemma trim_trace xs : exists d v,trace(cell_operation Normalize (stream xs)) d v [stream(canonical xs)] /\
  d<=3*length xs+5 /\ v<=3*length xs+5.
Proof.
  pose proof(reversed_trace xs []) as T;rewrite app_nil_r in T.
  destruct(drop_zeros_trace(rev xs)) as [d [v [U [D V]]]];rewrite length_rev in D,V.
  eexists;eexists;split;[eapply wait_trace;[exact T|reflexivity|exact U]|lia].
Qed.
