From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetCompare NetControl NetPropagate NetBatch NetMemory.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork BatchMemory.
Import ListNotations.

Record packet := Packet { ask:bool; addr: list bool; homebits:list bool; contents:list bool }.
Definition packet_entry := entry ask addr homebits contents.
Fixpoint tag {h} (req:bool) (path:list bool) (t:bank (list bool) h) : bank packet h :=
  match t with lane v => lane (if req then Packet true v path [] else Packet false path path v)
  | fork l r => fork (tag req (false::path) l) (tag req (true::path) r) end.
Definition packets {h} (m q:bank (list bool) h) := fork (tag false [false] m) (tag true [true] q).

Lemma tag_lane {h} (t:bank (list bool) h) : forall req path i,i<2^h ->
  exists bits, length bits=h+length path /\ number bits=2^h*number path+i /\
  read (tag req path t) i=if req then Packet true (read t i) bits [] else Packet false bits bits (read t i).
Proof.
  induction t as [v|h l L r R];intros req path i I.
  - change (i<1) in I;replace i with 0 by lia;exists path;cbn [tag read Nat.pow Nat.add];intuition lia.
  - cbn [tag]. destruct (Nat.lt_ge_cases i (2^h)) as [B|B].
    + rewrite !read_l by assumption. destruct (L req (false::path) i B) as [bits [Len [N P]]].
      exists bits;rewrite Nat.pow_succ_r';cbn [length number Nat.b2n] in *;intuition nia.
    + set (j:=i-2^h). assert (J:j<2^h) by (unfold j;rewrite Nat.pow_succ_r' in I;lia).
      replace i with (j+2^h) by (unfold j;lia).
      rewrite !read_r. destruct (R req (true::path) j J) as [bits [Len [N P]]].
      exists bits;rewrite Nat.pow_succ_r';cbn [length number Nat.b2n] in *;unfold j in *;intuition nia.
Qed.
Lemma tag_trace {h} (t:bank (list bool) h) : forall req path limit,h+length path<=limit ->
  exists d v, trace (Job (TagBank req) (encode stream t) [stream path]) d v
    [encode packet_entry (tag req path t)] /\
  d<=(h+1)*(3*limit+9) /\ v+3*limit+9<=(3*limit+9)*2^(S h).
Proof.
  induction t;intros req path lim Size;destruct (stream_size path) as [C A].
  all:destruct (joined_copy _ C) as [dc [vc [Cp [Dc Vc]]]];pose proof (height_size _ C).
  - destruct req.
    + exists 1,1;split;[eapply job;[reflexivity|constructor]|cbn [Nat.pow];lia].
    + eexists;eexists;split;[eapply job;[reflexivity|];eapply wait_trace;[exact Cp|reflexivity|constructor]|cbn [Nat.pow];lia].
  - destruct (IHt1 req (false::path) lim ltac:(cbn [length];lia)) as [d [v [T [D V]]]],
      (IHt2 req (true::path) lim ltac:(cbn [length];lia)) as [e [u [R [E U]]]].
    destruct (join_trace Fork1 _ _ _ _ T _ _ _ _ _ R eq_refl) as [dj [J D0]].
    eexists;eexists;split;[eapply job;[reflexivity|];eapply wait_trace;[exact Cp|reflexivity|exact J]|].
    rewrite (Nat.pow_succ_r' 2 (S h));split;nia.
Qed.

Definition clip w (f:packet->list bool) (a:packet) := firstn w (f a).
Definition within w a := length (addr a)<=w /\ length (homebits a)<=w /\ length(contents a)<=w.
Definition bounded_bits {h} w (t:bank (list bool) h) := forall i, i<2^h -> length(read t i)<=w.
Lemma tags_within {h} (m q:bank (list bool) h) w : bounded_bits w m -> bounded_bits w q ->
  forall i,i<2^S h->within (w+h+1) (read (packets m q) i).
Proof.
  intros M Q i I;unfold packets;destruct (Nat.lt_ge_cases i (2^h)) as [B|B].
  - rewrite read_l by assumption;destruct (tag_lane m false [false] i B) as [path [L [_ P]]];rewrite P.
    specialize (M i B);cbn [within addr homebits contents length] in *;unfold within;cbn;lia.
  - set (j:=i-2^h). assert (J:j<2^h) by (unfold j;rewrite Nat.pow_succ_r' in I;lia).
    replace i with (j+2^h) by (unfold j;lia);rewrite read_r.
    destruct (tag_lane q true [true] j J) as [path [L [_ P]]];rewrite P.
    specialize (Q j J);cbn [length] in L;unfold within;cbn;lia.
Qed.
Lemma clip_entry w a : within w a ->
  entry ask (clip w addr) (clip w homebits) (clip w contents) a=packet_entry a.
Proof.
  intros [A [H V]];unfold packet_entry,entry,item,keybits,operand,data,clip;now rewrite !firstn_all2 by lia.
Qed.
Lemma encode_ext {A h} (f g:A->tree) (t:bank A h) :
  (forall i,i<2^h->f(read t i)=g(read t i))->encode f t=encode g t.
Proof.
  induction t;intros E;cbn [encode].
  - f_equal;apply (E 0);cbn;lia.
  - f_equal.
    + apply IHt1;intros i I;specialize (E i ltac:(rewrite Nat.pow_succ_r';lia));now rewrite !read_l in E by lia.
    + apply IHt2;intros i I;specialize (E (i+2^h) ltac:(rewrite Nat.pow_succ_r';lia));now rewrite !read_r in E.
Qed.

Lemma message_layout h (m q:bank (list bool) h) w : bounded_bits w m -> bounded_bits w q ->
  let k:=w+h+1 in
  let msg:=message_at ask (clip k addr) (clip k homebits) (clip k contents) (2^h) in
  bmap msg (packets m q)=assemble (bmap number m) (bmap number q) /\
  (forall i,i<2^S h -> let a:=read (packets m q) i in
    number(clip k homebits a)=BatchMemory.home (2^h) (msg a)).
Proof.
  intros M Q k msg.
  assert (Fields: forall i (I:i<2^S h), let a:=read (packets m q) i in
    clip k addr a=addr a /\ clip k homebits a=homebits a /\ clip k contents a=contents a).
  { intros i I;destruct (tags_within m q w M Q i I) as [A [H V]];unfold clip,k;rewrite !firstn_all2 by lia;auto. }
  split;[apply bank_ext|];intros i I;destruct (Fields i I) as [A [H V]]; unfold msg,message_at.
  all: rewrite ?bmap_read,?A,?H,?V;unfold packets,BatchMemory.assemble;
    destruct (Nat.lt_ge_cases i (2^h)) as [B|B].
  all: try solve [rewrite !read_l by assumption;destruct (tag_lane m false [false] i B) as [p [Lp [N P]]];
      rewrite P;cbn [ask addr homebits contents BatchMemory.home] in *;cbn in N;
      rewrite ?tabulate_read,?bmap_read by assumption; f_equal;lia].
  all: set (j:=i-2^h);assert (J:j<2^h) by (unfold j;rewrite Nat.pow_succ_r' in I;lia);
    replace i with (j+2^h) by (unfold j;lia);rewrite !read_r;
    destruct (tag_lane q true [true] j J) as [p [Lp [N P]]];rewrite P;
    cbn [ask addr homebits contents BatchMemory.home] in *;cbn in N;
    rewrite ?tabulate_read,?bmap_read by assumption;f_equal;lia.
Qed.
Definition access_span h w := let k:=w+h+1 in (h+1)*(3*(h+1)+9)+NetBatch.span_bound k (S h)+4.
Definition access_work h w := let k:=w+h+1 in 2*((3*(h+1)+9)*2^(S h))+NetBatch.work_bound k (S h)+4.

(** Bare word banks are the entire input: address tags and return-home
    keys are constructed on the descent. A request outside the bank
    receives None. The first half contains the preserved memory. *)
Theorem read_batch h w (m q:bank (list bool) h) : bounded_bits w m -> bounded_bits w q ->
  let k:=w+h+1 in exists d v (out:bank (packet*option packet) (S h)),
    trace (Job Access (encode stream m) [encode stream q]) d v
      [encode (row ask (clip k addr) (clip k homebits) (clip k contents)) out] /\
    (forall i,i<2^S h-> answer_at ask (clip k addr) (clip k homebits) (clip k contents) (read out i)
       =(i,source_value (bmap number m) (bmap number q) i)) /\
    d<=access_span h w /\ v<=access_work h w.
Proof.
  intros M Q k. destruct (tag_trace m false [false] (h+1) ltac:(cbn;lia)) as [dm [vm [TM [DM VM]]]],
     (tag_trace q true [true] (h+1) ltac:(cbn;lia)) as [dq [vq [TQ [DQ VQ]]]].
  destruct (join_trace Fork1 _ _ _ _ TM _ _ _ _ _ TQ eq_refl) as [dj [J D]].
  assert (Fits:forall a,length (clip k addr a)<=k /\ length(clip k homebits a)<=k /\ length(clip k contents a)<=k)
    by (intros;unfold clip;rewrite !length_firstn;lia).
  destruct (gather_trace ask (clip k addr) (clip k homebits) (clip k contents) k Fits _ (packets m q))
    as [dg [vg [G [Dg Vg]]]].
  assert (Input:encode (entry ask (clip k addr) (clip k homebits) (clip k contents)) (packets m q)
       =encode packet_entry (packets m q)).
  { apply encode_ext;intros i I;apply clip_entry;exact (tags_within _ _ _ M Q i I). }
  rewrite Input in G. eexists;eexists;eexists;split.
  - eapply job with (s:=Wait StartGather (Join Fork1 (Job (TagBank false) (encode stream m) [Bit false Nil])
      (Job (TagBank true) (encode stream q) [Bit true Nil])));[destruct m;reflexivity|].
    eapply wait_trace;[exact J|reflexivity|exact G].
  - split.
    + destruct (message_layout _ _ _ _ M Q) as [P Hs].
      pose proof (packet_refinement _ _ _ _ _ _ _ _ P Hs) as R.
      intros i I;pose proof (f_equal (fun t=>read t i) R) as E0;cbn beta in E0.
      rewrite bmap_read,BatchMemory.gather_exact in E0 by assumption;exact E0.
    + unfold access_span,access_work;fold k;lia.
Qed.

Lemma strip_keys {A} (key:A->list bool) (payload:A->tree) w : (forall x,length(key x)<=w) ->
  forall h (t:bank A h),exists d v,trace (Job Strip (encode (item key payload) t) []) d v
    [encode payload t] /\ d<=3*h+3*w+6 /\ v+3<=(3*w+9)*2^h.
Proof.
  intros W h t;induction t.
  - destruct (stream_size (key a)) as [C Size].
    destruct (keep_after_erase _ (Leaf (payload a)) C) as [d [v [T [D V]]]].
    eexists;eexists;split;[do 2(eapply job;[reflexivity|]);exact T|pose proof(W a);cbn [Nat.pow];lia].
  - destruct IHt1 as [d [v [L [D V]]]],IHt2 as [e [u [R [E U]]]].
    destruct (join_trace Fork1 _ _ _ _ L _ _ _ _ _ R eq_refl) as [dj [J B]].
    eexists;eexists;split;[eapply job;[reflexivity|exact J]|rewrite Nat.pow_succ_r';split;[lia|nia]].
Qed.

Theorem exclusive_write {A} (payload:A->tree) h w (t:bank (list bool*A) h) :
  (forall i,i<2^h -> length(fst(read t i))<=w /\ number(fst(read t i))<2^h) ->
  (forall i j,i<2^h -> j<2^h -> number(fst(read t i))=number(fst(read t j))->i=j) ->
  exists d v (out:bank A h), trace (Job WriteBank (encode (item fst (fun p=>payload(snd p))) t) []) d v [encode payload out] /\
    (forall i,i<2^h -> read out (number(fst(read t i)))=snd(read t i)) /\
    d<=sort_span w h+3*h+3*w+8 /\ v<=sort_work w h+(3*w+9)*2^h+2.
Proof.
  intros Limit Unique. set (key:=fun p:list bool*A=>firstn w (fst p)).
  assert (W:forall a,length(key a)<=w) by (intro;unfold key;rewrite length_firstn;lia).
  set (val:=fun p:list bool*A=>payload(snd p)).
  destruct (sort_trace key val w W _ true t) as [ds [vs [S0 [Ds Vs]]]].
  set (out:=sort h (key_value key) true t). destruct (strip_keys key val w W _ out) as [d [v [T [D V]]]].
  assert (E:encode (item key val) t=encode (item fst val) t).
  { apply encode_ext;intros i I;unfold item,key;rewrite firstn_all2 by (apply Limit;lia);reflexivity. }
  rewrite E in S0. eexists;eexists;exists (bmap snd out);split.
  - eapply job with (s:=Wait StripKeys (Job (Sort true) (encode (item fst val) t) []));[destruct t;reflexivity|].
    eapply wait_trace;[exact S0|reflexivity|].
    assert (F:forall k (b:bank (list bool*A) k),encode payload (bmap snd b)=encode val b).
    { intros;induction b;cbn [bmap encode];[reflexivity|now f_equal]. } rewrite F;exact T.
  - split;[|lia]. set (name:=fun p:list bool*A=>(key_value key p,snd p)).
    assert (H: forall i,i<2^h->fst(read (bmap name t) i)=number(fst(read t i))).
    { intros;rewrite bmap_read;unfold name,key_value,key;cbn;rewrite firstn_all2 by (apply Limit;lia);reflexivity. }
    intros i I;pose proof (scatter_exact (bmap name t)
      ltac:(intros j J;rewrite H by assumption;apply Limit;lia)
      ltac:(intros j k J K;rewrite !H by assumption;apply Unique;assumption) i I) as F.
    unfold return_home in F;rewrite (sort_map name (key_value key) fst (fun x=>eq_refl)),H in F by assumption.
    rewrite !bmap_read in F;apply (f_equal snd) in F;rewrite bmap_read;exact F.
Qed.
