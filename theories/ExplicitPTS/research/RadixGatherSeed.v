From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixRankBits RadixRankPorts
 RadixReplyTraversal SparseViewNames SparseSeams RadixLevelGather.
Import ListNotations.
Set Implicit Arguments.

Definition pad v (t:option(rope bytes)):=match t with
 |None=>Leaf(repeat false v)|Some u=>Fork u(Leaf(repeat false v)) end.
Lemma padded_contents v t:seq_of(pad v t)=opt_contents t++[repeat false v].
Proof. destruct t;reflexivity. Qed.
Definition units(t:rope bytes):=seed(rmap(fun bs=>(bs,true))t).
Fixpoint swapped(t:RadixRankBits.bank bytes):RadixRankBits.bank bytes:=match t with
 |lane _ be tok=>lane false(rev tok)(false::rev be++repeat false(length be))
 |branch _ _ _ l r=>branch false false false (swapped l)(swapped r) end.
Definition numbered f t:=Nat.iter f (@pass bytes)(units t).
Definition level_zero f v t:=swapped(numbered f(pad v t)).

Inductive scalar:Set:=
 | Count(xs tmp zeros token:bytes) | Reverse(xs tmp zeros token:bytes)
 | Address(xs slot token:bytes) | Token(xs be site:bytes).
Definition digest q:RadixRankBits.bank bytes:=match q with
 |Count xs tmp z tok=>lane false(rev tok)(false::(rev xs++tmp)++repeat false(length xs)++z)
 |Reverse xs tmp z tok=>lane false(rev tok)(false::(rev tmp++xs)++z)
 |Address xs slot tok=>lane false(rev tok)(false::rev xs++slot)
 |Token xs be site=>lane false (rev xs++be)site end.
Definition fuel q:=match q with
 |Count xs tmp _ tok=>3*length xs+2*length tmp+length tok+4
 |Reverse xs tmp _ tok=>2*length xs+length tmp+length tok+3
 |Address xs _ tok=>length xs+length tok+2|Token xs _ _=>length xs+1 end.
Definition move q:scalar+RadixRankBits.bank bytes:=match q with
 |Count(b::xs)t z v=>inl(Count xs(b::t)(false::z)v)
 |Count [] t z v=>inl(Reverse t [] z v)
 |Reverse(b::xs)t z v=>inl(Reverse xs(b::t)z v)
 |Reverse [] t z v=>inl(Address t z v)
 |Address(b::xs)z v=>inl(Address xs(b::z)v)
 |Address [] z v=>inl(Token v [](false::z))
 |Token(b::xs)t s=>inl(Token xs(b::t)s)
 |Token [] t s=>inr(lane false t s) end.
Lemma zeros_slide n z:repeat false n++false::z=false::repeat false n++z.
Proof. induction n;cbn;congruence. Qed.
Lemma scalar_step q:match move q with inl u=>digest q=digest u /\ fuel q=S(fuel u)
 |inr x=>digest q=x /\ fuel q=1 end.
Proof.
 destruct q as [[|b xs] t z v|[|b xs]t z v|[|b xs]z v|[|b xs] t s];
 cbn [move digest fuel rev repeat length List.app];rewrite ?app_nil_r,<-?app_assoc,?zeros_slide;
 split;try reflexivity;cbn [length];try lia.
Qed.
Inductive req:Type:=Flag(t:rope bytes)|Swap(t:RadixRankBits.bank bytes)|Word(q:scalar).
Definition join (_:unit)(l r:RadixRankBits.bank bytes):=branch false false false l r.
Definition step q : action req unit (RadixRankBits.bank bytes):=match q with
 |Flag(Leaf x)=>Emit(lane true [] x)|Flag(Fork l r)=>ForkJobs tt(Flag l)(Flag r)
 |Swap(lane _ bs x)=>Again(Word(Count bs [] [] x))|Swap(branch _ _ _ l r)=>ForkJobs tt(Swap l)(Swap r)
 |Word s=>match move s with inl k=>Again(Word k)|inr z=>Emit z end end.
Lemma word_exec s:finishes step join(Job(Word s))(fuel s)(fuel s)(digest s).
Proof.
 remember(fuel s)as n eqn:E;revert s E;induction n as [n IH]using lt_wf_ind;intros s E.
 pose proof(scalar_step s)as H;destruct(move s)as [r|z]eqn:R;destruct H as [G F];rewrite G.
 - rewrite E,F;eapply again_run;[cbn [step];now rewrite R|];apply IH;lia.
 - rewrite E,F;apply emit_run;cbn [step];now rewrite R.
Qed.
Lemma flag_exec t:exists d w,finishes step join(Job(Flag t))d w(units t) /\
 d<=3*RadixPartition.height t+1 /\ w+3<=4*RadixPartition.leaves t.
Proof. induction t as [x|l [d [v [L [D V]]]] r [e [u [R [E U]]]]].
 - exists 1,1;split;[apply emit_run;reflexivity|cbn;lia].
 - destruct(@fork_run _ _ _ step join (Flag(Fork l r)) _ _ _ _ _ _ _ _ _ eq_refl L R)as [k [Run B]].
   eexists; eexists;split;[exact Run|];cbn [RadixPartition.height RadixPartition.leaves];lia.
Qed.
Fixpoint token_width(t:RadixRankBits.bank bytes)v:=match t with lane _ _ x=>length x=v
 |branch _ _ _ l r=>token_width l v /\ token_width r v end.
Lemma swap_exec t f v:RadixRankBits.width t f->token_width t v->
 exists d w,finishes step join(Job(Swap t))d w(swapped t) /\
 d<=3*RadixRankPorts.height t+3*f+v+5 /\ w+3<=(3*f+v+8)*RadixRankPorts.leaves t.
Proof. induction t as [b bs x|c e a l L r R];intros W X.
 - pose proof (word_exec(Count bs [] [] x))as T. cbn [digest fuel length rev List.app] in T.
   rewrite !app_nil_r in T. exists(S(fuel(Count bs [] [] x))),(S(fuel(Count bs [] [] x)));split.
   + eapply again_run;[reflexivity|exact T].
   + cbn [fuel length RadixRankPorts.height RadixRankPorts.leaves];cbn [RadixRankBits.width token_width] in W,X;lia.
 - destruct W as [W Z],X as [X Y],(L W X)as [d [v1 [Run [D V]]]],(R Z Y)as [d' [v2 [Run' [E U]]]].
   destruct(@fork_run _ _ _ step join (Swap(branch c e a l r)) _ _ _ _ _ _ _ _ _ eq_refl Run Run')as [k [B K]].
   eexists;eexists;split;[exact B|];cbn [RadixRankPorts.height RadixRankPorts.leaves];split;[lia|rewrite Nat.mul_add_distr_l;lia].
Qed.

Lemma only_originals data vs : sites data vs 1=map Original(seq 0(S(length data))).
Proof.
 unfold sites;etransitivity;[|apply app_nil_r];apply f_equal;generalize(seq 0(length vs));intro is;induction is as [|i is IH];[reflexivity|].
 cbn [flat_map];assert (crossing_blocks 0 (widths(get_view vs i))1=[]).
 { destruct(crossing_blocks 0 (widths(get_view vs i))1)as [|k ks]eqn:E;[reflexivity|].
   assert (I:In k(crossing_blocks 0(widths(get_view vs i))1)) by (rewrite E;now left).
   apply crossing_blocks_exact in I as [p [_ K]];[lia|lia]. }
 now rewrite H,IH.
Qed.
Fixpoint offset_rows (xs:list bytes)(i:nat):=match xs with []=>[]|x::ys=>(x,i)::offset_rows ys(S i)end.
Lemma numbered_rows f t :length(seq_of t)<=2^f ->
 RadixRankBits.result(numbered f t)=offset_rows(seq_of t)0.
Proof.
 unfold numbered,units;rewrite prefix_readback,mapped_contents. 
 assert (Aux:forall xs j,j+length xs<=2^f ->
 map(fun '(x,n)=>(x,n mod 2^f))(prefixes(map(fun x:bytes=>(x,true))xs)j)=offset_rows xs j).
 { induction xs as [|x xs IH];intros j H;[reflexivity|];cbn [length] in H.
   cbn [prefixes map offset_rows Nat.b2n];rewrite Nat.mod_small by lia;f_equal;replace(j+1)with(S j)by lia;apply IH;lia. }
 intro H;apply Aux;lia.
Qed.
Lemma rank_shape t f:RadixRankPorts.leaves(numbered f t)=RadixPartition.leaves t /\ RadixRankPorts.height(numbered f t)=RadixPartition.height t.
Proof.
 induction f.
 - change (RadixRankPorts.leaves(units t)=RadixPartition.leaves t /\ RadixRankPorts.height(units t)=RadixPartition.height t). induction t;[split;reflexivity|]. destruct IHt1,IHt2;unfold units in *;cbn [units rmap seed RadixRankPorts.height RadixRankPorts.leaves RadixPartition.height RadixPartition.leaves] in *;split;congruence.
 - 
 change (RadixRankPorts.leaves(pass(numbered f t))=RadixPartition.leaves t /\ RadixRankPorts.height(pass(numbered f t))=RadixPartition.height t).
 destruct(sweep_shape(numbered f t) false)as [L [H _]],(sweep_shape(snd(up(numbered f t))) false)as [_ [_ [A B]]].
 unfold pass;rewrite A,B,L,H;apply IHf.
Qed.
Lemma number_width t f:RadixRankBits.width(numbered f t) f.
Proof. unfold numbered,units;pose proof(@width_iter _ _ _ f(seed_width(rmap(fun x:bytes=>(x,true))t)))as W;now rewrite Nat.add_0_r in W. Qed.
Lemma tokens_width t v:token_width t v <-> Forall(fun e:bytes*nat=>length(fst e)=v)(RadixRankBits.result t).
Proof. induction t as [b bs x|c e a l L r R];cbn [token_width RadixRankBits.result];[split;[intro;repeat constructor;assumption|intro H;inversion H;assumption]|rewrite Forall_app,L,R;reflexivity]. Qed.
Lemma tokens_numbered f t v:Forall(fun x:bytes=>length x=v)(seq_of t)->token_width(numbered f t)v.
Proof.
 intro H;apply tokens_width;unfold numbered,units;rewrite prefix_readback,mapped_contents,Forall_map.
 assert (T:forall xs j,Forall(fun x:bytes=>length x=v)xs ->
 Forall(fun a:bytes*nat=>length(fst a)=v)(prefixes(map(fun x=>(x,true))xs)j)).
 { induction xs;intros j Good;[constructor|]. inversion Good;cbn [prefixes map];constructor;[assumption|apply IHxs;assumption]. }
 eapply Forall_impl;[intros [x n] W;exact W|apply T,H].
Qed.
Lemma digits_zero n:digits n 0=repeat false n. Proof. induction n;cbn;congruence. Qed.
Lemma swap_results t f:RadixRankBits.width t f ->
 RadixRankBits.result(swapped t)=map (fun '(x,n)=>(RadixLevelGather.bits f (Original n),number x))(RadixRankBits.result t).
Proof.
 induction t as [b bs x|c o a l L r R];intros W.
 - cbn [RadixRankBits.width] in W;cbn [swapped RadixRankBits.result map rev_involutive RadixLevelGather.bits];rewrite rev_involutive,digits_zero.
   assert (Eq:digits f (number(rev bs))=rev bs).
   { apply binary_injective;[rewrite digits_length,length_rev;lia|apply digits_number;rewrite <-W;apply bounded_digits]. }
   rewrite Eq,W;reflexivity.
 - cbn [RadixRankBits.width] in W;cbn [swapped RadixRankBits.result];rewrite map_app,L,R by tauto;reflexivity.
Qed.
Lemma offset_map xs :forall i,map(fun '(x,n)=>(Original n,number x))(offset_rows xs i)=combine(map Original(seq i(length xs)))(map number xs).
Proof. induction xs;intro;cbn;congruence. Qed.
Lemma numbered_nth xs pad_ : forall i,
 map(fun '(x,s)=>(Original s,number x))(offset_rows xs i)=
 map(fun k=>(Original(i+k),nth k(map number xs)pad_))(seq 0(length xs)).
Proof.
 induction xs as [|x ys IH];intro i;[reflexivity|]. cbn [length seq offset_rows map nth];rewrite Nat.add_0_r;f_equal.
 rewrite (IH (S i)). rewrite <-(seq_shift (length ys) 0),map_map. apply map_ext;intro j;cbn [nth];f_equal;f_equal;lia.
Qed.
Lemma append_padding xs:forall i,nth i(xs++[0])0=nth i xs 0.
Proof. induction xs;intros [|i];cbn;auto;destruct i;reflexivity. Qed.
Lemma zero_word v:number(repeat false v)=0.
Proof. induction v;cbn;rewrite ?IHv;reflexivity. Qed.
Theorem initial_names f v t vs rank:
 S(length(opt_contents t))<=2^f ->
 RadixRankBits.result(level_zero f v t)=
 map(fun '(s,n)=>(RadixLevelGather.bits f s,n))(build(map number(opt_contents t))0 vs rank 0).
Proof.
 intro Cap;unfold level_zero;rewrite (@swap_results (numbered f(pad v t)) f (number_width _ _)).
 rewrite numbered_rows by (rewrite padded_contents,length_app;cbn;lia).
 set (xs:=seq_of(pad v t)).
 replace (map(fun '(x,n)=>(bits f(Original n),number x))(offset_rows xs 0))
   with (map(fun '(s,n)=>(bits f s,n))(map(fun '(x,n)=>(Original n,number x))(offset_rows xs 0))).
 2:{ rewrite map_map;apply map_ext;intros [x n];reflexivity. }
 rewrite (numbered_nth xs 0 0);f_equal. cbn [build];rewrite only_originals,map_map.
 unfold xs;rewrite padded_contents,length_app,map_app,length_map;cbn [length map];rewrite zero_word,Nat.add_1_r.
 apply map_ext;intro j;cbn [token literal Nat.add];f_equal;rewrite append_padding,Nat.add_0_r;reflexivity.
Qed.
Print Assumptions initial_names.
