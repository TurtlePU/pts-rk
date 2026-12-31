From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixRankBits RadixRankPorts
 RadixReplyTraversal RadixGatherSeed RadixScatterPair RadixScatterPairPorts RadixScatterNext.
Import ListNotations.
Set Implicit Arguments.
Record descriptor:Set:=Descriptor {parent:bytes; left_addr:bytes;right_addr:bytes}.
Definition fixed aw x:=length(parent x)=aw /\ length(left_addr x)=aw /\ length(right_addr x)=aw.
Definition source x:=(parent x,left_addr x++right_addr x).
Definition qr:=rope(bytes*bytes).
Definition dirs:=(qr*rope bytes)%type.
Definition dir_join(_:unit)(l r:dirs):dirs:=(Fork(fst l)(fst r),Fork(snd l)(snd r)).
Definition two p l r hi hj:dirs:=(Fork(Leaf(l,false::hi))(Leaf(r,true::hj)),Leaf p).
Definition source_graph:=rmap source.
Definition blank(t:rope descriptor):=rmap(fun _=>@nil bool)t.
Definition seedbank(t:rope descriptor):=seed(rmap(fun a=>(a,true))t).
Definition tagged(t:rope descriptor):=units(blank t).
Definition shape_join(_:unit):rope descriptor->rope descriptor->rope descriptor:=@Fork descriptor.
Definition shape(t:rope descriptor):action (rope descriptor) unit (rope descriptor):=
 match t with Leaf _=>Emit t|Fork l r=>ForkJobs tt l r end.
Lemma shape_exec t:exists d w,finishes shape shape_join(Job t)d w t /\ d<=3*RadixPartition.height t+1 /\ w+3<=4*RadixPartition.leaves t.
Proof. induction t as [x|l [d [v [L [D V]]]] r [e [u [R [E U]]]]].
 - exists 1,1;split;[apply emit_run;reflexivity|cbn;lia].
 - destruct(@fork_run _ _ _ shape shape_join (Fork l r) _ _ _ _ _ _ _ _ _ eq_refl L R)as [k [Run B]].
   eexists;eexists;split;[exact Run|];cbn [RadixPartition.height RadixPartition.leaves];lia.
Qed.
Fixpoint original(t:RadixRankBits.bank descriptor):rope descriptor:=match t with
 |lane _ _ x=>Leaf x |branch _ _ _ l r=>Fork(original l)(original r)end.
Fixpoint erase(t:RadixRankBits.bank descriptor):RadixRankBits.bank bytes:=match t with
 |lane b bs _=>lane b bs [] |branch b c d l r=>branch b c d(erase l)(erase r)end.
Definition addresses h t:=Nat.iter h (@RadixRankBits.pass descriptor)(seedbank t).
Lemma seed_base t:original(seedbank t)=t /\ erase(seedbank t)=tagged t.
Proof. induction t;[split;reflexivity|];destruct IHt1,IHt2;unfold seedbank,tagged,blank,units in *;cbn [rmap seed original erase] in *;split;congruence. Qed.
Lemma up_shape t:original(snd(up t))=original t /\ up(erase t)=(fst(up t),erase(snd(up t))).
Proof.
 induction t as [b bs x|c o a l [L X] r [R Y]];[split;reflexivity|]. cbn [up erase];rewrite X,Y.
 destruct(up l)as [u l'],(up r)as [v r'];cbn [fst snd original erase] in *;split;congruence.
Qed.
Lemma down_shape t:forall v,original(down v t)=original t /\ down v(erase t)=erase(down v t).
Proof. induction t as [b bs x|c o a l L r R];intro v;[split;reflexivity|]. destruct(L v),(R(RadixRankBits.digit v a o));cbn [down original erase];split;congruence. Qed.
Lemma numbered_shape h t:original(addresses h t)=t /\ erase(addresses h t)=Nat.iter h (@RadixRankBits.pass bytes)(tagged t).
Proof. induction h;[apply seed_base|].
 set (u:=addresses h t)in *;change (original(RadixRankBits.pass u)=t /\ erase(RadixRankBits.pass u)=RadixRankBits.pass(Nat.iter h(@RadixRankBits.pass bytes)(tagged t))).
 destruct IHh as [O E];rewrite <-E;unfold RadixRankBits.pass;destruct(up_shape u)as [A B],(down_shape(snd(up u)) false)as [C D].
 rewrite C,A,B;cbn [snd];auto.
Qed.
Lemma addressed_width h t:RadixRankBits.width(addresses h t)h.
Proof. unfold addresses,seedbank;pose proof(@width_iter _ _ _ h(seed_width(rmap(fun x:descriptor=>(x,true))t)))as W;now rewrite Nat.add_0_r in W. Qed.
Lemma numbered_payloads h t:length(seq_of t)<=2^h ->
 RadixRankBits.result(addresses h t)=combine(seq_of t)(seq 0(length(seq_of t))).
Proof.
 intro Cap;unfold addresses,seedbank;rewrite prefix_readback,mapped_contents.
 assert(T:forall xs j,j+length xs<=2^h ->
 map(fun '(x,n)=>(x,n mod 2^h))(prefixes(map(fun x:descriptor=>(x,true))xs)j)=combine xs(seq j(length xs))).
 { induction xs;intros j N;[reflexivity|];cbn [prefixes map length seq combine];rewrite Nat.mod_small by (cbn in N;lia).
   f_equal;replace(j+Nat.b2n true)with(S j)by(cbn;lia);apply IHxs;cbn in N;lia. }
 apply T,Cap.
Qed.

Inductive scalar:Set:=
 | Seal(be:bytes)(x:descriptor)
 | Index(be hi hj p lr:bytes)
 | Parent(p l r rp rl hi hj:bytes)
 | LeftBit(b:bool)(p l r rp rl hi hj:bytes)
 | RestoreP(xs p rl r hi hj:bytes)
 | RestoreL(xs l p r hi hj:bytes).
Definition digest q:dirs:=match q with
 |Seal be x=>two(parent x)(left_addr x)(right_addr x)(rev be)(rev be)
 |Index be hi hj p lr=>two p (firstn(length p)lr)(skipn(length p)lr)(rev be++hi)(rev be++hj)
 |Parent p l r rp rl hi hj=>two(rev rp++p)(rev rl++l)r hi hj
 |LeftBit b p l r rp rl hi hj=>two((rev rp++[b])++p)(rev rl++l)r hi hj
 |RestoreP xs p rl r hi hj=>two(rev xs++p)(rev rl)r hi hj
 |RestoreL xs l p r hi hj=>two p(rev xs++l)r hi hj end.
Definition fuel q:=match q with
 |Seal be x=>length be+3*length(parent x)+length(left_addr x)+5
 |Index be _ _ p lr=>length be+3*length p+Nat.min(length p)(length lr)+4
 |Parent p l _ rp rl _ _=>3*length p+length l+length rp+length rl+3
 |LeftBit _ p l _ rp rl _ _=>3*length p+length l+length rp+length rl+5
 |RestoreP xs _ rl _ _ _=>length xs+length rl+2|RestoreL xs _ _ _ _ _=>length xs+1 end.
Definition next(q:scalar):scalar+dirs:=match q with
 |Seal be x=>inl(Index be [] [](parent x)(left_addr x++right_addr x))
 |Index (b::bs)i j p lr=>inl(Index bs(b::i)(b::j)p lr)
 |Index [] i j p lr=>inl(Parent p(firstn(length p)lr)(skipn(length p)lr)[][]i j)
 |Parent(b::p) l r rp rl i j=>inl(LeftBit b p l r rp rl i j)
 |Parent [] _ r rp rl i j=>inl(RestoreP rp [] rl r i j)
 |LeftBit b p(a::l)r rp rl i j=>inl(Parent p l r(b::rp)(a::rl)i j)
 |LeftBit _ _ [] _ _ _ _ _=>inr(two [] [] [] [] [])
 |RestoreP(b::xs)p rl r i j=>inl(RestoreP xs(b::p)rl r i j)
 |RestoreP [] p rl r i j=>inl(RestoreL rl [] p r i j)
 |RestoreL(b::xs)l p r i j=>inl(RestoreL xs(b::l)p r i j)
 |RestoreL [] l p r i j=>inr(two p l r i j)
 end.
Definition good q:=match q with
 |Seal _ x=>length(parent x)=length(left_addr x)
 |Index _ _ _ p lr=>length p<=length lr
 |Parent p l _ _ _ _ _=>length p=length l
 |LeftBit _ p l _ _ _ _ _=>S(length p)=length l | _=>True end.
Lemma split_lr (p l r:bytes):length p=length l ->firstn(length p)(l++r)=l /\ skipn(length p)(l++r)=r.
Proof. intros ->;rewrite firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag;cbn;rewrite app_nil_r;auto. Qed.
Lemma scalar_step q:good q->match next q with inl u=>digest q=digest u /\ fuel q=S(fuel u) /\ good u
 |inr x=>digest q=x /\ fuel q=1 end.
Proof.
 destruct q as [be [p l r]|[|b be] i j p lr|[|b p] l r rp rl i j|b p [|a l] r rp rl i j|
 [|b xs] p rl r i j|[|b xs] l p r i j];cbn [good next digest fuel parent left_addr right_addr length rev List.app];
 intros H;try discriminate;rewrite ?length_firstn,?app_nil_r,<-?app_assoc;cbn [List.app length];
 try (rewrite !Nat.min_l by lia);try (repeat split;auto;lia).
 all:try (destruct(split_lr p l r H)as [L R];rewrite L,R,length_app;rewrite Nat.min_l by lia;repeat split;try reflexivity;lia).
 destruct l;try discriminate;rewrite app_nil_r;repeat split;lia.

Qed.

Definition sound x:=length(parent x)=length(left_addr x).
Definition valid t:=Forall sound(seq_of(original t)).
Inductive request:Type:= Zip(t:RadixRankBits.bank descriptor)(ok:valid t)
 |Inspect(t:RadixRankBits.bank descriptor)(ok:valid t)
 |Word(s:scalar)(ok:good s).
Arguments Zip t ok:clear implicits. Arguments Inspect t ok:clear implicits. Arguments Word s ok:clear implicits.
Definition split_valid c o a l r(V:valid(branch c o a l r)):valid l /\valid r:=proj1(Forall_app _ _ _)V.
Definition leaf_valid b bs x(V:valid(lane b bs x)):sound x:=Forall_inv V.
Definition safe_result(v:scalar+dirs):=match v with inl u=>good u|inr _=>True end.
Definition advance_word(v:scalar+dirs):safe_result v->action request unit dirs:=
 match v with inl u=>fun P=>Again(Word u P)|inr x=>fun _=>Emit x end.
Lemma safe_next s:good s->safe_result(next s).
Proof. intro G;pose proof(scalar_step s G)as T;destruct(next s);cbn [safe_result];tauto. Qed.
Definition scalar_action s G:=advance_word(next s)(safe_next s G).
Definition act(q:request):action request unit dirs:=match q with
 |Zip t H=>Again(Inspect t H)
 |Inspect (lane b bs x) H=>Again(Word (Seal bs x)(leaf_valid H))
 |Inspect(branch c o a l r) H=>ForkJobs tt(Zip l(proj1(split_valid H)))(Zip r(proj2(split_valid H)))
 |Word s H=>scalar_action s H end.
Lemma word_exec s:forall G,finishes act dir_join(Job(Word s G))(fuel s)(fuel s)(digest s).
Proof.
 remember(fuel s)as n eqn:E;revert s E;induction n as [n IH]using lt_wf_ind;intros s E G.
 pose proof(scalar_step s G)as T. assert(A:act(Word s G)=advance_word(next s)(safe_next s G))by reflexivity.
 remember (safe_next s G)as P in A;clear HeqP;revert P A;destruct(next s)as [u|x]eqn:R;intros P A.
 - destruct T as [D [F V]]. rewrite D,E,F;eapply again_run;[exact A|apply IH;lia].
 - destruct T as [D F];rewrite D,E,F;apply emit_run;exact A.
Qed.
Fixpoint built(t:RadixRankBits.bank descriptor):dirs:=match t with
 |lane _ be x=>two(parent x)(left_addr x)(right_addr x)(rev be)(rev be)
 |branch _ _ _ l r=>dir_join tt(built l)(built r)end.
Lemma zip_exec t h aw (V:valid t):RadixRankBits.width t h->Forall(fixed aw)(seq_of(original t))->
 exists d w,finishes act dir_join(Job(Zip t V))d w(built t) /\
 d<=4*RadixRankPorts.height t+h+4*aw+7 /\ w+4<=(h+4*aw+11)*RadixRankPorts.leaves t.
Proof.
 revert V;induction t as [b bs x|c off a l L r R];intros V H W.
 - inversion W as [|? ? [P [X Y]] _];cbn [RadixRankBits.width] in H.
   set(s:=Seal bs x);exists(2+fuel s),(2+fuel s);split.
   + eapply again_run;[reflexivity|];eapply again_run;[reflexivity|apply word_exec].
   + unfold s;cbn [RadixRankPorts.height RadixRankPorts.leaves fuel];split;lia.
 - destruct H as [Hl Hr];apply Forall_app in W as [Wl Wr].
   destruct(L(proj1(split_valid V))Hl Wl)as [d [v [Go [D B]]]],
    (R(proj2(split_valid V))Hr Wr)as [e [u [Finish [E C]]]].
   destruct(@fork_run _ _ _ act dir_join (Inspect(branch c off a l r)V) _ _ _ _ _ _ _ _ _ eq_refl Go Finish)as [k [Run T]].
   eexists;eexists;split;[eapply again_run;[reflexivity|exact Run]|].
   cbn [RadixRankPorts.height RadixRankPorts.leaves];rewrite Nat.mul_add_distr_l;split;lia.
Qed.
