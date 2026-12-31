From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortRuleIntegrity.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixRankBits RadixRankPorts RadixInstalledRank
 RadixReplyTraversal RadixOpenPorts RadixGatherSeed RadixGatherSeedPorts.
From PTSrk.ExplicitPTS.research Require RadixLevelHost RadixAdjacentPorts RadixDensePorts RadixScatterNextHost RadixScatterNext.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Import RadixLevelHost.
Local Abbreviation rank := RadixLevelHost.seed_rank.
Definition obj {A:Set} x:term symbol A:=material(RadixOpenPorts.lit init x).
Definition job {A:Set} q(x:term symbol A):=equation(obj(look q))(agent(RadixOpenPorts.form init(op q))[x]).
Definition done_ {A:Set} t(x:term symbol A):=equation(node(Init Done)[obj(rows t)])x.
Lemma traversal {A:Set} q d w b (o:term symbol A):finishes RadixGatherSeed.step RadixGatherSeed.join(Job q)d w b ->
 RAMPortTrace.path positive table (job q o)d w(done_ b o).
Proof. intro F;exact(@installed _ _ init RadixGatherSeedPorts.positive positive RadixGatherSeedPorts.table table init_positive init_table
 _ _ _ look op response first second RadixGatherSeed.step RadixGatherSeed.join (@entered)
 ltac:(intros ? [] x;reflexivity) ltac:(intros ? [] l r;reflexivity) A _ _ _ _ o F). Qed.
Lemma encoded_bits {A:Set} bs:@obj A(word bs)=material (RadixOpenPorts.lit rank(RadixRankPorts.bits bs)).
Proof. induction bs;unfold obj in *;cbn [word RadixRankPorts.bits RadixOpenPorts.lit material map];cbn [init];congruence. Qed.
Lemma encoded_rank {A:Set} t:obj(rows t)=@RadixInstalledRank.value symbol rank A t.
Proof. pose proof (@encoded_bits A)as E;unfold obj in E;induction t;unfold obj,RadixInstalledRank.value in *;cbn [obj rows RadixRankPorts.tree RadixOpenPorts.lit material map];rewrite ?E,?IHt1,?IHt2;reflexivity. Qed.
Definition input {A:Set} v f t(o:term symbol A):=equation
 (match t with None=>node(rank RadixRankPorts.End)[]|Some a=>obj(raw a)end)
 (node(Init Boot)[obj(word(repeat false v));RadixInstalledRank.counter rank f;o]).
Theorem token_seed {A:Set} v f t(o:term symbol A):Forall(fun x:bytes=>length x=v)(opt_contents t) ->
 let p:=pad v t in let K:=RadixPartition.leaves p in let H:=RadixPartition.height p in
 exists d w,RAMPortTrace.path positive table (input v f t o)d w (equation(RadixInstalledRank.value rank(level_zero f v t))o) /\
 d<=1+(3*H+1)+1+(1+f*(6*H+5))+(3*H+3*f+v+5)+1 /\
 w<=1+4*K+1+(1+f*(8*K+3))+(3*f+v+8)*K+1.
Proof.
 intros Width p K H. assert (Good:Forall(fun x:bytes=>length x=v)(seq_of p)).
 { unfold p;rewrite padded_contents,Forall_app;split;[exact Width|constructor;[apply repeat_length|constructor]]. }
 set (out:=node(Init Out)[o]). set (cont:=node(Init ToNumber)[RadixInstalledRank.counter rank f;out]).
 destruct(flag_exec p)as [a [b [Flagged [A1 B1]]]].
 destruct(@RadixInstalledRank.run symbol rank positive table (fun _=>eq_refl) seed_rank_table
 f (units p) A (node(Init Swap)[out]))as [dr [Run D]].
 destruct (@swap_exec (numbered f p) f v (number_width _ _)(tokens_numbered f p Good)) as [c [j [Swapped [Dc J]]]].
 destruct (rank_shape p 0) as [L Hv];change (RadixRankPorts.leaves(units p)=K) in L;change (RadixRankPorts.height(units p)=H) in Hv.
 destruct (rank_shape p f) as [N M];change (RadixRankPorts.leaves(numbered f p)=K) in N;change (RadixRankPorts.height(numbered f p)=H) in M.
 change (dr<=1+f*(6*RadixRankPorts.height(units p)+5)) in D. change (c<=3*RadixRankPorts.height(numbered f p)+3*f+v+5) in Dc.
 change (j+3<=(3*f+v+8)*RadixRankPorts.leaves(numbered f p)) in J. rewrite Hv in D;rewrite M in Dc;rewrite N in J;fold H in A1;fold K in B1.
 set (wr:=f*(2*(4*RadixRankPorts.leaves(units p)-3)+3)+1).
 exists(1+(a+(1+(dr+(c+1))))),(1+(b+(1+(wr+(j+1)))));split.
 - eapply RAMPortTrace.step with (u:=job(RadixGatherSeed.Flag p)cont);[apply firing;destruct t as [[x|l r]|];reflexivity|].
   eapply link;[apply traversal,Flagged|].
   eapply RAMPortTrace.step with(u:=RadixInstalledRank.start rank f(units p)(node(Init Swap)[out]));[|].
   + apply firing. change (encounter positive table (node(Init Done)[obj(rows(units p))])cont=Some(RadixInstalledRank.start rank f(units p)(node(Init Swap)[out]))).
     rewrite encoded_rank;reflexivity.
   + eapply link;[exact Run|]. eapply link with(h:=done_ (swapped(numbered f p))out).
     * change (Nat.iter f (@pass bytes)(units p)) with (numbered f p). rewrite <-encoded_rank.
       exact (traversal out Swapped).
     * apply one,firing;unfold done_;rewrite encoded_rank;reflexivity.
 - unfold wr;rewrite L;split;[lia|]. assert (B:f*(2*(4*K-3)+3)<=f*(8*K+3)) by (apply Nat.mul_le_mono_l;lia);lia.
Qed.

Print Assumptions token_seed.

Lemma swapped_layout f v t:RadixRankBits.width t f -> token_width t v ->
 RadixScatterNext.address_width(swapped t)(RadixLevelGather.aw f) /\ RadixRankBits.width(swapped t)v /\
 RadixRankPorts.height(swapped t)=RadixRankPorts.height t /\ RadixRankPorts.leaves(swapped t)=RadixRankPorts.leaves t.
Proof. induction t as [b bs x|c o a l L r R];intros W X.
 - cbn [swapped RadixScatterNext.address_width RadixRankBits.width token_width length RadixLevelGather.aw] in *;rewrite length_app,!length_rev,repeat_length;repeat split;try reflexivity;unfold RadixLevelGather.aw;lia.
 - destruct W as [W Z],X as [X Y],(L W X)as [La [Lv [Lh Lc]]],(R Z Y)as [Ra [Rv [Rh Rc]]].
   cbn [swapped RadixScatterNext.address_width RadixRankBits.width RadixRankPorts.height RadixRankPorts.leaves];rewrite Lh,Lc,Rh,Rc;tauto.
Qed.
Theorem seed_dispatch {A:Set} v f t q(a o:term symbol A):
 let aw:=RadixLevelGather.aw f in let p:=pad v t in let K:=RadixPartition.leaves p in let H:=RadixPartition.height p in
 let u:=level_zero f v t in
 Forall (fun x:bytes=>length x=v)(opt_contents t) -> Forall(fun e:bytes*bytes=>length(fst e)=aw)(seq_of q) ->
 exists d w,RAMPortTrace.path positive table (input v f t(RadixScatterNextHost.saved_continuation aw q a o))d w
 (beside(equation a(rename sort(RadixPorts.tree(RadixScatterNext.archives u))))
 (RadixScatter.scatter_start sort (S aw)(Some(Fork(RadixScatterNext.writes u)(RadixScatterNext.queries q)))o)) /\
 d<=1+(3*H+1)+1+(1+f*(6*H+5))+(3*H+3*f+v+5)+1+(3*Nat.max H(RadixPartition.height q)+2*v+2*aw+9) /\
 w<=1+4*K+1+(1+f*(8*K+3))+(3*f+v+8)*K+1+((2*v+2*aw+8)*K+(2*aw+6)*RadixPartition.leaves q).
Proof.
 intros aw p K H u W Q. assert(TW:Forall(fun x:bytes=>length x=v)(seq_of p)).
 { unfold p;rewrite padded_contents,Forall_app;split;[exact W|constructor;[apply repeat_length|constructor]]. }
 destruct(@swapped_layout f v(numbered f p)(number_width _ _)(tokens_numbered f p TW))as [Ad [Va [HT LC]]].
 fold u aw in Ad,Va,HT,LC. destruct (@RadixScatterNextHost.dispatch_saved A aw v u q a o Ad Va Q)
 as [e [z [Next [E Z]]]]. destruct (@token_seed A v f t (RadixScatterNextHost.saved_continuation aw q a o) W)as [d [w [Run [D B]]]].
 fold u K H in Run,D,B. unfold RadixInstalledRank.value in Run;rewrite <-lit_term in Run.
 exists(d+e),(w+z);split;[eapply link;[exact Run|exact Next]|].
 destruct (rank_shape p f)as [L He];assert (HH:RadixRankPorts.height u=H) by (etransitivity;[exact HT|exact He]).
 assert (KK:RadixRankPorts.leaves u=K) by (etransitivity;[exact LC|exact L]).
 change(e<=3*Nat.max(RadixRankPorts.height u)(RadixPartition.height q)+2*v+2*aw+9)in E.
 change(z<=(2*v+2*aw+8)*RadixRankPorts.leaves u+(2*aw+6)*RadixPartition.leaves q)in Z.
 rewrite HH in E;rewrite KK in Z;split;apply Nat.add_le_mono;assumption.
Qed.
Print Assumptions seed_dispatch.
