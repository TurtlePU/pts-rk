From PTSrk.ExplicitPTS.research Require RadixScatterNextParallel.
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixSortedRead
 RadixLookup RadixScatter RadixOccurrenceGroups RadixReplyTraversal RadixOpenPorts SparseViewNames
 RadixGatherDirectory RadixScatterNextInputs RadixScatterNextPieceBank RadixScatterNextPieceHost RadixScatterNextPiecePath.
From PTSrk.ExplicitPTS.research Require RadixGatherDirectoryHost RadixGatherPairHost RadixScatterNextAffinePorts RadixScatterNextPiecePairs
 RadixScatterNextResolve RadixScatterNextAffineRows RadixLevelGather RadixScatterPairPorts RadixLevelHost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition paired {A B} (f:A->B)(g:A->B) (xs:list A):=flat_map(fun x=>[f x;g x])xs.
Fixpoint expand {A B}(f:A->B)(g:A->B)(t:rope A):rope B:=match t with
 |Leaf x=>Fork(Leaf(f x))(Leaf(g x))|Fork l r=>Fork(expand f g l)(expand f g r)end.
Lemma count {A B}(f g:A->B) xs:length(paired f g xs)=2*length xs.
Proof. unfold paired;induction xs;cbn [flat_map List.app length]in *;lia. Qed.
Lemma first_pairs {A B}(f g:A->B) i:forall xs,firstn(2*i)(paired f g xs)=paired f g(firstn i xs).
Proof. induction i;intros [|x xs];try reflexivity. replace(2*S i)with(S(S(2*i)))by lia;cbn [paired flat_map List.app firstn];f_equal;f_equal;apply IHi. Qed.
Lemma skip_pairs {A B}(f g:A->B) i:forall xs,skipn(2*i)(paired f g xs)=paired f g(skipn i xs).
Proof. induction i;intros [|x xs];try reflexivity. replace(2*S i)with(S(S(2*i)))by lia;cbn [paired flat_map List.app skipn];apply IHi. Qed.
Lemma expand_join {A B}(f g:A->B) l r:option_map(expand f g)(append l r)=append(option_map(expand f g)l)(option_map(expand f g)r).
Proof. destruct l,r;reflexivity. Qed.
Lemma packed_pairs {A B}(f g:A->B) h:forall xs,length xs<=2^h->
 pack_rows(S h)(paired f g xs)=option_map(expand f g)(pack_rows h xs).
Proof. induction h;intros xs C.
 - destruct xs as [|x [|y ys]];try reflexivity;cbn[length Nat.pow]in C;lia.
 - rewrite (pack_split (S h)),(pack_split h xs),expand_join,Nat.pow_succ_r',first_pairs,skip_pairs.
   f_equal;apply IHh;[rewrite length_firstn;apply Nat.le_min_l|rewrite length_skipn,Nat.pow_succ_r' in *;lia].
Qed.
Lemma mapped_pairs {A B C}(f g:A->B)(k:B->C) xs:map k(paired f g xs)=paired(fun a=>k(f a))(fun a=>k(g a))xs.
Proof. unfold paired;induction xs;cbn [flat_map List.app map]in *;congruence. Qed.
Lemma expand_map {A B C}(f g:B->C)(k:A->B)t:expand f g(rmap k t)=expand(fun x=>f(k x))(fun x=>g(k x))t.
Proof. induction t;cbn [rmap expand];congruence. Qed.
Definition obj {A:Set} x:term symbol A:=material(lit bundle x).
Lemma word_sort {A:Set} bs:@obj A(RadixScatterNextPiecePairs.word bs)=rename sort(RadixPorts.bits bs).
Proof. induction bs;unfold obj in *;cbn [RadixScatterNextPiecePairs.word RadixPorts.bits lit material rename map];rewrite ?IHbs;reflexivity. Qed.
Lemma raw_sort {A:Set} t:@obj A(RadixScatterNextPiecePairs.raw t)=rename sort(RadixPorts.tree(rmap idle(expand left_addr right_addr t))).
Proof. pose proof(@word_sort A)as E;unfold obj in E;induction t;unfold obj in *;
 cbn [RadixScatterNextPiecePairs.raw RadixScatterNextPiecePairs.child expand rmap idle RadixPorts.tree RadixPorts.fork_term lit material map rename];rewrite ?E,?IHt1,?IHt2;reflexivity. Qed.
Lemma packed_sort {A:Set} t:@obj A(RadixScatterNextPiecePairs.packed t)=rename sort(RadixPorts.tree t).
Proof. pose proof(@word_sort A)as E;unfold obj in E;induction t as [[k x]|l L r R];unfold obj in *;
 cbn [RadixScatterNextPiecePairs.packed RadixPorts.tree RadixPorts.fork_term lit material map rename];rewrite ?E,?L,?R;reflexivity. Qed.
Definition pack_cont {A:Set}(sites:rope bytes)(o:term symbol A):=node ToBundle[obj(RadixScatterNextPiecePairs.directory sites);node OpenOutput[o]].
Definition built {A:Set} t (o:term symbol A):=equation(rename sort(RadixPorts.tree(source_graph t)))o.
Theorem guarded_collect {A:Set} f t(o:term symbol A):Forall(fun x=>length(left_addr x)<=f)(seq_of t)->
 exists d w,RadixScatterNextParallel.trail positive table
 (resolved(expand left_addr right_addr t)(pack_cont(rmap parent t)o)) d w (built t o) /\
 d<=4*height t+2*f+10 /\ w+2<=(2*f+12)*leaves t.
Proof. intro Fit;destruct(@RadixScatterNextPiecePairs.execute f t Fit)as [d [w [F [D W]]]].
 set (last:=node OpenOutput[o]);
 pose proof(@protected_run _ _ bundle RadixScatterNextPiecePairs.positive positive RadixScatterNextPiecePairs.table table bundle_pol bundle_table
 _ _ _ RadixScatterNextPiecePairs.look RadixScatterNextPiecePairs.handle RadixScatterNextPiecePairs.reply
 RadixScatterNextPiecePairs.first RadixScatterNextPiecePairs.second RadixScatterNextPiecePairs.act RadixScatterNextPiecePairs.join
 (@RadixScatterNextPiecePairs.entered)ltac:(intros ? [] x;reflexivity)ltac:(intros ? [] l r;reflexivity)
 A _ _ _ _ last F)as Run.
 change(RadixScatterNextParallel.trail positive table(equation(obj(RadixScatterNextPiecePairs.raw t))(node(Bundle RadixScatterNextPiecePairs.Begin)[obj(RadixScatterNextPiecePairs.directory(rmap parent t));last]))d w
 (equation(node(Bundle RadixScatterNextPiecePairs.Done)[obj(RadixScatterNextPiecePairs.packed(source_graph t))])last))in Run.
 rewrite raw_sort,packed_sort in Run;exists(1+(d+1)),(1+(w+1));split;[|lia].
 apply RadixScatterNextParallel.append with(h:=equation(rename sort(RadixPorts.tree(rmap idle(expand left_addr right_addr t))))(node(Bundle RadixScatterNextPiecePairs.Begin)[obj(RadixScatterNextPiecePairs.directory(rmap parent t));last]));[apply RadixScatterNextParallel.one,RadixScatterNextParallel.firing;reflexivity|].
 eapply RadixScatterNextParallel.append;[exact Run|apply RadixScatterNextParallel.one,RadixScatterNextParallel.firing;reflexivity].
Qed.
Theorem collect {A:Set} f t(o:term symbol A):Forall(fun x=>length(left_addr x)<=f)(seq_of t)->
 exists d w,RAMPortTrace.path positive table
 (resolved(expand left_addr right_addr t)(pack_cont(rmap parent t)o)) d w (built t o) /\
 d<=4*height t+2*f+10 /\ w+2<=(2*f+12)*leaves t.
Proof. intro Fit;destruct (@guarded_collect A f t o Fit) as [d[w[R B]]].
 exists d,w;split;[apply RadixScatterNextParallel.actual,R|exact B]. Qed.

Definition block_children xs:=paired(fun b=>2*b)(fun b=>S(2*b))xs.
Definition description f cap id w v b:=Descriptor(RadixLevelGather.bits f(Window id b))
 (target f cap id w v(2*b))(target f cap id w v(S(2*b))).
Lemma desc_size f cap id w v b:fixed(RadixLevelGather.aw f)(description f cap id w v b).
Proof. unfold fixed,description,target;cbn [parent left_addr right_addr];repeat split;apply RadixLevelGather.bits_length. Qed.
Lemma block_ends f w xs:Forall(fun b=>S b*(2*w)<2^f)xs ->Forall(fun b=>b*w+w<2^f)(block_children xs).
Proof. induction 1;[constructor|cbn [block_children paired flat_map List.app]in *;constructor;[nia|constructor;[nia|assumption]]]. Qed.
Print Assumptions collect.

Definition desc_bank f h cap id w v bs:=pack_rows h(map(description f cap id w v)bs).
Definition parent_bank f h id bs:=pack_rows h(map(fun b=>RadixLevelGather.bits f(Window id b))bs).
Theorem view_descriptors {A:Set} f h c id w v blocks(o:term symbol A):
 blocks<>[]->length blocks<=2^h->RadixScatterNextResolve.valid f c v->0<w->Forall(fun b=>S b*(2*w)<2^f)blocks->
 let bs:=block_children blocks in let n:=length v+length bs in let G:=Nat.log2_up(S n)+S f in let P:=1+3*f in let aw:=RadixLevelGather.aw f in
 exists input dir parents descriptors d work,
 input_bank f(S h)c w v bs=Some input /\ program f(S h)c id w bs=Some dir /\ parent_bank f h id blocks=Some parents /\
 desc_bank f h c id w v blocks=Some descriptors /\
 RAMPortTrace.path positive table
 (RadixGatherPairHost.start gather f 0(3*f)(S h)(fun _=>[])(tag_field f)(RadixScatterNextAffineRows.woven f)input(resume dir (pack_cont parents o)))d work (built descriptors o) /\
 d<=1+S f*(3*G+4)+(6*G+9+P*(6*G+7))+(1+S h*(3*(G+S h)+4))+(4*S h+7*f+8)+(4*h+2*aw+10) /\
 work<=1+S f*(5*n+3)+(12*n+P*(10*n)+3)+(1+S h*(5*length bs+3))+(7*f+12)*length bs+(2*aw+12)*length blocks.
Proof.
 intros Nonempty Cap Good W End bs n G P aw.
 assert(Cnt:length bs=2*length blocks)by apply count.
 assert(Non:0<length blocks)by(destruct blocks;cbn in *;congruence||lia).
 assert(ChildCap:length bs<=2^S h)by(rewrite Cnt,Nat.pow_succ_r';lia).
 assert(ChildNon:bs<>[])by(intro E;rewrite E in Cnt;cbn in Cnt;lia).
 set(ds:=map(description f c id w v)blocks);assert(Q:length ds=length blocks)by apply length_map.
 pose proof(@pack_rows_contents descriptor h ds ltac:(rewrite Q;assumption))as Cs;pose proof(@pack_rows_height descriptor h ds)as HD.
 destruct(@pack_rows descriptor h ds)as [t|]eqn:T.
 2:{ change([]=ds)in Cs;pose proof(f_equal (@length _) Cs)as Z;change(0=length ds)in Z;lia. }
 change(height t<=h)in HD;change(seq_of t=ds)in Cs.
 set(sites:=rmap parent t).
 assert(Sites:parent_bank f h id blocks=Some sites).
 { unfold parent_bank,sites;change(map(fun b=>RadixLevelGather.bits f(Window id b))blocks)with(map(fun b=>parent(description f c id w v b))blocks).
   rewrite <-map_map;fold ds;now rewrite pack_map,T by lia. }
 destruct(@resolve_view A f(S h)c id w v bs (pack_cont sites o) ChildNon ChildCap Good W (@block_ends f w blocks End))as
 [input[dir[answer[d[work[InB[InDir[R [Run [D V]]]]]]]]]].
 assert(Out:answer=expand left_addr right_addr t).
 { unfold result,bs,block_children in R;rewrite mapped_pairs in R.
   pose proof(@packed_pairs descriptor bytes left_addr right_addr h ds ltac:(rewrite Q;assumption))as X.
   rewrite T in X;cbn [option_map]in X.
   assert(PL:paired left_addr right_addr ds=paired(fun b=>target f c id w v(2*b))(fun b=>target f c id w v(S(2*b)))blocks).
   { unfold ds,paired;rewrite flat_map_concat_map,map_map,flat_map_concat_map;reflexivity. }
   rewrite PL in X;pose proof(eq_trans(eq_sym R)X)as E;injection E;auto. }
 assert(Fit:Forall(fun x=>length(left_addr x)<=aw)(seq_of t)).
 { rewrite Cs;unfold ds;rewrite Forall_map;apply Forall_forall;intros x _;pose proof(desc_size f c id w v x)as [_ [L _]];unfold aw;lia. }
 destruct(@collect A aw t o Fit)as [k[u[Build [K U]]]].
 exists input,dir,sites,t,(d+k),(work+u);split;[exact InB|];split;[exact InDir|];split;[exact Sites|];split;[exact T|];split.
 - rewrite Out in Run;eapply link;[exact Run|exact Build].
 - assert(L:leaves t=length blocks)by(rewrite <-seq_length,Cs;assumption);rewrite L in U;fold n G P in D,V;split;lia.
Qed.
Lemma core_trace {A:Set} (g z:graph RadixLevelHost.symbol A)d w:
 RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table g d w z->
 RAMPortTrace.path positive table(place Core g)d w(place Core z).
Proof. induction 1;[constructor|econstructor;[apply (@disjoint_round _ _ Core _ _ _ _ (fun _=>eq_refl)(fun _ _=>eq_refl));eassumption|assumption]]. Qed.
Print Assumptions view_descriptors.

From PTSrk.ExplicitPTS.research Require RadixLevelDriver RadixGatherDirectoryBatch RadixGatherDirectoryPorts RadixInstalledRank.
Definition to_directory {A:Set} aw f h(rest o:term RadixLevelHost.symbol A):=
 node(RadixLevelHost.BuildDir RadixGatherDirectoryPorts.Mark)[node(RadixLevelHost.BuildDir RadixGatherDirectoryPorts.Number)
 [RadixInstalledRank.counter RadixLevelHost.seed_rank h;RadixGatherDirectoryHost.finish aw f h rest o]].
Lemma backwards_start {A:Set} aw f h t(rest o:term RadixLevelHost.symbol A):
 built t(rename Core(to_directory aw f h rest o))=place Core(RadixGatherDirectoryHost.start aw f h t rest o).
Proof. unfold built,RadixGatherDirectoryHost.start;cbn [place];rewrite compose_term;reflexivity. Qed.
Theorem view_instruction {A:Set} f h rw c id w v blocks(rest o:term RadixLevelHost.symbol A):
 blocks<>[]->length blocks<=2^h->length blocks<=2^rw->RadixScatterNextResolve.valid f c v->0<w->Forall(fun b=>S b*(2*w)<2^f)blocks->
 let bs:=block_children blocks in let n:=length v+length bs in let G:=Nat.log2_up(S n)+S f in let P:=1+3*f in let aw:=RadixLevelGather.aw f in let k:=length blocks in
 exists input dir parents descriptors d work,
 input_bank f(S h)c w v bs=Some input /\ program f(S h)c id w bs=Some dir /\ parent_bank f h id blocks=Some parents /\
 desc_bank f h c id w v blocks=Some descriptors /\
 let b:=RadixGatherDirectoryBatch.batch h descriptors in RadixLevelDriver.good aw rw b /\
 RAMPortTrace.path positive table
 (RadixGatherPairHost.start gather f 0(3*f)(S h)(fun _=>[])(tag_field f)(RadixScatterNextAffineRows.woven f)input
 (resume dir (pack_cont parents(rename Core(to_directory aw rw h rest o)))))d work (place Core(equation(RadixLevelDriver.instruction aw rw b rest)o)) /\
 d<=1+S f*(3*G+4)+(6*G+9+P*(6*G+7))+(1+S h*(3*(G+S h)+4))+(4*S h+7*f+8)+(4*h+2*aw+10)+
 (3*h+1+1+(1+h*(6*h+5))+(4*h+h+4*aw+7)+2) /\
 work<=1+S f*(5*n+3)+(12*n+P*(10*n)+3)+(1+S h*(5*length bs+3))+(7*f+12)*length bs+(2*aw+12)*k+
 (4*k+1+(1+h*(8*k+3))+(h+4*aw+11)*k+2).
Proof.
 intros Non Cap Rank Good W E bs n G P aw k.
 destruct(@view_descriptors A f h c id w v blocks(rename Core(to_directory aw rw h rest o))Non Cap Good W E)as
 [input[dir[parents[t[d[work[InB[InDir[InParents[Ds[Run[D V]]]]]]]]]]]].
 set(xs:=map(description f c id w v)blocks);assert(L:length xs=k)by(apply length_map).
 change(@pack_rows descriptor h xs=Some t)in Ds.
 pose proof(@pack_rows_contents descriptor h xs ltac:(rewrite L;exact Cap))as C;rewrite Ds in C;change(seq_of t=xs)in C.
 assert(X:Some t=pack_rows h(seq_of t))by(rewrite C;exact(eq_sym Ds)).
 assert(Full:Forall(fixed aw)(seq_of t))by(rewrite C;unfold xs;rewrite Forall_map;apply Forall_forall;intros;apply desc_size).
 assert(Hei:height t<=h)by(pose proof(@pack_rows_height descriptor h xs)as H;rewrite Ds in H;exact H).
 assert(N:leaves t=k)by(rewrite <-seq_length,C;exact L).
 destruct(@RadixGatherDirectoryHost.instruction A aw rw h t rest o X ltac:(rewrite C,L;exact Cap)ltac:(rewrite C,L;exact Rank) Full)as [Ready [a [b [Done [Time Work]]]]].
 exists input,dir,parents,t,(d+a),(work+b);split;[exact InB|];split;[exact InDir|];split;[exact InParents|];split;[exact Ds|];split;[exact Ready|];split.
 - rewrite backwards_start in Run;eapply link;[exact Run|exact(core_trace Done)].
 - fold bs n G P aw k in D,V;rewrite N in Work;split;apply Nat.add_le_mono;try assumption.
   eapply Nat.le_trans;[exact Time|];repeat first [apply Nat.le_refl|exact Hei|apply Nat.add_le_mono|apply Nat.mul_le_mono].
Qed.
Print Assumptions view_instruction.
