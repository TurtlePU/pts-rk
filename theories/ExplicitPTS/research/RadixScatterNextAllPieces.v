From PTSrk.ExplicitPTS.research Require RadixScatterNextParallel.
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixSortedRead
 RadixLookup RadixScatter RadixOccurrenceGroups RadixReplyRows RadixGatherPorts RadixScatterNextInputs SparseViewNames
 RadixScatterNextAffineRows RadixScatterNextPieceHost RadixScatterNextPieceBank RadixScatterNextPiecePath
 RadixScatterNextMultiPiece.
From PTSrk.ExplicitPTS.research Require RadixReplyPorts RadixGatherPairHost RadixScatterNextAffinePorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation r:=RadixScatterNextAffinePorts.row.
Definition expected bank vs w f s:=RadixLevelGather.bits f(resolve bank vs w s).
Definition template f c w s:=alu_row f c w(locate w s)None.
Fixpoint planned f h c w xs i ss:list r:=match ss with []=>[]|s::tl=>let p:=locate w s in
 alu_row f c w p(selected f xs(request f h(group p)(offset p)i))::planned f h c w xs(S i)tl end.
Lemma count f h c w xs ss:forall i,length(planned f h c w xs i ss)=length ss.
Proof. induction ss;intro;cbn [length planned];auto. Qed.
Lemma uniform f h c w xs ss:forall i,Forall(RadixScatterNextAffinePorts.fits f)(planned f h c w xs i ss).
Proof. induction ss;intro;constructor;[apply fits_ok|apply IHss]. Qed.
Lemma scripts f h c w xs ss:forall i,map directory_word(planned f h c w xs i ss)=map(fun s=>directory_word(template f c w s))ss.
Proof. induction ss;intro;[reflexivity|]. cbn [map planned];f_equal;[apply static_dir|apply IHss]. Qed.
Lemma received f h c w xs ss:forall i,map RadixScatterNextAffinePorts.payload(planned f h c w xs i ss)=
 map(RadixGatherPorts.response(keywidth f)(3*f)(group_cmp f)(column_value f)xs)(probes f h i(map(locate w)ss)).
Proof. induction ss;intro;[reflexivity|]. cbn [map planned probes];rewrite aligned;f_equal;apply IHss. Qed.
Lemma names f h bank vs w ps ss:length bank<2^f->limit f(all_views f vs)->0<w->Forall(valid_site f w vs)ss->
 forall i,map RadixScatterNextAffinePorts.value(planned f h(length bank)w(rows f h(length bank)(all_views f vs)ps)i ss)=map(expected bank vs w f)ss.
Proof. intros Cap F W S;induction S;intro;[reflexivity|]. cbn [planned map];f_equal;[apply site_row;assumption|apply IHS]. Qed.
Definition static_bank f h c w ss:=pack_rows h(map(template f c w)ss).
Definition result f h bank vs w ss:=pack_rows h(map(expected bank vs w f)ss).
Definition source f h (bank:list nat) vs w ss:=rows f h(length bank)(all_views f vs)(map(locate w)ss).
Definition input_bank f h bank vs w ss:=let xs:=source f h bank vs w ss in pack_rows(Nat.log2_up(S(length xs)))xs.
Definition query_cost(n kw p h k:nat):=1+kw*(5*n+3)+(12*n+p*(10*n)+3)+(1+h*(5*k+3)).
Definition query_time(g kw p h:nat):=1+kw*(3*g+4)+(6*g+9+p*(6*g+7))+(1+h*(3*(g+h)+4)).
Theorem resolve_all {A:Set} f h bank vs w ss(o:term symbol A):
 ss<>[]->length ss<=2^h->length bank<2^f->limit f(all_views f vs)->0<w->Forall(valid_site f w vs)ss->
 let k:=length ss in let n:=1+SparseViewNames.piece_count vs+k in let kw:=S(keywidth f)in let p:=S f+3*f in let g:=Nat.log2_up(S n)+kw in
 exists input dir answer d work,input_bank f h bank vs w ss=Some input /\ static_bank f h(length bank)w ss=Some dir /\
 result f h bank vs w ss=Some answer /\ RadixScatterNextParallel.trail positive table
 (RadixGatherPairHost.start gather (keywidth f) f(3*f)h(group_cmp f)(tag_field(keywidth f))(column_value f)input(resume dir o))d work(resolved answer o) /\
 d<=query_time g kw p h+(4*h+7*f+8) /\work<=query_cost n kw p h k+(7*f+12)*k.
Proof.
 intros Nonempty Cap Bc Bounds W En k n kw p g.
 set(ps:=map(locate w)ss);set(xs:=source f h bank vs w ss);set(level:=Nat.log2_up(S(length xs))).
 set(jobs:=planned f h(length bank)w xs 0 ss).
 assert(Sz:length xs<=n)by(unfold xs,n,source,rows;rewrite length_app,probes_count,length_map;pose proof(segs_count f(length bank)(all_views f vs)0)as T;change(length(segs f(length bank)0(all_views f vs))<=1+SparseViewNames.piece_count vs)in T;lia).
 assert(Occupied:0<length ss)by(destruct ss;cbn in *;congruence||lia).
 assert(J:length jobs=k)by(apply count).
 assert(B:0<length xs)by(unfold xs,source,rows;rewrite length_app,probes_count,length_map;lia).
 pose proof(@pack_rows_contents bytes level xs ltac:(unfold level;apply Nat.lt_le_incl,RadixLevelGather.home_space))as C;pose proof(@pack_rows_height bytes level xs)as HT.
 destruct(@pack_rows bytes level xs)as[t|]eqn:T.
 2:{ change([]=xs)in C;rewrite <-C in B;inversion B. }
 change(seq_of t=xs)in C;change(height t<=level)in HT.
 assert(GT:height t+kw<=g)by(unfold g,level in *;apply Nat.add_le_mono_r;eapply Nat.le_trans;[exact HT|apply Nat.log2_up_le_mono;lia]).
 assert(KT:leaves t=length xs)by(rewrite <-seq_length,C;reflexivity).
 assert(Cj:length jobs<=2^h)by lia.
 pose proof(@pack_rows_contents r h jobs Cj)as CJ;pose proof(@pack_rows_height r h jobs)as HJ.
 destruct(@pack_rows r h jobs)as[j|]eqn:Jr.
 2:{ change([]=jobs)in CJ;pose proof(f_equal (@length r) CJ)as E;change(0=length jobs)in E;lia. }
 change(seq_of j=jobs)in CJ;change(height j<=h)in HJ.
 assert(KJ:leaves j=k)by(rewrite <-seq_length,CJ,J;reflexivity).
 assert(DirLen:length(map(template f(length bank)w)ss)<=2^h)by(now rewrite length_map).
 pose proof(@pack_rows_contents r h(map(template f(length bank)w)ss)DirLen)as DirC.
 destruct(static_bank f h(length bank)w ss)as[z|]eqn:Z.
 2:{ unfold static_bank in Z;rewrite Z in DirC;change([]=map(template f(length bank)w)ss)in DirC;pose proof(f_equal (@length r) DirC)as E;rewrite length_map in E;cbn in E;lia. }
 assert(Dirs:RadixScatterNextAffinePorts.directory j=RadixScatterNextAffinePorts.directory z).
 { apply directory_of_fields;unfold static_bank in Z;pose proof(f_equal(pack_rows h)(scripts f h(length bank)w xs ss 0))as E;fold jobs in E.
   rewrite pack_map,Jr in E by lia;rewrite <-(map_map (template f(length bank)w) directory_word),pack_map,Z in E by assumption;injection E;auto. }
 assert(MapResult:result f h bank vs w ss=Some(RadixScatterNextAffinePorts.mapped j)).
 { unfold result;rewrite <-(@names f h bank vs w ps ss Bc Bounds W En 0);change(pack_rows h(map RadixScatterNextAffinePorts.value jobs)=Some(RadixScatterNextAffinePorts.mapped j));rewrite pack_map,Jr,mapped_rows by assumption;reflexivity. }
 assert(Queries:filter ask(seq_of t)=probes f h 0 ps)by(rewrite C;unfold xs,source,rows;rewrite filter_app,no_asks,select_probes;reflexivity).
 assert(Sizes:Forall(size_ok f(3*f)(group_cmp f)(column_value f))(seq_of t))by(apply Forall_forall;intros;apply sized).
 assert(Homes:map(tag_field(keywidth f))(filter ask(seq_of t))=map(digits h)(seq 0(length(filter ask(seq_of t)))))by(rewrite Queries,probes_count;apply probe_homes).
 set(cont:=resume z o).
 destruct(@RadixGatherPairHost.guarded_prefix symbol gather positive table gather_pol gather_table A (keywidth f)f(3*f)h(group_cmp f)(tag_field(keywidth f))(column_value f)t cont Sizes Homes)
 as [mid[d[w0[Start[Perm[Hm[D Work]]]]]]].
 assert(Vals:RadixGatherPorts.values(keywidth f)(3*f)(group_cmp f)(column_value f)(seq_of t)=map RadixScatterNextAffinePorts.payload jobs).
 { unfold RadixGatherPorts.values;rewrite Queries,C;unfold jobs;rewrite received;reflexivity. }
 rewrite Vals in Perm.
 destruct(@guarded_scatter _ sort positive table sort_pol sort_table A h mid cont)as [e[u[Back[E U]]]].
 assert(QCap:length(map RadixScatterNextAffinePorts.payload jobs)<=2^h)by(rewrite length_map;assumption).
 pose proof(@dense_return h mid _ QCap Perm)as Shape;rewrite pack_map,Jr in Shape by assumption;cbn [option_map]in Shape;rewrite map_twice in Shape;rewrite Shape in Back.
 assert(Fit:Forall(RadixScatterNextAffinePorts.fits f)(seq_of j))by(rewrite CJ;apply uniform).
 destruct(@guarded_resolve_bank A f j o Fit)as [i[y[Apply[I Y]]]].
 exists t,z,(RadixScatterNextAffinePorts.mapped j),(d+e+i),(w0+u+y).
 split;[exact T|];split;[reflexivity|];split;[exact MapResult|];split.
 - eapply RadixScatterNextParallel.append;[eapply RadixScatterNextParallel.append;[exact Start|exact Back]|]. unfold cont,resume;rewrite <-Dirs;exact Apply.
 - rewrite KT in Work;rewrite KJ in Y.
   pose proof(addressed_count h mid _ Perm)as M;rewrite length_map,J in M;rewrite M in U.
   assert(P0:opt_height mid<=g)by(unfold kw in GT;lia).
   assert(BD:d<=1+kw*(3*g+4)+(6*g+9+p*(6*g+7)))by(eapply Nat.le_trans;[exact D|];repeat first [apply Nat.le_refl|exact GT|apply Nat.add_le_mono|apply Nat.mul_le_mono]).
   assert(BW:w0<=1+kw*(5*n+3)+(12*n+p*(10*n)+3))by(eapply Nat.le_trans;[exact Work|];repeat first [apply Nat.le_refl|exact Sz|apply Nat.add_le_mono|apply Nat.mul_le_mono]).
   unfold query_time,query_cost;split;[apply Nat.add_le_mono;[apply Nat.add_le_mono;[exact BD|eapply Nat.le_trans;[exact E|];repeat first[apply Nat.le_refl|exact P0|apply Nat.add_le_mono|apply Nat.mul_le_mono]]|lia]|lia].
Qed.
Print Assumptions resolve_all.
