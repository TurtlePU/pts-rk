From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixSortedRead
 RadixLookup RadixScatter RadixOccurrenceGroups RadixReplyRows RadixGatherPorts RadixScatterNextInputs
 SparseViewNames RadixScatterNextResolve RadixScatterNextAffineRows RadixScatterNextPieceHost RadixScatterNextPieceBank.
From PTSrk.ExplicitPTS.research Require RadixReplyPorts RadixGatherPairHost RadixScatterNextAffinePorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition offsets w (blocks:list nat):=map (fun b=>b*w)blocks.
Fixpoint planned f h c id w v ps i blocks:=match blocks with []=>[]|b::tl=>
 piece_row f h c id w v ps i b::planned f h c id w v ps(S i)tl end.
Definition static f c id w b:=active f(b*w)(b*w+w)c id b None.
Definition target f c id w v b:=RadixLevelGather.bits f(match alias v 0(b*w)w with
 Some a=>Original(Nat.min a c)|None=>Window id b end).
Lemma leaf_count f h c id w v ps blocks:forall i,length(planned f h c id w v ps i blocks)=length blocks.
Proof. induction blocks;intro;cbn [planned length];auto. Qed.
Lemma uniform f h c id w v ps blocks:forall i,Forall(RadixScatterNextAffinePorts.fits f)(planned f h c id w v ps i blocks).
Proof. induction blocks;intro;constructor;[apply piece_fit|apply IHblocks]. Qed.
Lemma answers f h c id w v ps blocks:forall i,map RadixScatterNextAffinePorts.payload (planned f h c id w v ps i blocks)=
 map(wire_reply f(rows f h c v ps))(requests f h i(offsets w blocks)).
Proof. induction blocks;intro;[reflexivity|]. cbn [planned offsets map requests];unfold piece_row at 1;rewrite reply_wire;f_equal;apply IHblocks. Qed.
Lemma targets f h c id w v ps blocks:RadixScatterNextResolve.valid f c v->0<w->Forall(fun b=>b*w+w<2^f)blocks->
 forall i,map RadixScatterNextAffinePorts.value(planned f h c id w v ps i blocks)=map(target f c id w v)blocks.
Proof. intros V W H;induction H;intro;[reflexivity|]. cbn [planned map];f_equal;[apply resolve_value;assumption|apply IHForall]. Qed.
Lemma static_raw f c id w b:RadixScatterNextAffinePorts.ending(static f c id w b)=RadixScatterNextAffineRows.fallback f c id b.
Proof. reflexivity. Qed.
Definition directory_word (x:RadixScatterNextAffinePorts.row):=RadixScatterNextAffinePorts.program
 (RadixScatterNextAffinePorts.columns x)(RadixScatterNextAffinePorts.ending x).
Lemma scripts f h c id w v ps blocks:forall i,map directory_word(planned f h c id w v ps i blocks)=map(fun b=>directory_word(static f c id w b))blocks.
Proof. induction blocks;intro;[reflexivity|]. cbn [planned map];f_equal;[apply piece_program|apply IHblocks]. Qed.
Lemma directory_of_fields t u :rmap directory_word t=rmap directory_word u ->
 RadixScatterNextAffinePorts.directory t=RadixScatterNextAffinePorts.directory u.
Proof. revert u;induction t;intros [x|l r] E;cbn [rmap]in E;try discriminate;injection E as E;[unfold directory_word in E;cbn [RadixScatterNextAffinePorts.directory];now rewrite E|].
 cbn [RadixScatterNextAffinePorts.directory];f_equal;f_equal;[auto|f_equal;auto]. Qed.
Lemma mapped_rows t:RadixScatterNextAffinePorts.mapped t=rmap RadixScatterNextAffinePorts.value t.
Proof. induction t;cbn [RadixScatterNextAffinePorts.mapped rmap];congruence. Qed.
Definition program f h c id w blocks:=pack_rows h(map(static f c id w)blocks).
Definition result f h c id w v blocks:=pack_rows h(map(target f c id w v)blocks).
Definition input_bank f h c w v blocks:=row_bank f h c v(offsets w blocks).

(** The initial control tree is computed from query coordinates alone. The
    interaction path resolves every query and returns ordinary idle sort rows
    in the canonical packed shape, including missing/boundary cases. *)
Theorem resolve_view {A:Set} f h c id w v blocks (o:term symbol A):
 blocks<>[]->length blocks<=2^h->RadixScatterNextResolve.valid f c v->0<w->Forall(fun b=>b*w+w<2^f)blocks->
 let N:=length v+length blocks in let G:=Nat.log2_up(S N)+S f in let P:=1+3*f in
 exists input dir answer d work,input_bank f h c w v blocks=Some input /\ program f h c id w blocks=Some dir /\
 result f h c id w v blocks=Some answer /\ RAMPortTrace.path positive table
 (RadixGatherPairHost.start gather f 0 (3*f) h (fun _=>[])(tag_field f)(woven f)input(resume dir o))d work(resolved answer o) /\
 d<=1+S f*(3*G+4)+(6*G+9+P*(6*G+7))+(1+h*(3*(G+h)+4))+(4*h+7*f+8) /\
 work<=1+S f*(5*N+3)+(12*N+P*(10*N)+3)+(1+h*(5*length blocks+3))+(7*f+12)*length blocks.
Proof.
 intros Nonempty Cap Bounds W Ends N G P.
 set(ps:=offsets w blocks);set(xs:=rows f h c v ps);set(level:=Nat.log2_up(S(length xs))).
 set(jobs:=planned f h c id w v ps 0 blocks).
 assert(Sz:length xs<=N)by(unfold xs,N,rows;rewrite length_app,length_map,req_len;unfold ps,offsets;rewrite length_map;pose proof(cells_per_view v 0);lia).
 assert(Occupied:0<length blocks)by(destruct blocks;cbn in *;congruence||lia).
 assert(J:length jobs=length blocks)by(apply leaf_count).
 assert(B:0<length xs)by(unfold xs,rows;rewrite length_app,req_len;unfold ps,offsets;rewrite !length_map;lia).
 pose proof(@pack_rows_contents bytes level xs ltac:(unfold level;apply Nat.lt_le_incl,RadixLevelGather.home_space))as C.
 pose proof(@pack_rows_height bytes level xs)as HT.
 destruct(@pack_rows bytes level xs)as[t|]eqn:T;rewrite ?T in C,HT.
 2:{ change([]=xs)in C;rewrite <-C in B;inversion B. }
 change(seq_of t=xs)in C;change(height t<=level)in HT.
 assert(GT:height t+S f<=G)by(unfold G,level in *;apply Nat.add_le_mono_r;eapply Nat.le_trans;[exact HT|apply Nat.log2_up_le_mono;lia]).
 assert(KT:leaves t=length xs)by(rewrite <-seq_length,C;reflexivity).
 assert(Cj:length jobs<=2^h)by lia.
 pose proof(@pack_rows_contents _ h jobs Cj)as CJ;pose proof(@pack_rows_height RadixScatterNextAffinePorts.row h jobs)as HJ.
 destruct(@pack_rows RadixScatterNextAffinePorts.row h jobs)as[j|]eqn:Jr;rewrite ?Jr in CJ,HJ.
 2:{ change([]=jobs)in CJ;pose proof(f_equal (@length _) CJ)as E;change(0=length jobs)in E;lia. }
 change(seq_of j=jobs)in CJ;change(height j<=h)in HJ.
 assert(KJ:leaves j=length blocks)by(rewrite <-seq_length,CJ,J;reflexivity).
 assert(DirLen:length(map(static f c id w)blocks)<=2^h)by(now rewrite length_map).
 pose proof(@pack_rows_contents _ h(map(static f c id w)blocks)DirLen)as DirC.
 destruct(program f h c id w blocks)as[z|]eqn:Z.
 2:{ unfold program in Z;rewrite Z in DirC;change([]=map(static f c id w)blocks)in DirC;pose proof(f_equal (@length _) DirC)as E;rewrite length_map in E;cbn in E;lia. }
 assert(Dirs:RadixScatterNextAffinePorts.directory j=RadixScatterNextAffinePorts.directory z).
 { apply directory_of_fields;unfold program in Z;pose proof(f_equal(pack_rows h)(scripts f h c id w v ps blocks 0))as E;fold jobs in E.
   rewrite pack_map,Jr in E by lia;rewrite <-(map_map (static f c id w) directory_word),pack_map,Z in E by assumption;injection E;auto. }
 assert(MapResult:result f h c id w v blocks=Some(RadixScatterNextAffinePorts.mapped j)).
 { unfold result;rewrite <-(@targets f h c id w v ps blocks Bounds W Ends 0);fold jobs;rewrite pack_map,Jr,mapped_rows by assumption;reflexivity. }
 assert(Queries:filter ask(seq_of t)=requests f h 0 ps)by(rewrite C;unfold xs,rows;rewrite filter_app,no_writes,all_queries;reflexivity).
 assert(Q:length(filter ask(seq_of t))=length blocks)by(rewrite Queries,req_len;unfold ps,offsets;apply length_map).
 assert(Sizes:Forall(size_ok 0(3*f)(fun _=>[])(woven f))(seq_of t))by(rewrite C;apply woven_sizes).
 assert(Homes:map(tag_field f)(filter ask(seq_of t))=map(digits h)(seq 0(length(filter ask(seq_of t)))))by(rewrite Queries,req_len;apply req_fields).
 set(cont:=resume z o).
 destruct(@RadixGatherPairHost.prefix symbol gather positive table gather_pol gather_table A f 0(3*f) h (fun _=>[])(tag_field f)(woven f)t cont Sizes Homes)
 as [mid[d[w0[Start[Perm[Hm[D Work]]]]]]].
 assert(Vals:RadixGatherPorts.values f(3*f)(fun _=>[])(woven f)(seq_of t)=map RadixScatterNextAffinePorts.payload jobs).
 { unfold RadixGatherPorts.values;rewrite Queries,C;unfold jobs;rewrite answers;reflexivity. }
 rewrite Vals in Perm.
 destruct(@scatter_run _ sort positive table sort_pol sort_table A h mid cont)as [e[u[Back[E U]]]].
 assert(QCap:length(map RadixScatterNextAffinePorts.payload jobs)<=2^h)by(rewrite length_map;assumption).
 pose proof(@dense_return h mid _ QCap Perm)as Shape;rewrite pack_map,Jr in Shape by assumption;cbn [option_map]in Shape;rewrite map_twice in Shape;rewrite Shape in Back.
 assert(Fit:Forall(RadixScatterNextAffinePorts.fits f)(seq_of j))by(rewrite CJ;apply uniform).
 destruct(@resolve_bank A f j o Fit)as [i[y[Apply[I Y]]]].
 exists t,z,(RadixScatterNextAffinePorts.mapped j),(d+e+i),(w0+u+y).
 split;[exact T|];split;[reflexivity|];split;[exact MapResult|];split.
 - eapply link;[eapply link;[exact Start|exact Back]|]. unfold cont,resume;rewrite <-Dirs;exact Apply.
 - rewrite KT in Work;rewrite KJ in Y.
   pose proof(addressed_count h mid _ Perm)as M;rewrite length_map,J in M;rewrite M in U.
   assert(P0:opt_height mid<=G)by lia.
   assert(BD:d<=1+S f*(3*G+4)+(6*G+9+P*(6*G+7)))by(eapply Nat.le_trans;[exact D|];repeat first [apply Nat.le_refl|exact GT|apply Nat.add_le_mono|apply Nat.mul_le_mono]).
   assert(BW:w0<=1+S f*(5*N+3)+(12*N+P*(10*N)+3))by(eapply Nat.le_trans;[exact Work|];repeat first [apply Nat.le_refl|exact Sz|apply Nat.add_le_mono|apply Nat.mul_le_mono]).
   split;[apply Nat.add_le_mono;[apply Nat.add_le_mono;[exact BD|eapply Nat.le_trans;[exact E|];repeat first[apply Nat.le_refl|exact P0|apply Nat.add_le_mono|apply Nat.mul_le_mono]]|lia]|lia].
Qed.
Print Assumptions resolve_view.
