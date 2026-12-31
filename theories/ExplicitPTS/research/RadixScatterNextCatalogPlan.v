From PTSrk.ExplicitPTS.research Require RadixGuarded.
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetBits RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixSortedRead RadixOccurrenceGroups
 SparseSeams SparseViewNames RadixCatalogCost RadixCatalog RadixOperands RadixPaddedGather RadixGatherDirectory RadixScatterNextInputs
 RadixGatherDirectoryHost RadixScatterNextPieceHost RadixScatterNextPiecePath RadixScatterNextPieceProgram RadixScatterNextPieceBank
 RadixScatterNextMultiPiece RadixScatterNextAllPieces.
From PTSrk.ExplicitPTS.research Require RadixGatherPairHost RadixCatalogDescriptors RadixCatalogLoad RadixStoredLevel RadixLevelDriver RadixLevelHost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation coord:=field_for_words.
Definition kids w ss:=paired(fun s=>child w s false)(fun s=>child w s true)ss.
Definition nominations ts j:=kids(2^j)(parents ts j).
Lemma capacity q:32*(q+1)*(q+1)<2^coord q.
Proof. pose proof(NetBits.ex_bound q)as[_ B];unfold coord;rewrite Nat.pow_add_r;replace(2*NetBits.exponent q)with(NetBits.exponent q+NetBits.exponent q)by lia;rewrite Nat.pow_add_r;change(2^6)with 64;nia. Qed.
Lemma atlas_fields q ts:operands_size ts<=q->length(catalog_bank ts)<2^coord q /\limit(coord q)(all_views(coord q)(padded_atlas ts)).
Proof. intro Fit;pose proof(catalog_limits ts)as [N E];pose proof(capacity q)as B.
 split;[rewrite data_length;nia|]. unfold limit,all_views;split;[cbn[length];nia|constructor].
 - unfold origin,extent,widths;cbn [map snd fold_right];rewrite Nat.add_0_r;lia.
 - apply Forall_forall;intros v V;specialize(E v V);nia.
Qed.
Lemma child_fields q ts j:operands_size ts<=q->j<=RadixCatalog.exponent ts->Forall(valid_site(coord q)(2^j)(padded_atlas ts))(nominations ts j).
Proof. intros Fit Level;set(s:=operands_size ts);set(w:=2^j);set(vs:=padded_atlas ts).
 pose proof(power_cover s)as PC;assert(W:w<=2*(s+1))by(eapply Nat.le_trans;[apply Nat.pow_le_mono_r;[lia|exact Level]|unfold RadixCatalog.exponent;fold s;lia]).
 assert(P:0<w)by(unfold w;pose proof(Nat.pow_nonzero 2 j ltac:(lia));lia).
 pose proof(capacity q)as C;pose proof(catalog_limits ts)as [N E];fold s vs in N,E. fold s in Fit.
 apply Forall_forall;intros z Z;unfold nominations,kids,paired in Z;apply in_flat_map in Z as [a [A [<-|[<-|[]]]]];fold w in A |- *.
 all:unfold parents,sites in A;fold w vs in A;apply in_app_iff in A as [I|I].
 all:try(apply in_map_iff in I as [p [<- M]];apply in_seq in M;rewrite data_length in M;fold s in M;unfold valid_site,position;cbn [locate child offset];split;[nia|trivial]).
 all:apply in_flat_map in I as [id [Id Y]];apply in_seq in Id;apply in_map_iff in Y as [b [<- K]];
   apply (proj1(@crossing_blocks_exact _ 0 (2*w) b ltac:(lia)))in K as[t[B [L H]]];apply seam_upper in B;
   change(t<=extent(get_view vs id))in B;assert(M:In(get_view vs id)vs)by(apply nth_In;lia);specialize(E _ M);
   unfold valid_site,position;cbn [locate child offset];fold w;split;[nia|lia].
Qed.
Definition parent_bank ts j q:=pack_rows(home_width ts j)(map(RadixLevelGather.bits(coord q))(parents ts j)).
Lemma parent_geometry ts j q:let t:=RadixCatalogDescriptors.tree ts j(coord q)in
 parent_bank ts j q=Some(rmap parent t) /\
 result(coord q)(S(home_width ts j))(catalog_bank ts)(padded_atlas ts)(2^j)(nominations ts j)=Some(expand left_addr right_addr t).
Proof. intro t;set(ds:=RadixCatalogDescriptors.declared ts j(coord q));set(h:=home_width ts j).
 destruct(RadixCatalogDescriptors.descriptor_bank ts j(coord q))as [Ct[Packed[H Len]]];fold t ds h in Ct,Packed,H;fold t in Len.
 destruct(directories ts j(coord q))as[_ [Cap _]];fold h in Cap.
 assert(X:pack_rows h ds=Some t)by(rewrite <-Ct;exact(eq_sym Packed)). assert(K:length ds<=2^h)by(unfold ds,RadixCatalogDescriptors.declared;rewrite length_map;assumption).
 split.
 - unfold parent_bank;fold h;assert(A:map(RadixLevelGather.bits(coord q))(parents ts j)=map parent ds)by(unfold ds,RadixCatalogDescriptors.declared;rewrite map_map;reflexivity).
   now rewrite A,pack_map,X by assumption.
 - unfold result,nominations,kids;rewrite mapped_pairs;fold h.
   pose proof(@packed_pairs descriptor bytes left_addr right_addr h ds K)as Y;rewrite X in Y;cbn [option_map]in Y.
   assert(PL:paired left_addr right_addr ds=paired(fun b=>expected(catalog_bank ts)(padded_atlas ts)(2^j)(coord q)(child(2^j)b false))(fun b=>expected(catalog_bank ts)(padded_atlas ts)(2^j)(coord q)(child(2^j)b true))(parents ts j)).
   { unfold ds,RadixCatalogDescriptors.declared,paired;rewrite flat_map_concat_map,map_map,flat_map_concat_map;reflexivity. }
   rewrite PL in Y;exact Y.
Qed.
Definition level_work n kw p h aw k f:=query_cost n kw p(S h)(2*k)+(7*f+12)*(2*k)+(2*aw+12)*k+
 (4*k+1+(1+h*(8*k+3))+(h+4*aw+11)*k+2).
Definition level_time g kw p h aw f:=query_time g kw p(S h)+(4*S h+7*f+8)+(4*h+2*aw+10)+
 (3*h+1+1+(1+h*(6*h+5))+(4*h+h+4*aw+7)+2).
(** A single address sort and predecessor scan for all atlas pieces, original
    sites and crossing blocks. The last graph is literally the scheduled
    instruction of the checked catalog driver. *)
Theorem catalog_instruction {A:Set} b q ts j(rest o:term RadixLevelHost.symbol A):
 0<b->operands_size ts<=q->j<RadixCatalog.exponent ts->
 let f:=coord q in let h:=home_width ts j in let rw:=field_bits b q in let vs:=padded_atlas ts in let bank:=catalog_bank ts in let ws:=2^j in let ss:=nominations ts j in
 let k:=length(parents ts j)in let n:=1+SparseViewNames.piece_count vs+2*k in let kw:=S(keywidth f)in let p:=S f+3*f in let g:=Nat.log2_up(S n)+kw in let aw:=RadixLevelGather.aw f in
 exists input dir par d work,input_bank f(S h)bank vs ws ss=Some input /\ static_bank f(S h)(length bank)ws ss=Some dir /\ parent_bank ts j q=Some par /\
 RadixScatterNextParallel.trail positive table
 (RadixGatherPairHost.start gather (keywidth f) f(3*f)(S h)(group_cmp f)(tag_field(keywidth f))(column_value f)input
 (resume dir(pack_cont par(rename Core(to_directory aw rw h rest o))))) d work
 (place Core(equation(RadixLevelDriver.instruction aw rw(RadixStoredLevel.batch ts j f)rest)o)) /\
 d<=level_time g kw p h aw f /\ work<=level_work n kw p h aw k f.
Proof.
 intros B Fit J f h rw vs bank ws ss k n kw p g aw.
 set(t:=RadixCatalogDescriptors.tree ts j f);destruct(RadixCatalogDescriptors.descriptor_bank ts j f)as[Ct [Pack[H Len]]];fold t h k in Ct,Pack,H,Len.
 destruct(directories ts j f)as [Count [Cap _]];fold k h in Count,Cap.
 assert(Orig:0<k)by(unfold k,parents,sites;cbn;lia).
 assert(Size:length ss=2*k)by apply RadixScatterNextPieceProgram.count.
 assert(Non:ss<>[])by(intro E;rewrite E in Size;cbn in Size;lia).
 assert(Cap2:length ss<=2^S h)by(rewrite Size,Nat.pow_succ_r';lia).
 destruct(@atlas_fields q ts Fit)as[Bc V];fold f bank vs in Bc,V.
 pose proof(@child_fields q ts j Fit(Nat.lt_le_incl _ _ J))as F;fold ws f ss vs in F.
 assert(W:0<ws)by(unfold ws;pose proof(Nat.pow_nonzero 2 j ltac:(lia));lia).
 set(cont:=rename Core(to_directory aw rw h rest o)).
 destruct(@resolve_all A f(S h)bank vs ws ss(pack_cont(rmap parent t)cont) Non Cap2 Bc V W F)as [input[dir[answer[d[work[Src[Prog[Out[Run[D Work]]]]]]]]]].
 destruct(parent_geometry ts j q)as [Parents Target];fold t ws vs bank f h ss in Target,Parents.
 pose proof(eq_trans(eq_sym Out)Target)as Match;injection Match as ->.
 destruct(@RadixCatalogDescriptors.descriptor_good b q ts j B Fit)as [Pk[Rk[Sk Fixed]]].
 change (Forall(fixed aw)(seq_of t))in Fixed.
 assert(L:Forall(fun x=>length(left_addr x)<=aw)(seq_of t))by(eapply Forall_impl;[|exact Fixed];intros x [_ [Le _]];lia).
 destruct(@guarded_collect A aw t cont L)as [e [u [Pair [E U]]]].
 change(length(seq_of t)<=2^rw)in Sk.
 destruct(@RadixGatherDirectoryHost.guarded_instruction A aw rw h t rest o Pack ltac:(rewrite Len;exact Cap) Sk Fixed)as [_ [a [v [Dir [Da Va]]]]].
 exists input,dir,(rmap parent t),(d+e+a),(work+u+v);split;[exact Src|];split;[exact Prog|];split;[exact Parents|];split.
 - eapply RadixScatterNextParallel.append;[eapply RadixScatterNextParallel.append;[exact Run|exact Pair]|]. unfold cont;rewrite backwards_start.
   pose proof(@RadixGuarded.lift _ _ Core RadixLevelHost.positive positive RadixLevelHost.table table
      (fun _=>eq_refl)(fun _ _=>eq_refl) A _ _ _ _ Dir)as Last;pose proof(RadixCatalogDescriptors.instruction_agrees ts j f)as Eq.
   change(RadixGatherDirectoryBatch.batch h t=RadixStoredLevel.batch ts j f)in Eq;now rewrite <-Eq.
 - assert(K:leaves t=k)by(rewrite <-seq_length;exact Len);rewrite K in Va,U;rewrite Size in D,Work;fold n kw p g in D,Work;fold aw in E,U.
   unfold level_time,level_work;split;apply Nat.add_le_mono;try assumption.
   + apply Nat.add_le_mono;[exact D|lia].
   + eapply Nat.le_trans;[exact Da|];repeat first [apply Nat.le_refl|exact H|apply Nat.add_le_mono|apply Nat.mul_le_mono].
   + apply Nat.add_le_mono;[exact Work|lia].
Qed.
Print Assumptions catalog_instruction.

Definition bound ts q j:=let k:=length(parents ts j)in let f:=coord q in
 level_work(1+SparseViewNames.piece_count(padded_atlas ts)+2*k)(S(keywidth f))(S f+3*f)(home_width ts j)(RadixLevelGather.aw f)k f.
Lemma one_bound ts q j:operands_size ts<=q->bound ts q j<=(180*100)*((q+1)*NetBits.exponent q).
Proof. intro Fit;set(e:=NetBits.exponent q);set(k:=length(parents ts j));set(h:=home_width ts j);set(f:=coord q);set(P:=SparseViewNames.piece_count(padded_atlas ts)).
 pose proof(NetBits.exponent_pos q)as E;pose proof(NetBits.ex_bound q)as[_ Q];fold e in Q,E.
 destruct(directories ts j f)as[K [Cap _]];fold k h in K,Cap. assert(H:h<=e+4)by(unfold h,home_width;apply Nat.log2_up_le_pow2;[lia|];rewrite Nat.pow_add_r;change(2^4)with 16;lia).
 pose proof(atlas_piece_budget ts)as A;fold P in A.
 assert(C:k<=7*(q+1))by lia;assert(V:P<=6*(q+1))by lia;assert(F:f<=8*e)by(unfold f,coord;fold e;lia).
 assert(Full:bound ts q j<=level_work(1+6*(q+1)+2*(7*(q+1)))(S(8*e+8*e))(S(8*e)+3*(8*e))(e+4)(S(8*e+8*e))(7*(q+1))(8*e)).
 { unfold bound,level_work,query_cost,RadixLevelGather.aw,keywidth;fold k f h P;repeat first[apply Nat.le_refl|exact C|exact V|exact F|exact H|apply le_n_S|apply Nat.add_le_mono|apply Nat.mul_le_mono]. }
 eapply Nat.le_trans;[exact Full|];unfold level_work,query_cost;clear -E;nia.
Qed.
From PTSrk.ExplicitPTS Require Import Serial RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require RadixWork.
Theorem serial_instruction_charge ws lib b:parse(records ws)=Some lib->0<b->
 let q:=length ws in let ts:=file_operands lib in let n:=Serial.bits b q in
 fold_right Nat.add 0(map(bound ts q)(seq 0(RadixCatalog.exponent ts)))<=(360*100)*(n+1)*Nat.log2_up(n+2).
Proof. intros Parse B q ts n;pose proof(file_operand_budget lib)as F;pose proof(parse_storage _ _ Parse)as Raw;unfold records in Raw;rewrite length_map,length_seq in Raw.
 assert(M:operands_size ts<=q)by(unfold ts,q;assert(length ws/4<=length ws)by(apply Nat.Div0.div_le_upper_bound;lia);lia).
 set(e:=NetBits.exponent q);assert(Sum:forall k,fold_right Nat.add 0(map(bound ts q)(seq 0 k))<=k*((180*100)*((q+1)*e))).
 { intro k;generalize 0 at 2;intro i;revert i;induction k;intro i;[reflexivity|cbn [seq map fold_right];specialize(IHk(S i));pose proof(@one_bound ts q i M)as N;fold e in N;nia]. }
 eapply Nat.le_trans;[apply Sum|]. pose proof(@RadixWork.serial_padding b q B)as Bytes;pose proof(@RadixWork.word_count_le_bits b q B)as Words;fold e n in Bytes,Words.
 assert(Num:RadixCatalog.exponent ts<=Nat.log2_up(n+2))by(unfold RadixCatalog.exponent;apply Nat.log2_up_le_mono;lia). nia.
Qed.
Print Assumptions serial_instruction_charge.
