From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixOrder RadixPorts
 SparseViewNames RadixLookup RadixReplyRows RadixReplyValues RadixLookup RadixGatherPorts RadixOccurrenceGroups
 RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.

Record interval:=Segment {lower:nat;upper:nat;source:nat}.
Fixpoint intervals base (v:view):list interval:=match v with
 |[]=>[]|(src,n)::rest=>match n with
  |0=>intervals base rest |S _=>Segment base(base+n)src::intervals(base+n)rest end end.
Definition covers p i w:=lower p<=i /\ i+w<=upper p.
Definition maps_at p i:=source p+(i-lower p).
Lemma lower_bound xs :forall base x,In x(intervals base xs)->base<=lower x.
Proof. induction xs as [|[src [|n]]xs IH];intros b p M;cbn [intervals] in M;[contradiction|eapply IH;exact M|].
 destruct M as [<-|M];[reflexivity|pose proof(IH _ _ M);lia]. Qed.
Lemma limits xs :forall base x,In x(intervals base xs)->upper x<=base+extent xs /\ lower x<upper x.
Proof. induction xs as [|[src [|n]]xs IH];intros b p M;cbn [intervals] in M;[contradiction| |].
 - specialize(IH _ _ M);exact IH.
 - change(upper p<=b+(S n+extent xs) /\ lower p<upper p).
   destruct M as [<-|M];[cbn [lower upper];lia|pose proof(IH _ _ M);lia].
Qed.
Lemma covering_unique xs :forall base x y i,
 In x(intervals base xs)->In y(intervals base xs)->lower x<=lower y<=i->i<upper x->y=x.
Proof. induction xs as [|[s [|n]]xs IH];intros b x y i X Y L U;cbn [intervals] in X,Y;[contradiction|eauto|].
 destruct X as [<-|X],Y as [<-|Y];cbn [upper lower] in *;[reflexivity|pose proof(lower_bound _ _ _ Y);lia|pose proof(lower_bound _ _ _ X);lia|eauto].
Qed.
Lemma alias_interval xs :forall base i w a,base<=i->0<w->
 (alias xs base i w=Some a <-> exists x,In x(intervals base xs)/\covers x i w /\ a=maps_at x i).
Proof.
 induction xs as [|[src n]xs IH];intros base i w a B W;[split;[discriminate|intros [x [[] _]]]|].
 destruct n as [|n].
 - cbn [alias intervals];rewrite Nat.add_0_r,(proj2(Nat.ltb_ge _ _)B);apply IH;assumption.
 - cbn [alias intervals]. destruct(Nat.ltb_spec i(base+S n))as [Before|After].
   + destruct(Nat.leb_spec(i+w)(base+S n))as [Fits|Cross].
     * split.
       -- intro E;injection E as <-;exists(Segment base(base+S n)src);split;[now left|unfold covers,maps_at;cbn;auto].
       -- intros[x [[<-|X] [C Arg]]];[now subst|pose proof(lower_bound _ _ _ X);unfold covers in C;lia].
     * split;[discriminate|]. intros[x [[<-|X] [C Arg]]];unfold covers in C;cbn in C;
       [lia|pose proof(lower_bound _ _ _ X);lia].
   + rewrite IH by lia;split;intros[x [X [C Arg]]];exists x;split;[now right|auto| |auto].
     destruct X as [<-|X];[unfold covers in C;cbn in C;lia|exact X].
Qed.
Definition contents f cap x:=digits f(lower x)++digits f(upper x)++digits f(Nat.min(source x)cap).
Definition write f cap x:=false::digits f(lower x)++contents f cap x.
Definition query f h home pos:=true::digits f pos++digits h home.
Fixpoint requests f h home (ps:list nat):list bytes:=match ps with
 |[]=>[]|p::tl=>query f h home p::requests f h(S home)tl end.
Definition rows f h cap v ps:=map(write f cap)(intervals 0 v)++requests f h 0 ps.
Definition scalar_of f (bs:bytes):= number(firstn f bs).
Definition reported f cap pos w (reply:bytes):option nat:=match reply with
 |true::bs=>let lo:=scalar_of f bs in let hi:=scalar_of f(skipn f bs)in
   let src:=scalar_of f(skipn f(skipn f bs))in
   if pos+w<=?hi then Some(Nat.min(src+(pos-lo))cap)else None
 |_=>None end.
Definition valid f cap v:=extent v<2^f /\ cap<2^f.
Lemma field_fit f n tail:n<2^f->scalar_of f(digits f n++tail)=n /\skipn f(digits f n++tail)=tail.
Proof. intro Fit;unfold scalar_of;rewrite firstn_app,skipn_app,digits_length,Nat.sub_diag;cbn [firstn skipn].
 rewrite firstn_all2,skipn_all2,app_nil_r by(rewrite digits_length;lia);rewrite digits_number by assumption;auto. Qed.
Lemma saturated a d cap:Nat.min(Nat.min a cap+d)cap=Nat.min(a+d)cap.
Proof. destruct(Nat.le_gt_cases a cap);[rewrite (Nat.min_l a cap) by lia;reflexivity|rewrite (Nat.min_r a cap) by lia;rewrite !Nat.min_r by lia;reflexivity]. Qed.
Lemma reported_fields f cap x pos w : upper x<2^f-> lower x<2^f->cap<2^f->
 reported f cap pos w(true::contents f cap x)=
 if pos+w<=?upper x then Some(Nat.min(maps_at x pos)cap)else None.
Proof.
 intros U L C;cbn [reported];unfold contents.
 destruct(@field_fit f (lower x) (digits f (upper x)++digits f(Nat.min(source x)cap)) L) as [A B];rewrite A,B.
 destruct(@field_fit f (upper x) (digits f(Nat.min(source x)cap)) U)as [D E];rewrite D,E.
 assert (R:Nat.min(source x)cap<2^f)by(pose proof(Nat.le_min_r (source x)cap);lia).
 assert (S:scalar_of f(digits f(Nat.min(source x)cap))=Nat.min(source x)cap).
 { rewrite <-(app_nil_r(digits f(Nat.min(source x)cap)));apply field_fit;assumption. }
 rewrite S,saturated;reflexivity.
Qed.
Lemma zero_group f x:group_of f f x=0.
Proof. unfold group_of,address;apply Nat.div_small. eapply Nat.lt_le_trans;[apply word_range|].
 apply Nat.pow_le_mono_r;[lia|rewrite length_firstn;lia].
Qed.
Lemma no_check f xs q:reference false f f xs q=predecessor f xs(address f q).
Proof. unfold reference;destruct(predecessor f xs(address f q));[cbn [check_source];now rewrite !zero_group|reflexivity]. Qed.
Lemma true_requests f h ps:forall i,Forall(fun q=>ask q=true)(requests f h i ps).
Proof. induction ps;intros i;constructor;[reflexivity|apply IHps]. Qed.
Lemma all_queries f h ps:forall i,filter ask(requests f h i ps)=requests f h i ps.
Proof. induction ps;intros i;[reflexivity|];cbn [requests filter];unfold ask at 1;cbn [query hd];now rewrite IHps. Qed.
Lemma no_writes f cap ints:filter ask(map(write f cap)ints)=[].
Proof. induction ints;cbn [map filter];[reflexivity|exact IHints]. Qed.
Lemma only_write f h cap v ps y:In y(rows f h cap v ps)->ask y=false->
 exists x,In x(intervals 0 v)/\y=write f cap x.
Proof. unfold rows;rewrite in_app_iff;intros [Y|Y] A.
 - apply in_map_iff in Y as [x [<- I]];eauto.
 - pose proof(proj1(Forall_forall _ _)(@true_requests f h ps 0) _ Y);congruence.
Qed.
Lemma entered_write f cap x:lower x<2^f->address f(write f cap x)=lower x /\ tag_field f(write f cap x)=contents f cap x.
Proof. intro Fit;unfold address,tag_field,write;cbn [tl];apply field_fit;assumption. Qed.
Lemma entered_query f h i p:p<2^f->address f(query f h i p)=p /\ tag_field f(query f h i p)=digits h i.
Proof. intro Fit;unfold address,tag_field,query;cbn [tl];apply field_fit;assumption. Qed.
Definition reply f xs q:=RadixGatherPorts.response f (3*f) (fun _=>[]) (tag_field f) xs q.
Theorem resolve_reply f h cap v ps i pos w :valid f cap v->pos<2^f->0<w->
 reported f cap pos w(reply f(rows f h cap v ps)(query f h i pos))=
 option_map(fun p=>Nat.min p cap)(alias v 0 pos w).
Proof.
 intros [Ext Cap] Pos W;set(xs:=rows f h cap v ps);set(q:=query f h i pos).
 assert(Q:address f q=pos)by(apply entered_query,Pos).
 assert (InWrite:forall x,In x(intervals 0 v)->In(write f cap x)xs)by(intros;unfold xs,rows;apply in_or_app;left;apply in_map;assumption).
 assert (Fits:forall x,In x(intervals 0 v)->lower x<2^f /\ upper x<2^f)by(intros x X;pose proof(limits _ _ _ X);lia).
 destruct(@group_predecessor_total f f xs q)as [NoneP SomeP];rewrite no_check in NoneP,SomeP.
 assert (Cand:forall x,In x(intervals 0 v)->lower x<=pos->group_candidate f f q(write f cap x)).
 { intros x X B;unfold group_candidate;rewrite !zero_group,Q,(proj1(@entered_write f cap x(proj1(Fits _ X))));auto. }
 unfold reply,RadixGatherPorts.response. destruct(predecessor f xs(address f q))as [y|]eqn:E.
 - destruct(SomeP y eq_refl)as [Y [[Ay [Ly _]] Max]].
   destruct(@only_write f h cap v ps y Y Ay)as [x [X ->]].
   destruct(Fits _ X)as [L U];destruct(@entered_write f cap x L)as [Ax Payload].
   change (reported f cap pos w(true::tag_field f(write f cap x))=option_map(fun p=>Nat.min p cap)(alias v 0 pos w));rewrite Payload,reported_fields by assumption.
   rewrite Ax,Q in Ly. destruct(Nat.leb_spec(pos+w)(upper x))as [Fit|Cross].
   + assert (A:alias v 0 pos w=Some(maps_at x pos)).
     { apply (@alias_interval v 0 pos w _ ltac:(lia) W);exists x;unfold covers;auto. }
     now rewrite A.
   + destruct(alias v 0 pos w)as [a|]eqn:A;[|reflexivity].
     apply (@alias_interval v 0 pos w a ltac:(lia) W)in A as [y [J [[Start End] Val]]].
     pose proof(Max _ (InWrite _ J)(Cand _ J Start))as M;
     rewrite Ax,(proj1(@entered_write f cap y(proj1(Fits _ J))))in M.
     assert(Eq:x=y)by(eapply(@covering_unique v 0 y x pos);eauto;lia). rewrite Eq in Cross;lia.
 - cbn [read_payload payload reported];destruct(alias v 0 pos w)as [p|]eqn:A;[|reflexivity].
   apply (@alias_interval v 0 pos w p ltac:(lia) W)in A as [x [X [[L U] V]]].
   exfalso;exact(proj1 NoneP eq_refl _ (InWrite _ X)(Cand _ X L)).
Qed.
Definition row_bank f h cap v ps:=
 let xs:=rows f h cap v ps in pack_rows(Nat.log2_up(S(length xs)))xs.
Lemma req_fields f h ps:forall i,
 map (tag_field f)(requests f h i ps)=map(digits h)(seq i(length ps)).
Proof. induction ps;intros i;[reflexivity|]. cbn [requests length seq map].
 unfold query,tag_field at 1;cbn [tl];rewrite skipn_app,digits_length,skipn_all2,Nat.sub_diag by(rewrite digits_length;lia);cbn;f_equal;apply IHps.
Qed.
Lemma req_len f h ps:forall i,length(requests f h i ps)=length ps.
Proof. induction ps;intros;cbn;auto. Qed.
Lemma row_kinds f h cap v ps:Forall(RadixReplyRows.size_ok 0 (3*f) (fun _=>[])(tag_field f))(rows f h cap v ps).
Proof.
 unfold rows;apply Forall_app;split.
 - rewrite Forall_map;apply Forall_forall;intros x _;split;[reflexivity|];intros _;unfold write,tag_field,contents;cbn [tl].
   rewrite skipn_app,digits_length,skipn_all2,Nat.sub_diag by(rewrite digits_length;lia);cbn [skipn].
   rewrite !length_app,!digits_length;cbn [length];lia.
 - apply Forall_forall;intros x X;pose proof(proj1(Forall_forall _ _)(@true_requests f h ps 0) _ X);split;[reflexivity|congruence].
Qed.
Lemma cells_per_view v :forall base,length(intervals base v)<=length v.
Proof. induction v as [|[s [|n]]v IH];intro;cbn [intervals length];try lia;[specialize(IH base)|specialize(IH(base+S n))];lia. Qed.
Definition all_results f xs h ps := map (reply f xs)(requests f h 0 ps).
Theorem physical_piece_lookup {A:Set} f h cap v ps(o:term RadixReplyPorts.symbol A):
 ps<>[]->length ps<=2^h->
 let xs:=rows f h cap v ps in let height_bound:=Nat.log2_up(S(length xs)) in
 let G:=height_bound+S f in let k:=length v+length ps in let P:=1+3*f in
 exists t out d w,row_bank f h cap v ps=Some t /\
 RAMPortTrace.path RadixReplyPorts.positive RadixReplyPorts.table
   (RadixGatherPorts.start f 0 (3*f) h (fun _=>[])(tag_field f)(tag_field f)t o)d w
   (RadixScatter.scatter_end RadixReplyPorts.Sort(RadixScatter.stored out)o) /\
 opt_contents out=all_results f xs h ps /\ opt_height out<=G+h /\
 d<=1+S f*(3*G+4)+(6*G+9+P*(6*G+7))+(1+h*(3*(G+h)+4)) /\
 w<=1+S f*(5*k+3)+(12*k+P*(10*k)+3)+(1+h*(5*length ps+3)).
Proof.
 intros Nonempty Capacity xs Height G K P.
 assert(Size:length xs<=K)by(unfold xs,K,rows;rewrite length_app,length_map,req_len;pose proof(cells_per_view v 0);lia).
 assert(Rows:0<length xs)by(unfold xs,rows;rewrite length_app,req_len;destruct ps;cbn in *;congruence||lia).
 pose proof(@pack_rows_contents bytes Height xs ltac:(unfold Height;apply Nat.lt_le_incl,RadixLevelGather.home_space))as Contents.
 pose proof(@pack_rows_height bytes Height xs)as HT.
 change(opt_contents(row_bank f h cap v ps)=xs)in Contents;change(opt_height(row_bank f h cap v ps)<=Height)in HT.
 destruct(row_bank f h cap v ps)as [t|]eqn:Tree.
 2:{ cbn [opt_contents] in Contents;exfalso;pose proof(f_equal (@length bytes) Contents)as Z;cbn [length] in Z. exact(Nat.lt_irrefl 0 (eq_rect_r(fun k=>0<k) Rows Z)). }
 cbn [opt_contents]in Contents;cbn [opt_height]in HT.
 assert(Queries:filter ask(seq_of t)=requests f h 0 ps)by(rewrite Contents;unfold xs,rows;rewrite filter_app,no_writes,all_queries;reflexivity).
 assert(Sizes:Forall (size_ok 0 (3*f)(fun _=>[])(tag_field f))(seq_of t))by(rewrite Contents;apply row_kinds).
 assert(Count:length(filter ask(seq_of t))=length ps)by(rewrite Queries,req_len;reflexivity).
 assert(Home:map(tag_field f)(filter ask(seq_of t))=map(digits h)(seq 0(length(filter ask(seq_of t)))))by(rewrite Count,Queries;apply req_fields).
 destruct(@RadixGatherPorts.verified_gather f 0 (3*f) h (fun _=>[])(tag_field f)(tag_field f) A t o Sizes (eq_rect_r (fun n=>n<=2^h) Capacity Count) Home)
   as [out[d[w[Path[Read[High[Time Work]]]]]]].
 exists t,out,d,w;split;[reflexivity|];split;[exact Path|].
 assert(C:RadixPartition.leaves t=length xs)by(rewrite <-seq_length,Contents;reflexivity).
 split.
 - etransitivity;[exact Read|]. unfold all_results;change(map(reply f (seq_of t))(filter ask(seq_of t))=map(reply f xs)(requests f h 0 ps));rewrite Queries,Contents;reflexivity.
 -
 change (w<=1+S f*(5*leaves t+3)+(12*leaves t+P*(10*leaves t)+3)+(1+h*(5*length(filter ask(seq_of t))+3)))in Work.
 change (d<=1+S f*(3*(RadixPartition.height t+S f)+4)+(6*(RadixPartition.height t+S f)+9+P*(6*(RadixPartition.height t+S f)+7))+(1+h*(3*(RadixPartition.height t+S f+h)+4)))in Time.
 change(opt_height out<=RadixPartition.height t+S f+h)in High.
 rewrite C,Count in Work;unfold G;split;[eapply Nat.le_trans;[exact High|]|split;[eapply Nat.le_trans;[exact Time|]|eapply Nat.le_trans;[exact Work|]]].
 all:repeat first[apply Nat.le_refl|exact HT|exact Size|apply Nat.add_le_mono|apply Nat.mul_le_mono].
Qed.
Print Assumptions resolve_reply.
Print Assumptions physical_piece_lookup.
