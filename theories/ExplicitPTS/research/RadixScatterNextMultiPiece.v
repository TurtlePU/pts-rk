From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseViewNames RadixLookup
 RadixGatherReads RadixGatherPorts RadixScatterNextInputs RadixScatterNextResolve RadixScatterNextAffineRows.
From PTSrk.ExplicitPTS.research Require RadixReplyRows RadixScatterNextAffinePorts RadixScatterNextAffine.
Import ListNotations.
Set Implicit Arguments.
Definition keywidth f:=f+f.
Definition packet f (a:bool) g p (tail:bytes):bytes:=a::digits f p++digits f g++tail.
Definition numeric f g p:=p+2^f*g.
Lemma parsed f a g p tail:g<2^f->p<2^f->
 RadixLookup.address(keywidth f)(packet f a g p tail)=numeric f g p /\
 group_of f(keywidth f)(packet f a g p tail)=g /\tag_field(keywidth f)(packet f a g p tail)=tail.
Proof. intros G P;set(k:=digits f p++digits f g);assert(L:length k=keywidth f)by(unfold k,keywidth;rewrite length_app,!digits_length;lia).
 assert(A:RadixLookup.address(keywidth f)(packet f a g p tail)=numeric f g p).
 { unfold RadixLookup.address,packet;cbn [tl];rewrite app_assoc;fold k;rewrite <-L,OccurrenceViews.take_prefix;unfold k,numeric;now rewrite number_app,digits_length,!digits_number by assumption. }
 split;[exact A|];split;[unfold group_of,numeric in *;rewrite A,Nat.mul_comm,Nat.div_add by(apply Nat.pow_nonzero;lia);rewrite Nat.div_small by assumption;reflexivity|].
 unfold tag_field,packet;cbn [tl];rewrite app_assoc;fold k;rewrite <-L,skipn_app,skipn_all,Nat.sub_diag;reflexivity.
Qed.
Definition seg_write f cap gid d:=packet f false gid(lower d)(contents f cap d).
Fixpoint segs f cap start (vs:list view):list bytes:=match vs with []=>[]|v::tl=>
 map(seg_write f cap start)(intervals 0 v)++segs f cap(S start)tl end.
Lemma present_segment f cap vs:forall i j v d,nth_error vs j=Some v->In d(intervals 0 v)->In(seg_write f cap(i+j)d)(segs f cap i vs).
Proof. induction vs;intros i [|j] v d V InD;try discriminate;cbn [segs];apply in_or_app.
 - inversion V;subst;left;rewrite Nat.add_0_r;now apply in_map.
 - right;replace(i+S j)with(S i+j)by lia;eauto. Qed.
Lemma identify_segment f cap vs:forall i x,In x(segs f cap i vs)->exists j v d,nth_error vs j=Some v /\ In d(intervals 0 v) /\x=seg_write f cap(i+j)d.
Proof. induction vs;intros i x H;[contradiction|];cbn [segs]in H;apply in_app_iff in H as [I|I].
 - apply in_map_iff in I as [d [X D]];exists 0,a,d;rewrite Nat.add_0_r;auto.
 - destruct(IHvs _ _ I)as [j [v [d [V [D X]]]]];exists(S j),v,d;replace(i+S j)with(S i+j)by lia;auto.
Qed.
Lemma segs_count f cap vs:forall i,length(segs f cap i vs)<=SparseViewNames.piece_count vs.
Proof. unfold SparseViewNames.piece_count;induction vs;intro i;[reflexivity|]. cbn [segs map fold_right];rewrite length_app,length_map;specialize(IHvs(S i));pose proof(cells_per_view a 0);lia. Qed.
Definition column_value f x:=let d:=triple f(tag_field(keywidth f)x)in RadixScatterNextAffine.interleave(fields f 0 0 0(lower d)(upper d)(source d)).
Definition group_cmp f:=comparison false(keywidth f)f.
Definition request f h gid pos home:=packet f true gid pos(digits h home).
Record point:=Point{group:nat;offset:nat;fallback_id:nat;fallback_block:nat}.
Fixpoint probes f h i (ps:list point):list bytes:=match ps with []=>[]|x::xs=>request f h(group x)(offset x)i::probes f h(S i)xs end.
Definition rows f h c vs ps:=segs f c 0 vs++probes f h 0 ps.
Lemma no_asks f c vs:forall i,filter ask(segs f c i vs)=[].
Proof. intros i;apply filter_empty;intros x I;destruct(identify_segment _ _ _ _ _ I)as[j [v [d [_ [_ ->]]]]];reflexivity. Qed.
Lemma select_probes f h ps:forall i,filter ask(probes f h i ps)=probes f h i ps.
Proof. induction ps;intros;cbn [probes filter];[reflexivity|];now rewrite IHps. Qed.
Lemma probes_count f h ps:forall i,length(probes f h i ps)=length ps.
Proof. induction ps;intros;cbn;auto. Qed.
Lemma source_member f h c vs ps x:In x(rows f h c vs ps)->ask x=false->
 exists j v d,nth_error vs j=Some v /\ In d(intervals 0 v) /\ x=seg_write f c j d.
Proof. unfold rows;rewrite in_app_iff;intros [X|X] A.
 - exact(identify_segment _ _ _ _ _ X).
 - pose proof (select_probes f h ps 0) as E;rewrite <-E in X;apply filter_In in X as [_ T];congruence. Qed.
Definition selected f xs q:=reference false(keywidth f)f xs q.
Definition alu_row f c w (p:point)(src:option bytes):=
 let d:=match src with Some x=>triple f(tag_field(keywidth f)x)|None=>Segment 0 0 0 end in
 component f (offset p)(offset p+w)c(fallback_id p)(fallback_block p)(match src with Some _=>true|None=>false end)(lower d)(upper d)(source d).
Lemma aligned f c w p xs q:RadixScatterNextAffinePorts.payload(alu_row f c w p(selected f xs q))=
 RadixGatherPorts.response(keywidth f)(3*f)(group_cmp f)(column_value f)xs q.
Proof. unfold group_cmp;rewrite dispatch_response;fold(selected f xs q);destruct(selected f xs q)as[x|].
 - change (true::RadixScatterNextAffine.interleave(fields f(offset p)(offset p+w)c(lower(triple f(tag_field(keywidth f)x)))(upper(triple f(tag_field(keywidth f)x)))(source(triple f(tag_field(keywidth f)x))))=true::column_value f x);now rewrite donor_columns.
 - change (false::RadixScatterNextAffine.interleave(fields f(offset p)(offset p+w)c 0 0 0)=false::repeat false(3*f));now rewrite donor_columns,all_zero.
Qed.
Definition limit f vs:=length vs<=2^f /\ Forall(fun v=>extent v<2^f)vs.
Lemma source_fits f vs i v d:limit f vs->nth_error vs i=Some v->In d(intervals 0 v)->i<2^f /\ lower d<2^f /\ upper d<2^f.
Proof. intros [N F] V I;assert(K:i<length vs)by(apply nth_error_Some;congruence).
 pose proof(proj1(Forall_forall _ _)F v (nth_error_In _ _ V))as E;change(extent v<2^f)in E;destruct(limits _ _ _ I)as[H L];split;[exact(Nat.lt_le_trans _ _ _ K N)|split;[eapply Nat.lt_trans;[exact L|]|]];lia. Qed.
(** A single input bank may mix arbitrary views and order, including
    duplicate requests. A hit is valid only in the same view. *)
Theorem resolve_group f h c vs ps i p v w:c<2^f->limit f vs->nth_error vs(group p)=Some v->
 offset p+w<2^f->0<w->let q:=request f h(group p)(offset p)i in let xs:=rows f h c vs ps in
 RadixScatterNextAffinePorts.value(alu_row f c w p(selected f xs q))=
 RadixLevelGather.bits f(match alias v 0(offset p)w with Some a=>Original(Nat.min a c)|None=>Window(fallback_id p)(fallback_block p)end).
Proof.
 intros C Fit V Bound W q xs;assert(G:group p<2^f)by(destruct Fit as [N _];assert(group p<length vs)by(apply nth_error_Some;congruence);lia).
 destruct(@parsed f true (group p)(offset p)(digits h i)G ltac:(lia))as [Aq [Gq _]];change(RadixLookup.address(keywidth f)q=numeric f(group p)(offset p))in Aq;change(group_of f(keywidth f)q=group p)in Gq.
 destruct(@group_predecessor_total(keywidth f)f xs q)as[Missing Hit];fold(selected f xs q)in Missing,Hit.
 assert(Cand:forall d,In d(intervals 0 v)->lower d<=offset p->In(seg_write f c(group p)d)xs /\ group_candidate(keywidth f)f q(seg_write f c(group p)d)).
 { intros d D L;destruct(@source_fits f vs (group p) v d Fit V D)as [_ [Lo _]];destruct(@parsed f false(group p)(lower d)(contents f c d)G Lo)as[A [B _]];fold(seg_write f c(group p)d)in A,B.
   split;[apply in_or_app;left;apply(@present_segment f c vs 0 (group p) v d V D)|]. unfold group_candidate;rewrite A,Aq,B,Gq;unfold numeric;auto with arith. }
 destruct(selected f xs q)as [y|]eqn:R.
 - destruct(Hit y eq_refl)as [Y [[Ay [Ly Gy]] Max]];destruct(@source_member f h c vs ps y Y Ay)as[j[u[d[U [D ->]]]]].
   destruct(@source_fits f vs j u d Fit U D)as [J [L H]];destruct(@parsed f false j(lower d)(contents f c d)J L)as[A[B T]];fold(seg_write f c j d)in A,B,T.
   rewrite B,Gq in Gy;subst j;rewrite V in U;inversion U;subst u;rewrite A,Aq in Ly;unfold numeric in Ly.
   change(RadixScatterNextAffinePorts.value(component f(offset p)(offset p+w)c(fallback_id p)(fallback_block p)true
   (lower(triple f(tag_field(keywidth f)(seg_write f c(group p)d))))(upper(triple f(tag_field(keywidth f)(seg_write f c(group p)d))))(source(triple f(tag_field(keywidth f)(seg_write f c(group p)d)))))=
   RadixLevelGather.bits f(match alias v 0(offset p)w with Some a=>Original(Nat.min a c)|None=>Window(fallback_id p)(fallback_block p)end)).
   rewrite T,triple_contents,encoded_address by assumption;cbn [lower upper source].
   rewrite in_range by(first[assumption|pose proof(Nat.le_min_r (source d)c);lia]).
   rewrite(proj2(Nat.leb_le (lower d)(offset p))ltac:(lia));cbn [andb];rewrite saturated.
   destruct(Nat.leb_spec(offset p+w)(upper d))as [E|Cross].
   + assert(Key:alias v 0(offset p)w=Some(maps_at d(offset p)))by(apply(@alias_interval v 0(offset p)w _ ltac:(lia)W);exists d;unfold covers;split;[assumption|split;[lia|reflexivity]]).
     now rewrite Key.
   + destruct(alias v 0(offset p)w)as[a|]eqn:F;[|reflexivity]. apply(@alias_interval v 0(offset p)w a ltac:(lia)W)in F as[e[K[[Start End]Val]]].
     destruct(Cand e K Start)as [M P];specialize(Max _ M P);destruct(@source_fits f vs (group p) v e Fit V K)as [_[Le _]].
     pose proof(proj1(@parsed f false(group p)(lower e)(contents f c e)G Le))as AE;fold(seg_write f c(group p)e)in AE;rewrite A,AE in Max;unfold numeric in Max.
     assert(d=e)by(eapply(@covering_unique v 0 e d(offset p));eauto;lia);subst;lia.
 - unfold alu_row;rewrite encoded_address by assumption;rewrite RadixScatterNextAffine.address_value;cbn [andb].
   destruct(alias v 0(offset p)w)as[a|]eqn:F;[|reflexivity]. apply(@alias_interval v 0(offset p)w a ltac:(lia)W)in F as[e[K[[Start End]Val]]].
   destruct(Cand e K Start)as [M P];exfalso;exact(proj1 Missing eq_refl _ M P).
Qed.
Print Assumptions resolve_group.

Definition origin f:view:=[(0,2^f-1)].
Definition all_views f (vs:list view):=origin f::vs.
Definition locate w s:=match s with Original a=>Point 0 a 0 0|Window id b=>Point(S id)(b*w)id b end.
Definition position w s:=offset(locate w s).
Definition valid_site f w (vs:list view)s:=position w s+w<2^f /\ match s with Original _=>True|Window id b=>id<length vs end.
Lemma origin_alias f p w:p+w<2^f->0<w->alias(origin f)0 p w=Some p.
Proof. intros B W;unfold origin;cbn [alias fst snd];rewrite !Nat.add_0_l,(proj2(Nat.ltb_lt p (2^f-1))ltac:(lia)),(proj2(Nat.leb_le (p+w)(2^f-1))ltac:(lia)),Nat.sub_0_r;reflexivity. Qed.
Lemma site_row f h bank vs ps i w s:length bank<2^f->limit f(all_views f vs)->valid_site f w vs s->0<w->
 let p:=locate w s in let q:=request f h(group p)(offset p)i in let xs:=rows f h(length bank)(all_views f vs)ps in
 RadixScatterNextAffinePorts.value(alu_row f(length bank)w p(selected f xs q))=RadixLevelGather.bits f(resolve bank vs w s).
Proof. intros Cap F [End Id] W;destruct s as [a|id b];intros p q xs.
 - pose proof(@resolve_group f h(length bank)(all_views f vs)ps i p(origin f)w Cap F eq_refl End W)as R.
   change(offset p)with a in R;rewrite origin_alias in R by assumption;exact R.
 - assert(V:nth_error(all_views f vs)(group p)=Some(get_view vs id)).
   { change(nth_error vs id=Some(nth id vs []));apply nth_error_nth',Id. }
   exact(@resolve_group f h(length bank)(all_views f vs)ps i p(get_view vs id)w Cap F V End W).
Qed.
Lemma fits_ok f c w p v:RadixScatterNextAffinePorts.fits f(alu_row f c w p v).
Proof. unfold alu_row;apply component_fit. Qed.
Lemma static_dir f c w p v:RadixScatterNextAffinePorts.program(RadixScatterNextAffinePorts.columns(alu_row f c w p v))(RadixScatterNextAffinePorts.ending(alu_row f c w p v))=
 RadixScatterNextAffinePorts.program(RadixScatterNextAffinePorts.columns(alu_row f c w p None))(RadixScatterNextAffinePorts.ending(alu_row f c w p None)).
Proof. unfold alu_row;destruct v;[unfold RadixScatterNextAffinePorts.program;cbn [component RadixScatterNextAffinePorts.columns RadixScatterNextAffinePorts.ending];now rewrite static_columns|reflexivity]. Qed.
Lemma probe_homes f h ps:forall i,map(tag_field(keywidth f))(probes f h i ps)=map(digits h)(seq i(length ps)).
Proof. induction ps;intros i;[reflexivity|]. cbn [probes map length seq];f_equal;[|apply IHps].
 unfold tag_field,request,packet;cbn [tl];rewrite app_assoc;replace(keywidth f)with(length(digits f(offset a)++digits f(group a)))by(rewrite length_app,!digits_length;reflexivity).
 rewrite skipn_app,skipn_all,Nat.sub_diag;reflexivity.
Qed.
Lemma sized f x:RadixReplyRows.size_ok f(3*f)(group_cmp f)(column_value f)x.
Proof. split;[unfold group_cmp;rewrite compare_size;cbn [compare_width];unfold keywidth;lia|intros _;unfold column_value;apply interleave_width]. Qed.
Print Assumptions site_row.
