From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortInjection RAMPortFusion RAMPortGraft PRAMNames Intervals ClosedTarget.
From PTSrk.ExplicitPTS.research Require Import RadixInternKeys RadixInternTree RadixInternBank RadixSpanForest.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition from_scan s:=V.K(V.B.K(V.N.K s)).
Definition scan_rows p n:V.table(from_scan p)(from_scan n)=option_map(place from_scan)(S.table p n).
Proof. unfold from_scan;rewrite V.inherited,V.B.inherited,V.N.inherited;destruct(S.table p n);[cbn;rewrite !place_twice;reflexivity|reflexivity]. Qed.
Fixpoint store {A:Set} m:term V.label A:=match m with RadixRAMTrie.Empty=>V.k P.Empty[]|RadixRAMTrie.Leaf v=>V.k P.Tip[V.word(P.id_of v)]|RadixRAMTrie.Fork l r=>V.k P.Branch[store l;store r]end.
Definition entry {A:Set} f xs(o:term V.label A):=equation(V.words xs)
 (RAMPortGraph.node(V.K(V.B.C V.B.Walk))[V.word(digits f 0);V.tape [];V.c V.Launch[V.c V.Index[o]]]).
Definition located {A:Set} f ts m rr ids(o:term V.label A):=equation(V.c V.Located[store m;V.words rr;V.words ids;V.word(digits f 0);
 V.words(ends f 0 ts);V.ranges(offsets f 0 ts)])o.
Lemma ground_words {A B:Set} xs(f:A->term V.label B):sub_term f(rename V.K(@V.B.words A xs))=V.words xs.
Proof. induction xs;[reflexivity|change(V.sc S.Cons[sub_term f(rename V.K(V.B.word a));sub_term f(rename V.K(V.B.words xs))]=V.sc S.Cons[V.word a;V.words xs]);now rewrite V.ground,IHxs]. Qed.
Lemma ground_tape {A B:Set} xs(f:A->term V.label B):sub_term f(rename V.K(@V.B.tape A xs))=V.tape xs.
Proof. induction xs as[|[b op p]xs IH];[reflexivity|change(V.sc(S.Cell b)[sub_term f(rename V.K(V.B.word op));sub_term f(rename V.K(V.B.word p));sub_term f(rename V.K(V.B.tape xs))]=V.sc(S.Cell b)[V.word op;V.word p;V.tape xs]);now rewrite !V.ground,IH]. Qed.
Lemma scan_word {A B:Set} bs(f:A->term V.label B):sub_term f(rename from_scan(@S.word A bs))=V.word bs.
Proof. induction bs;[reflexivity|change(V.k(P.Bit a)[sub_term f(rename from_scan(S.word bs))]=V.k(P.Bit a)[V.word bs]);now rewrite IHbs]. Qed.
Lemma scan_words {A B:Set} xs(f:A->term V.label B):sub_term f(rename from_scan(@S.words A xs))=V.words xs.
Proof. induction xs;[reflexivity|change(V.sc S.Cons[sub_term f(rename from_scan(S.word a));sub_term f(rename from_scan(S.words xs))]=V.sc S.Cons[V.word a;V.words xs]);now rewrite scan_word,IHxs]. Qed.
Lemma scan_tape {A B:Set} xs(f:A->term V.label B):sub_term f(rename from_scan(@S.stream A xs))=V.tape xs.
Proof. induction xs as[|[b op p]xs IH];[reflexivity|change(V.sc(S.Cell b)[sub_term f(rename from_scan(S.word op));sub_term f(rename from_scan(S.word p));sub_term f(rename from_scan(S.stream xs))]=V.sc(S.Cell b)[V.word op;V.word p;V.tape xs]);now rewrite !scan_word,IH]. Qed.
Lemma scan_store {A B:Set} m(f:A->term V.label B):sub_term f(rename from_scan(@S.store A m))=store m.
Proof. induction m as[|v|l L r R];[reflexivity|change(V.k P.Tip[sub_term f(rename from_scan(S.word(P.id_of v)))]=V.k P.Tip[V.word(P.id_of v)]);now rewrite scan_word|change(V.k P.Branch[sub_term f(rename from_scan(S.store l));sub_term f(rename from_scan(S.store r))]=V.k P.Branch[store l;store r]);now rewrite L,R]. Qed.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Theorem bank {A:Set} f ts:2<=f->Forall(fixed f)ts->Forall classified ts->count ts<2^f->forall(o:term V.label A),
 exists m rs rr ids d,valid f m rs /\ Forall2(has rs)ts rr /\ Forall2(has rs)(flat_map preorder ts)ids /\
 W.path V.pos V.table(entry f(flat_map flatten ts)o)d d(located f ts m rr ids o) /\ d<=(34*f+44)*count ts+6.
Proof. intros F Fixed Kind Bound o.
 assert(Width:Forall(fun x:list bool=>2<=length x)(flat_map flatten ts))by(eapply Forall_impl;[|exact(@file_width f ts Fixed)];cbn;intros x H;lia).
 destruct(@V.B.number unit f _ Width 0 [] (var tt)ltac:(rewrite forest_size;exact Bound))as[d0[Num C0]].
 rewrite (reverse_forest f Kind),app_nil_r,forest_size in Num;rewrite forest_size in C0.
 set(o1:=V.c V.Launch[V.c V.Index[o]]).
 pose proof(@W.transferred _ _ _ _ V.K(fun _:unit=>o1)V.B.pos V.pos V.B.table V.table(fun _=>eq_refl)V.inherited _ _ _ _ Num)as Go.
 cbn[graft V.B.start V.B.walk V.B.finish V.B.c place rename sub_graph sub_term map]in Go;rewrite !ground_words,!V.ground,!ground_tape in Go.
 destruct(@intervals A f ts(V.c V.Index[o]))as[d1[Span C1]].
 destruct(@forest unit f ts Fixed 0 RadixRAMTrie.Empty [] [] [] [](var tt)ltac:(cbn;lia)(empty f)ltac:(intros z Z;contradiction))as
 (m & rs & rr & ids & d2 & Good & Ext & Fr & HR & HI & Steps & C2).
 rewrite !app_nil_r in Steps;set(hold:=V.c V.Hold[V.word(digits f 0);V.words(ends f 0 ts);V.ranges(offsets f 0 ts);o]).
 pose proof(@W.transferred _ _ _ _ from_scan(fun _:unit=>hold)S.pos V.pos S.table V.table(fun _=>eq_refl)scan_rows _ _ _ _ Steps)as Machine.
 cbn[graft RadixInternTree.run S.scan S.c place rename sub_graph sub_term map]in Machine;rewrite !scan_words,!scan_tape,!scan_store in Machine.
 exists m,rs,rr,ids,(d0+(1+(d1+(1+(d2+(1+1))))));split;[exact Good|];split;[exact HR|];split;[exact HI|];split.
 - eapply W.link;[exact Go|];step1;eapply W.link;[exact Span|];step1;eapply W.link;[exact Machine|];step1;fire.
 - unfold fee in C2;nia.
Qed.
Print Assumptions bank.
Lemma encoded_size f t:nodes(encode f t)=ClosedTarget.size t.
Proof. induction t;cbn;congruence. Qed.
Definition interval_at f(z:ClosedTarget.tree*nat):V.span:=(digits f(snd z),digits f(snd z+ClosedTarget.size(fst z))).
Lemma rooted_offsets f t:forall start,locations f start(encode f t)=map(interval_at f)(OccurrenceViews.roots t start).
Proof. induction t;intro p;try reflexivity.
 cbn [locations encode OccurrenceViews.roots map];rewrite map_app,IHt1,IHt2,encoded_size.
 f_equal;unfold interval_at;cbn [fst snd nodes ClosedTarget.size];now rewrite !encoded_size. Qed.
Definition sites start ts:=flat_map(fun z=>OccurrenceViews.roots(fst z)(snd z))(RadixCatalog.located start ts).
Lemma actual_offsets f ts:forall p,offsets f p(map(encode f)ts)=map(interval_at f)(sites p ts).
Proof. induction ts;intro p;[reflexivity|]. unfold sites at 1;cbn[map offsets RadixCatalog.located flat_map fst snd].
 rewrite map_app,rooted_offsets,encoded_size,IHts;reflexivity. Qed.
Lemma actual_ends f ts:forall p,ends f p(map(encode f)ts)=map(fun z=>digits f(snd z+ClosedTarget.size(fst z)))(RadixCatalog.located p ts).
Proof. induction ts;intro p;[reflexivity|];cbn[map ends RadixCatalog.located fst snd];rewrite encoded_size,IHts;reflexivity. Qed.
Lemma site_roots ts:forall p,map (@fst ClosedTarget.tree nat)(sites p ts)=flat_map roots ts.
Proof. induction ts;intro p;[reflexivity|]. unfold sites at 1;cbn[RadixCatalog.located flat_map fst snd];rewrite map_app,<-(source_roots a p),<-(IHts(p+ClosedTarget.size a));reflexivity. Qed.
Theorem source {A:Set} w ts:length(RadixInternBank.source ts)<2^(S(S w))->
 Forall(fun z=>token_word z<2^(S(S w)))(RadixInternBank.source ts)->forall(o:term V.label A),let f:=S(S w) in
 exists m rs rr ids d,valid f m rs /\ Forall2(has rs)(map(encode f)ts)rr /\
 Forall2(has rs)(map(fun z=>encode f(fst z))(sites 0 ts))ids /\
 (forall i j t p u s a b,nth_error(sites 0 ts)i=Some(t,p)->nth_error(sites 0 ts)j=Some(u,s)->
  nth_error ids i=Some a->nth_error ids j=Some b->(a=b <-> t=u)) /\
 W.path V.pos V.table(entry f(map(fun z=>digits f(token_word z))(RadixInternBank.source ts))o)d d
  (equation(V.c V.Located[store m;V.words rr;V.words ids;V.word(digits f 0);
   V.words(map(fun z=>digits f(snd z+ClosedTarget.size(fst z)))(RadixCatalog.located 0 ts));V.ranges(map(interval_at f)(sites 0 ts))])o) /\
 d<=(34*f+44)*length(RadixInternBank.source ts)+6.
Proof. intros Cap Safe o f.
 assert(F:Forall(fixed f)(map(encode f)ts))by(rewrite Forall_map;apply Forall_forall;intros;apply encoded_width).
 assert(C:Forall classified(map(encode f)ts))by(rewrite Forall_map;apply Forall_forall;intros;apply encoded_class).
 assert(L:count(map(encode f)ts)=length(RadixInternBank.source ts))by(rewrite <-forest_size,encoded_flat,length_map;reflexivity).
 destruct(@bank A f (map(encode f)ts)ltac:(unfold f;lia)F C ltac:(now rewrite L)o)as(m & rs & rr & ids & d & M & R & G & Run & B).
 assert(X:flat_map preorder(map(encode f)ts)=map(encode f)(flat_map roots ts)).
 { clear;induction ts;[reflexivity|cbn[flat_map map];rewrite preorder_encoded,map_app,IHts;reflexivity]. }
 rewrite X,<-(@site_roots ts 0),map_map in G;unfold located in Run;rewrite actual_offsets,actual_ends,encoded_flat in Run;rewrite L in B.
 exists m,rs,rr,ids,d;split;[exact M|];split;[exact R|];split;[exact G|];split;[|auto].
 intros i j t p u s a b H J I K;pose proof(@rows_by_index _ _ _ _ _ G i _ _ ltac:(now rewrite nth_error_map,H)I)as Ix;
 pose proof(@rows_by_index _ _ _ _ _ G j _ _ ltac:(now rewrite nth_error_map,J)K)as Jy.
 rewrite <-(unique M Ix Jy);apply encoding_exact;pose proof(source_fields ts Safe)as FS;rewrite <-(@site_roots ts 0)in FS;
 apply(proj1(Forall_forall _ _)FS);apply in_map_iff;[exists(t,p)|exists(u,s)];split;try reflexivity;eapply nth_error_In;eassumption.
Qed.
Print Assumptions source.
