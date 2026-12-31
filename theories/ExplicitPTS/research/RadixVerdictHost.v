From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixReplyTraversal RadixOpenPorts
 RadixScatterNextOpen RadixVerdict RadixVerdictPorts RadixScatter RadixScatterPair.
From PTSrk.ExplicitPTS.research Require RadixGatherPairPorts RadixGatherPairHost RadixLevelHost RadixLevelStep
 RadixOccurrenceGroups RadixScatterNextInputs RadixScatterPairPorts RadixReplyRows RadixGatherPorts RadixLookup.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation sym:=RadixLevelHost.symbol.
Local Abbreviation pos:=RadixLevelHost.positive.
Local Abbreviation rules:=RadixLevelHost.table.
Local Abbreviation placev:=RadixLevelHost.verdict.
Local Abbreviation cmd:=RadixLevelHost.Verdict.
Local Abbreviation sort:=RadixLevelHost.sort.
Local Abbreviation record:=RadixScatterPairPorts.record.
Local Abbreviation pdata:=RadixScatterPairPorts.pair_data.
Local Abbreviation width_ok:=RadixScatterPairPorts.width_ok.
Local Abbreviation indexed:=RadixScatterPairPorts.indexed.
Definition obj {A:Set} x:term sym A:=material(RadixOpenPorts.lit placev x).
Definition answer {A:Set} b(o:term sym A):=equation(node(cmd(Answer b))[])o.
Definition start {A:Set} t(o:term sym A):=equation(obj(bank t))(node(cmd Begin)[o]).
Lemma enabled q:snd(advance act q)=1.
Proof. destruct q as [t|[e|l r]|e|e|e|e|e|c [|[a b]xs]|c a b xs|c];reflexivity. Qed.
Lemma check {A:Set} t n(o:term sym A):Forall(row_width n)(seq_of t)->
 exists d w,RAMPortTrace.path pos rules(start t o)d w(answer(all t)o) /\ d<=4*height t+2*n+9 /\ w+4<=(2*n+13)*leaves t.
Proof. intro W;destruct(execute t W)as [d [w [Run T]]];exists d,w;split;[|exact T].
 exact(@installed_active _ _ placev RadixVerdictPorts.positive pos RadixVerdictPorts.table rules
 RadixLevelHost.verdict_positive RadixLevelHost.verdict_hit _ _ _ look op result first second act join enabled (@entered)
 ltac:(intros ? [] [];reflexivity) ltac:(intros ? [] [] [];reflexivity) A _ _ _ _ o Run). Qed.
Lemma word_sort {A:Set} bs:@obj A(word bs)=rename sort(RadixPorts.bits bs).
Proof. induction bs;unfold obj in *;cbn [word RadixPorts.bits RadixOpenPorts.lit material rename map];rewrite ?IHbs;reflexivity. Qed.
Lemma bank_sort {A:Set} t:@obj A(bank t)=rename sort(RadixPorts.tree(expand(rmap words t))).
Proof. induction t as [e|l L r R];[|unfold obj in *;cbn [bank br expand rmap RadixPorts.tree RadixPorts.fork_term RadixOpenPorts.lit material rename map];now rewrite L,R].
 destruct e as [a b bits];pose proof(@word_sort A)as E;unfold obj in E|-*.
 cbn [bank words br row expand rmap idle RadixPorts.tree RadixPorts.fork_term RadixOpenPorts.lit material rename map fst snd].
 rewrite !E;reflexivity. Qed.
Definition continuation {A:Set}(lens:rope comparison)(o:term sym A):=node(cmd Connect)[obj(bank lens);o].
Lemma connect {A:Set} names lens(o:term sym A):
 RAMPortGraph.round pos rules(equation(obj(bank names))(continuation lens o))1(start(Fork names lens)o).
Proof. destruct names;apply firing;reflexivity. Qed.
Definition check_record (e:record):=encode (fst(pdata e))(snd(pdata e)).
Lemma recover f e:width_ok f e->words(check_record e)=pdata e /\ row_width f(check_record e).
Proof. destruct e as [[[a x][b y]]s];intros [X Y];change (length x=f) in X;change(length y=f) in Y;split.
 - change(words(encode(a::x)(b::y))=(a::x,b::y));apply words_encode;congruence.
 - unfold row_width,check_record,encode,pdata,RadixScatterPairPorts.data;cbn [hd tl fst snd fields];rewrite length_combine,X,Y,Nat.min_id;lia.
Qed.
Lemma shaped f t:Forall(width_ok f)(seq_of t)->rmap words(rmap check_record t)=rmap pdata t.
Proof. induction t as [e|l L r R];intro W;[cbn;f_equal;apply(recover(Forall_inv W))|].
 apply Forall_app in W as [X Y];cbn;f_equal;auto. Qed.
Lemma every_map {A B:Type}(f:A->B)(p:B->bool)(xs:list A):forallb p(map f xs)=forallb(fun x=>p(f x))xs.
Proof. induction xs;cbn [map forallb];congruence. Qed.
Definition check_rounds h f H L:=1+Datatypes.S h*(3*(H+Datatypes.S h)+4)+1+(4*Datatypes.S(Nat.max h L)+2*f+9).
Definition check_work h f k j:=1+Datatypes.S h*(10*k+3)+1+(2*f+13)*(k+j).
Theorem home_verdict {A:Set} h f input (rs:list record) lens (o:term sym A):
 0<length rs<=2^h -> Forall(width_ok f)rs ->Forall(row_width f)(seq_of lens)->
 Permutation(opt_contents input)(addressed(Datatypes.S h)0(children(map pdata rs))) ->
 exists d w,RAMPortTrace.path pos rules(scatter_start sort(Datatypes.S h)input(continuation lens o))d w
 (answer(forallb(fun e=>equal(check_record e))rs && all lens)o) /\
 d<=check_rounds h f(opt_height input)(height lens) /\ w<=check_work h f(length rs)(leaves lens).
Proof.
 intros Cap Width Lens P;pose proof(@consecutive_siblings h input (map pdata rs) ltac:(rewrite length_map;lia) P)as Shape.
 rewrite RadixScatterPairPorts.parent_rows in Shape. pose proof (@RadixScatterNextInputs.indexed_packing _ h rs (proj2 Cap))as Pack.
 pose proof (@RadixOccurrenceGroups.pack_rows_contents _ h rs (proj2 Cap))as Contents.
 pose proof (@RadixOccurrenceGroups.pack_rows_height _ h rs)as H;rewrite <-Pack in Contents,H.
 destruct(indexed h rs)as [u|]eqn:U.
 2:{ cbn [opt_contents]in Contents;subst rs;cbn in Cap;lia. }
 cbn [opt_contents opt_height]in Contents,H;cbn [option_map]in Shape;rewrite <-Contents in Width.
 set(t:=rmap check_record u). assert(W:Forall(row_width f)(seq_of t)).
 { unfold t;rewrite mapped_contents,Forall_map;eapply Forall_impl;[|exact Width];intros e E;apply(recover E). }
 assert(F:Forall(row_width f)(seq_of(Fork t lens)))by(apply Forall_app;auto).
 destruct(@check A (Fork t lens) f o F)as [e [k [Reduce [D Wk]]]].
 destruct (@scatter_run sym sort pos rules ltac:(apply RadixDensePorts.sort_polar) RadixLevelHost.sort_table A (Datatypes.S h)input(continuation lens o))as [a [b [Sort [At [_ Bt]]]]].
 rewrite Shape in Sort;unfold scatter_end,RadixPorts.bucket,RadixPorts.root in Sort;cbn [option_map RadixPorts.get_tree]in Sort.
 assert(Eq:forallb(fun e=>equal(check_record e))rs=all t).
 { unfold t;rewrite RadixVerdict.all_rows,mapped_contents,Contents,every_map;reflexivity. }
 rewrite Eq;exists(a+(1+e)),(b+(1+k));split.
 - eapply link;[exact Sort|]. rewrite <-(@shaped f u Width),<-bank_sort;fold t;eapply RAMPortTrace.step;[apply connect|exact Reduce].
 - destruct(mapped_shape check_record u)as [K HT];fold t in K,HT;assert(N:leaves u=length rs)by(rewrite <-seq_length,Contents;reflexivity).
   pose proof (@addressed_count (Datatypes.S h)input(children(map pdata rs))P)as C;rewrite RadixScatterPairPorts.child_length,length_map in C.
   unfold check_rounds,check_work;cbn [height leaves]in D,Wk;rewrite HT in D;rewrite K,N in Wk;rewrite C in Bt.
   assert (M:Nat.max (height u)(height lens)<=Nat.max h(height lens))by (apply Nat.max_le_compat_r,H).
   replace(5*(2*length rs)+3)with(10*length rs+3)in Bt by lia;split;lia.
Qed.
Print Assumptions home_verdict.
Definition time aw cw f h ht lens_h:=
 let kw:=Datatypes.S aw in let G:=ht+kw in let p:=Datatypes.S cw+f in
 1+kw*(3*G+4)+(6*G+9+p*(6*G+7))+check_rounds h f G lens_h.
Definition work aw cw f h k n j:=
 let kw:=Datatypes.S aw in let p:=Datatypes.S cw+f in 1+kw*(5*k+3)+(12*k+p*(10*k)+3)+check_work h f n j.
Definition numeric aw f cmp val xs (rs:list RadixGatherPairPorts.requests):=
 forallb(fun r=>equal(check_record(RadixGatherPairPorts.make_record aw f cmp val xs r)))rs.
Theorem gather {A:Set} aw cw f h cmp home val t (rs:list RadixGatherPairPorts.requests) lens(o:term sym A):
 let xs:=seq_of t in
 Forall(RadixReplyRows.size_ok cw f cmp val)xs ->0<length rs<=2^h ->
 filter RadixLookup.ask xs=RadixGatherPairPorts.requested rs ->
 map home(filter RadixLookup.ask xs)=map(digits(Datatypes.S h))(seq 0(length(filter RadixLookup.ask xs))) ->
 Forall(row_width f)(seq_of lens)->
 exists d w,RAMPortTrace.path pos rules
 (RadixGatherPairHost.start RadixLevelHost.gather aw cw f(Datatypes.S h)cmp home val t(continuation lens o))d w
 (answer(numeric aw f cmp val xs rs && all lens)o) /\ d<=time aw cw f h(height t)(height lens) /\
 w<=work aw cw f h(leaves t)(length rs)(leaves lens).
Proof.
 intros xs Sizes C Q Homes W;set(os:=map(RadixGatherPairPorts.make_record aw f cmp val xs)rs).
 assert(N:length os=length rs)by(apply length_map).
 assert(G:Forall(width_ok f)os).
 { unfold os;rewrite Forall_map;apply Forall_forall;intros [[a b]s] M;split;apply (@RadixGatherPairPorts.child_width aw cw f cmp val xs _ Sizes). }
 destruct(@RadixGatherPairHost.prefix sym RadixLevelHost.gather pos rules RadixLevelHost.gather_positive RadixLevelHost.gather_table
 A aw cw f (Datatypes.S h) cmp home val t(continuation lens o)Sizes Homes)as [z [d [v [P [Perm [Ht [D B]]]]]]].
 assert(E:children(map pdata os)=RadixGatherPorts.values aw f cmp val xs) by(unfold os,RadixGatherPorts.values;rewrite RadixGatherPairPorts.children_records,Q;reflexivity).
 change (Permutation(opt_contents z)(addressed(Datatypes.S h)0(RadixGatherPorts.values aw f cmp val xs)))in Perm;rewrite <-E in Perm.
 destruct(@home_verdict A h f z os lens o ltac:(lia) G W Perm)as [e [k [Path [T J]]]].
 assert(V:forallb(fun e=>equal(check_record e))os=numeric aw f cmp val xs rs).
 { unfold os,numeric;rewrite every_map;reflexivity. }
 rewrite V in Path;exists(d+e),(v+k);split;[eapply link;eassumption|].
 rewrite N in J;unfold time,work;split;apply Nat.add_le_mono;try assumption.
 unfold check_rounds in T|-*;eapply Nat.le_trans;[exact T|];repeat apply Nat.add_le_mono_r;
 apply Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.mul_le_mono_l,Nat.add_le_mono_r,Ht.
Qed.
Print Assumptions gather.
