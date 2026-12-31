From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixMoveTrie RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module T:=RadixMoveTrie.
Module W:=RadixBackendWire.
Definition bits:=list bool.
Definition interval:=(bits*bits)%type.
Definition record:=(bits*interval)%type.
Definition dictionary:=T.trie(list interval).
Definition accumulate(z:record)(db:dictionary*list bits):dictionary*list bits:=
 let '(t,keys):=db in let '(k,x):=z in match T.read k t with
 |None=>(T.write k[x]t,k::keys)|Some hits=>(T.write k(x::hits)t,keys)end.
Definition collect(rows:list record):=fold_right accumulate(T.Empty,[])rows.
Definition eqs:=list_eq_dec Bool.bool_dec.
Definition matches k rows:=map (@snd bits interval)(filter(fun z:record=>if eqs k(fst z)then true else false)rows).
Definition maybe {A}(xs:list A):=match xs with []=>None|_=>Some xs end.
Lemma bounds f rows:Forall(fun z:record=>length(fst z)=f)rows->T.fits f(fst(collect rows)).
Proof. induction 1;[apply T.empty|];unfold collect in *;cbn [fold_right];fold(collect l)in *;destruct x as[k x],(collect l)as[t ks];cbn[fst]in *;subst f.
 unfold accumulate;destruct(T.read k t);cbn [fst];apply T.shape_write,IHForall. Qed.
Lemma lookup f rows:Forall(fun z:record=>length(fst z)=f)rows->forall k,length k=f->
 T.read k(fst(collect rows))=maybe(matches k rows).
Proof. induction 1 as [|[a hit] rows U All IH];intros k K;[apply T.read_empty|].
 cbn[fst]in U;change(T.read k(fst(accumulate(a,hit)(collect rows)))=maybe(matches k((a,hit)::rows))).
 pose proof(bounds All)as Shape. specialize(IH k K);pose proof(IH)as Old.
 destruct(collect rows)as[t ks]eqn:C;cbn[fst]in *;unfold accumulate.
 assert(Shape':T.fits(length a)t)by now rewrite U.
 assert(Same:length k=length a)by congruence.
 assert(Step:matches k((a,hit)::rows)=(if eqs k a then hit::matches k rows else matches k rows)).
 { unfold matches;cbn[filter fst];destruct(eqs k a);reflexivity. }
 rewrite Step;destruct(eqs k a)as[<-|Ne].
 - destruct(T.read k t)as[hs|]eqn:R;cbn[fst];rewrite T.read_write by assumption;
   destruct(list_eq_dec Bool.bool_dec k k)as[_|Bad];try contradiction;
   destruct(matches k rows);cbn[maybe]in *;congruence.
 - destruct(T.read a t);cbn[fst];rewrite T.read_write by assumption;
   destruct(list_eq_dec Bool.bool_dec a k);congruence.
Qed.
Lemma no_hits k rows:matches k rows=[] <-> ~In k(map (@fst bits interval)rows).
Proof. induction rows as [|[a hit]rows IH];[cbn;tauto|].
 unfold matches at 1;cbn [map filter fst];destruct(eqs k a)as[->|N].
 - split;[discriminate|intros F;exfalso;apply F;now left].
 - change(matches k rows=[] <-> ~(a=k \/ In k(map fst rows)));rewrite IH;intuition congruence.
Qed.
Theorem order f rows:Forall(fun z:record=>length(fst z)=f)rows->snd(collect rows)=nodup eqs(map(@fst bits interval)rows).
Proof. induction 1 as [|[a h] rs L Width IH];[reflexivity|]. cbn[fst]in L;
 change (snd(accumulate(a,h)(collect rs))=nodup eqs(a::map fst rs)).
 pose proof(lookup Width a L)as Read;destruct(collect rs)as[t keys];cbn [fst snd]in Read,IH;unfold accumulate;rewrite Read.
 cbn [nodup];destruct(in_dec eqs a(map(@fst bits interval)rs))as[I|N];destruct(matches a rs)as[|x xs]eqn:M;cbn[maybe snd];
 try now rewrite IH.
 - exfalso;exact(proj1(no_hits a rs)M I).
 - exfalso;pose proof(proj2(no_hits a rs)N);congruence. Qed.
Inductive cmd:Set:=Stop|Row|Bounds|Key|Scan|Copy|Restore(b:bool)|Twins|Save|Receive|Drop|Done|PutBack|Continue|Groups
 |Drain|Visit|Release|Resume|Entry|EraseStore|EraseEmpty|NextBranch|Output|Collected.
Inductive label:Set:=K(s:T.label)|C(c:cmd).
Definition pos k:=match k with K s=>T.pos s|C Stop|C Row|C Bounds|C Key|C Twins|C Done|C Groups|C Entry|C Collected=>true|_=>false end.
Definition aux k:=match k with K s=>T.aux s|C Stop|C Done=>0|C Row|C Scan|C Continue=>3|C Bounds|C Key|C Twins|C Groups=>2
 |C Visit|C Release=>4|C Drain|C Entry|C Resume=>3|C NextBranch|C Output=>2
 |C Save|C Receive=>5|C PutBack=>6|_=>1 end.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition k {A:Set} s(xs:list(term label A)):=node(K s)xs.
Definition v:=@var label nat.
Definition scan {A:Set}(xs t keys o:term label A):=equation xs(c Scan[t;keys;o]).
Definition back {A:Set}(ctx hit rest xs keys o:term label A):=equation ctx(k T.Put[k T.Leaf[c Key[hit;rest]];c Continue[xs;keys;o]]).
Definition table(p n:label):option(graph label nat):=match p,n with
 |K s,K z=>option_map(place K)(T.table s z)
 |C Stop,C Scan=>Some(equation(c Groups[v 0;v 1])(v 2))
 |C Row,C Scan=>Some(equation(v 0)(c Copy[c Save[v 1;v 2;v 3;v 4;v 5]]))
 |K T.End,C Copy=>Some(equation(c Twins[k T.End[];k T.End[]])(v 0))
 |K(T.Bit b),C Copy=>Some(equation(v 0)(c Copy[c(Restore b)[v 1]]))
 |C Twins,C(Restore b)=>Some(equation(c Twins[k(T.Bit b)[v 0];k(T.Bit b)[v 1]])(v 2))
 |C Twins,C Save=>Some(equation(v 4)(k T.Seek[v 0;k T.Root[];c Receive[v 1;v 2;v 3;v 5;v 6]]))
 |K(T.Found false),C Receive=>Some(back(v 0)(v 2)(c Stop[])(v 3)(c Key[v 1;v 4])(v 5))
 |K(T.Found true),C Receive=>Some(equation(v 2)(c Drop[c PutBack[v 1;v 3;v 0;v 4;v 5;v 6]]))
 |K(T.Bit _),C Drop=>Some(equation(v 0)(c Drop[v 1]))
 |K T.End,C Drop=>Some(equation(c Done[])(v 0))
 |C Done,C PutBack=>Some(back(v 0)(v 1)(v 2)(v 3)(v 4)(v 5))
 |K T.Returned,C Continue=>Some(scan(v 1)(v 0)(v 2)(v 3))
 |C Groups,C Output=>Some(equation(v 1)(c Drain[v 0;v 2;v 3]))
 |C Key,C Drain=>Some(equation(v 0)(c Copy[c Visit[v 1;v 2;v 3;v 4]]))
 |C Twins,C Visit=>Some(equation(v 3)(k T.Seek[v 0;k T.Root[];c Release[v 1;v 2;v 4;v 5]]))
 |K(T.Found true),C Release=>Some(equation(v 1)(k T.Put[k T.Leaf[c Stop[]];c Resume[v 3;c Entry[v 2;v 0;v 4];v 5]]))
 |K T.Returned,C Resume=>Some(equation(v 1)(c Drain[v 0;v 2;v 3]))
 |C Stop,C Drain=>Some(equation(v 0)(c EraseStore[c NextBranch[v 1;v 2]]))
 |K T.Nil,C EraseStore=>Some(equation(c Done[])(v 0))
 |K T.Leaf,C EraseStore=>Some(equation(v 0)(c EraseEmpty[v 1]))
 |C Stop,C EraseEmpty=>Some(equation(c Done[])(v 0))
 |K T.Branch,C EraseStore=>Some(equation(v 0)(c EraseStore[c Output[v 1;v 2]]))
 |C Done,C Output=>Some(equation(v 0)(c EraseStore[v 1]))
 |C Done,C NextBranch=>Some(equation(c Collected[v 0])(v 1))
 |_,_=>None end.
Lemma inherited p n:table(K p)(K n)=option_map(place K)(T.table p n).
Proof. destruct p;try destruct hit;reflexivity. Qed.
Definition checked p n:=match p,n with K _,K _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?7)end end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];try reflexivity;destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 7.
Proof. intros[p|p][n|n]g E.
 - rewrite inherited in E;destruct(T.table p n)as[z|]eqn:R;try discriminate;injection E as <-;
   destruct(@embedded _ _ K T.pos pos T.aux aux T.table 5 p n z (fun _=>eq_refl)(fun _=>eq_refl)T.signature R)as[L[R0[G[B[A M]]]]];repeat split;auto;lia.
 - pose proof(all_rows(K p)(C n))as X.
   cbn[checked]in X;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in X;destruct X as[[[[[L N] V] B] A] Z];repeat split;auto using conservation,internal_ok.
 - destruct p;discriminate.
 - pose proof(all_rows(C p)(C n))as X;cbn[checked]in X;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in X;
   destruct X as[[[[[L N] V] B] A] Z];repeat split;auto using conservation,internal_ok.
Qed.
Definition word {A:Set} bs:=rename K(@T.word A bs).
Definition hit {A:Set}(x:interval):term label A:=c Bounds[word(fst x);word(snd x)].
Fixpoint hits {A:Set}(xs:list interval):term label A:=match xs with []=>c Stop[]|z::zs=>c Key[hit z;hits zs]end.
Fixpoint keys {A:Set}(xs:list bits):term label A:=match xs with []=>c Stop[]|z::zs=>c Key[word z;keys zs]end.
Fixpoint stream {A:Set}(xs:list record):term label A:=match xs with []=>c Stop[]|(a,x)::zs=>c Row[word a;hit x;stream zs]end.
Section Traces.
Context {A:Set}.
Definition plug(t:term T.label(term label A)):=sub_term (fun x=>x)(rename K t).
Definition payload(xs:list interval):term T.label(term label A):=var(hits xs).
Definition store t:=plug(T.store payload t).
Definition stack u:=plug(T.stack payload u).
Lemma plug_word a:plug(T.word a)=word a.
Proof. induction a as[|b a IH];[reflexivity|];change(k(T.Bit b)[plug(T.word a)]=k(T.Bit b)[word a]);now rewrite IH. Qed.
Definition seek a t o:=equation(store t)(k T.Seek[word a;stack T.Top;o]).
Definition returned a t x o:=equation(k T.Returned[store(T.write a x t)])o.
Definition filling u xs o:=equation(stack u)(k T.Put[k T.Leaf[hits xs];o]).
Definition notice b u o:=match b with Some xs=>equation(k(T.Found true)[hits xs;stack u])o|None=>equation(k(T.Found false)[stack u])o end.
Lemma opening a t o:T.fits(length a)t->W.path pos table(seek a t o)(2*length a+2)(2*length a+2)
 (notice(T.read a t)(snd(T.open_ a t T.Top))o).
Proof. intro Fit;pose proof(@T.opening _ _ payload a t T.Top(var o)Fit)as P.
 pose proof(@W.transferred _ _ _ _ K(fun x:term label A=>x)T.pos pos T.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 unfold seek;rewrite <-(@T.get _ a t T.Top Fit);destruct(T.open_ a t T.Top)as[[old|]u];
 cbn[graft T.go T.found place rename sub_graph sub_term map]in Run;change(sub_term (fun x:term label A=>x)(rename K(T.word a)))with(plug(T.word a))in Run;rewrite plug_word in Run;exact Run.
Qed.
Lemma restoring a t xs o:W.path pos table(filling(snd(T.open_ a t T.Top))xs o)
 (S(length a))(S(length a))(returned a t xs o).
Proof. set(u:=snd(T.open_ a t T.Top));pose proof(@T.closing _ _ payload u(T.Tip xs)(var o))as P.
 pose proof(@W.transferred _ _ _ _ K(fun x:term label A=>x)T.pos pos T.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 assert(Depth:T.depth u=length a)by(unfold u;rewrite T.opened;cbn;lia).
 assert(Back:T.close u(T.Tip xs)=T.write a xs t)by(unfold u;rewrite T.put;reflexivity).
 rewrite Depth,Back in Run;exact Run.
Qed.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac first_step:=eapply W.link;[fire|].
Lemma duplicate a(o:term label A):W.path pos table(equation(word a)(c Copy[o]))(1+2*length a)(1+2*length a)
 (equation(c Twins[word a;word a])o).
Proof. revert o;induction a as[|b a IH];intro o;[fire|].
 replace(1+2*length(b::a))with(1+((1+2*length a)+1))by(cbn;lia).
 first_step;eapply W.link;[apply IH|fire]. Qed.
Lemma erase a(o:term label A):W.path pos table(equation(word a)(c Drop[o]))(S(length a))(S(length a))(equation(c Done[])o).
Proof. induction a as[|b a IH];[fire|];eapply W.step with(v:=1)(n:=S(length a))(w:=S(length a));[apply W.firing;reflexivity|exact IH]. Qed.
Definition state (rs:list record)(db:dictionary*list bits)o:=scan(stream rs)(store(fst db))(keys(snd db))o.
Lemma insert_row a x t ks tail o: T.fits(length a)t->exists d,
 W.path pos table(state((a,x)::tail)(t,ks)o)d d(state tail(accumulate(a,x)(t,ks))o) /\ d<=6*length a+11.
Proof. intro Fit;set(u:=snd(T.open_ a t T.Top)).
 set(cont:=c Receive[word a;hit x;stream tail;keys ks;o]).
 pose proof(@opening a t cont Fit)as P;fold u in P.
 unfold accumulate;destruct(T.read a t)as[old|]eqn:R.
 - eexists;split.
   + first_step;eapply W.link;[apply duplicate|];first_step;eapply W.link;[exact P|].
     first_step;eapply W.link;[apply erase|];first_step;eapply W.link;[apply (restoring a t (x::old))|fire].
   + lia.
 - eexists;split.
   + first_step;eapply W.link;[apply duplicate|];first_step;eapply W.link;[exact P|].
     first_step;eapply W.link;[apply (restoring a t [x])|fire].
   + lia.
Qed.
Theorem run f rs:Forall(fun z:record=>length(fst z)=f)rs->forall tail o,exists d,
 W.path pos table(state(rev rs++tail)(T.Empty,[])o)d d(state tail(collect rs)o) /\ d<=(6*f+11)*length rs.
Proof. induction 1 as[|[a x] rs L Width IH];intros tail o.
 - exists 0;split;[constructor|lia].
 - destruct(IH((a,x)::tail)o)as[d[P C0]].
   pose proof(bounds Width)as Fit;destruct(collect rs)as[t ks]eqn:Db;cbn[fst]in Fit,L.
   destruct(@insert_row a x t ks tail o ltac:(now rewrite L))as[e[Q D]].
   exists(d+e);split.
   + cbn[rev];rewrite <-app_assoc;cbn[List.app];eapply W.link;[exact P|].
     change(W.path pos table(state((a,x)::tail)(t,ks)o)e e(state tail(accumulate(a,x)(collect rs))o));now rewrite Db.
   + cbn[length];nia.
Qed.
Theorem batch f rs o:Forall(fun z:record=>length(fst z)=f)rs->exists d,
 W.path pos table(state(rev rs)(T.Empty,[])o)d d(equation(c Groups[store(fst(collect rs));keys(snd(collect rs))])o) /\ d<=(6*f+11)*length rs+1.
Proof. intro All;destruct(run All [] o)as[d[P B]];rewrite app_nil_r in P;exists(d+1);split;[eapply W.link;[exact P|fire]|lia]. Qed.
End Traces.
Print Assumptions batch.
Print Assumptions lookup.
Print Assumptions order.
Print Assumptions signature.
