From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortInjection RAMPortGraft RAMPortFusion.
From PTSrk.ExplicitPTS.research Require Import RadixBundleHost.
From PTSrk.ExplicitPTS.research Require RadixGroupRelease RadixBackendWire SparseViewNames.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module W:=RadixBackendWire.
Definition gword {A:Set} bs:=rename Groups(@G.word A bs).
Definition word {A:Set} bs:=rename Pieces(@P.word A bs).
Definition field {A:Set} f x:term label A:=word(digits f x).
Definition header {A:Set} f start limit pad:=@cons_ A(field f start)(cons_(field f limit)(cons_(field f pad)(field f 0))).
Definition view {A:Set} f xs:=rename Pieces(@P.view A f xs).
Definition args f(xs:list(nat*nat)):=map(fun z=>(digits f(fst z),digits f(snd z)))xs.
Definition hits {A:Set} f hs:=rename Groups(@G.hits A(args f hs)).
Definition key {A:Set}(opt:option(list bool)):term label A:=match opt with None=>c NoKey[]|Some bs=>c Key[gword bs]end.
Definition group:=(list bool*list(nat*nat))%type.
Definition encode_group f(g:group):=(fst g,args f(snd g)).
Definition groups {A:Set} f(gs:list group):=rename Groups(@RadixGroupRelease.entries A(map(encode_group f)gs)).
Fixpoint atlas {A:Set} f vs:term label A:=match vs with []=>nil|v::tl=>cons_(view f v)(atlas f tl)end.
Fixpoint directory {A:Set} f(xs:list(option(list bool)*nat)):term label A:=match xs with []=>g G.Stop[]|(k,n)::tl=>c Directory[key k;field f n;directory f tl]end.
Definition cost := fun (f:nat)(hs:list(nat*nat))=>(12*f+23)*length hs+17*f+40.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma translate {A:Set} bs(o:term label A):W.path pos table(equation(gword bs)(c Word1[o]))(1+2*length bs)(1+2*length bs)(equation(c Word[word bs])o).
Proof. revert o;induction bs as[|a bs IH];intro o;[fire|].
 replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn;lia);step1;eapply W.link;[apply IH|fire]. Qed.
Lemma convert {A:Set} f hs(o:term label A):W.path pos table(equation(hits f hs)(c Read[o]))(1+(4*f+7)*length hs)(1+(4*f+7)*length hs)(equation(c List_[view f hs])o).
Proof. revert o;induction hs as[|[a b]hs IH];intro o;[rewrite Nat.mul_0_r;fire|].
 set(t:=1+2*f);replace(1+(4*f+7)*length((a,b)::hs))with(1+(1+(t+(1+(t+(1+((1+(4*f+7)*length hs)+1)))))))by(unfold t;cbn[length];nia).
 step1;step1;eapply W.link;[pose proof(@translate A(digits f a)(c First[gword(digits f b);hits f hs;o]))as P;rewrite digits_length in P;exact P|].
 step1;eapply W.link;[pose proof(@translate A(digits f b)(c Second[field f a;hits f hs;o]))as P;rewrite digits_length in P;exact P|].
 step1;eapply W.link;[apply(IH(c Rest[field f a;field f b;o]))|fire]. Qed.
Definition copies {A:Set}(x:term label A)d:=forall o,W.path pos table(equation x(c Clone[o]))d d(equation(c Twins[x;x])o).
Lemma duplicate_word {A:Set} bs:copies(@word A bs)(1+2*length bs).
Proof. induction bs as[|b bs IH];intro o;[fire|].
 replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn;lia);step1;eapply W.link;[apply IH|fire]. Qed.
Lemma duplicate_branch {A:Set}(x y:term label A)dx dy:copies x dx->copies y dy->copies(cons_ x y)(1+(dx+(1+(dy+(1+1))))).
Proof. intros X Y o;step1;eapply W.link;[apply X|];step1;eapply W.link;[apply Y|];step1;fire. Qed.
Lemma duplicate_header {A:Set} f i e pad:copies(@header A f i e pad)(8*f+16).
Proof. unfold header;pose proof(fun x=>@duplicate_word A(digits f x))as D;assert(H:forall x,copies(@field A f x)(1+2*f))by(intro x;specialize(D x);now rewrite digits_length in D).
 pose proof(duplicate_branch(H i)(duplicate_branch(H e)(duplicate_branch(H pad)(H 0))))as Cl.
 replace(8*f+16)with(1+(1+2*f+(1+((1+(1+2*f+(1+((1+(1+2*f+(1+(1+2*f+(1+1)))))+(1+1)))))+(1+1)))))by lia;exact Cl. Qed.
Lemma ground_word {A B:Set}(s:A->term label B)bs:sub_term s(rename Pieces(@P.word A bs))=word bs.
Proof. induction bs;[reflexivity|change(data(R.Digit a)[sub_term s(rename Pieces(P.word bs))]=data(R.Digit a)[word bs]);now rewrite IHbs]. Qed.
Lemma ground_view {A B:Set}(s:A->term label B)f xs:sub_term s(rename Pieces(@P.view A f xs))=view f xs.
Proof. induction xs as[|[a b]xs IH];[reflexivity|].
 change(cons_(pair(sub_term s(rename Pieces(P.word(digits f a))))(sub_term s(rename Pieces(P.word(digits f b)))))(sub_term s(rename Pieces(P.view f xs)))=cons_(pair(field f a)(field f b))(view f xs)).
 now rewrite !ground_word,IH. Qed.
Definition material pin start limit pad cap hs:=P.pad pad cap(P.gaps pin start limit hs).
Definition measure pin start limit hs:=SparseViewNames.extent(P.gaps pin start limit hs).
Lemma native_view {A:Set} f hs start limit pin pad cap(o:term label A):P.ordered start limit hs->limit<2^f->cap<2^f->limit-start<=cap->
 exists d,W.path pos table(equation(view f hs)(p P.Walk[field f start;field f 0;field f limit;field f pin;field f pad;field f cap;nil;o]))d d
 (equation(p P.Output[view f(material pin start limit pad cap hs);field f pin;field f cap;field f(measure pin start limit hs)])o) /\ d<=(8*f+12)*length hs+9*f+14.
Proof. intros Order Lim Cap Span;destruct(@P.padded_view unit f hs start limit pin pad cap(var tt)Order Lim Cap Span)as[d[Path B]];exists d;split;[|exact B].
 pose proof(@W.transferred _ _ _ _ Pieces(fun _:unit=>o)P.pos pos P.table table(fun _=>eq_refl)pieces_table _ _ _ _ Path)as G.
 unfold P.ctl,P.walk,P.output,P.field in G;cbn[graft place P.c rename sub_graph sub_term map]in G;now rewrite !ground_view,!ground_word in G. Qed.
Definition next {A:Set} f gs start limit pad pin cap(o:term label A):=run(groups f gs)(header f start limit pad)(field f pin)(field f cap)o.
Definition prepend {A:Set} f x k n(o:term label A):=c Prepend[view f x;key k;field f n;o].
Lemma one_view {A:Set} f hs start limit pin pad cap tag tail(o:term label A):P.ordered start limit hs->limit<2^f->cap<2^f->limit-start<=cap->exists d,
 W.path pos table(calc(view f hs)(header f start limit pad)(key tag)(groups f tail)(field f pin)(field f cap)o)d d
 (next f tail start limit pad pin cap(prepend f(material pin start limit pad cap hs)tag(measure pin start limit hs)o)) /\ d<=(8*f+12)*length hs+17*f+35.
Proof. intros Order Lim Cap Span;set(h:=header f start limit pad).
 destruct(@native_view A f hs start limit pin pad cap(c After[h;key tag;groups f tail;o])Order Lim Cap Span)as[e[Q D]].
 eexists;split;[eapply W.link;[apply duplicate_header|];step1;step1;step1;step1;eapply W.link;[exact Q|fire]|lia].
Qed.
Definition views pin start limit pad cap(gs:list group):=map(fun g=>material pin start limit pad cap(snd g))gs.
Definition lengths_ pin start limit(gs:list group):=map(fun g=>(Some(fst g),measure pin start limit(snd g)))gs.
Definition fee f(gs:list group):=fold_right Nat.add 0(map(fun z=>cost f(snd z))gs).
Lemma traverse {A:Set} f pin start limit pad cap gs:Forall(fun z:group=>P.ordered start limit(snd z))gs->
 limit<2^f->cap<2^f->limit-start<=cap->forall(o:term label A),exists d,W.path pos table(next f gs start limit pad pin cap o)d d
 (returned(atlas f(views pin start limit pad cap gs))(directory f(lengths_ pin start limit gs))(header f start limit pad)(field f pin)(field f cap)o) /\ d<=fee f gs+1.
Proof. intros All Lim Cap Span;induction All as[|[k hs]gs O All IH];intro o;[exists 1;split;[fire|cbn;lia]|].
 set(v:=material pin start limit pad cap hs);set(n:=measure pin start limit hs).
 destruct(IH(prepend f v(Some k)n o))as[d[P0 D]];destruct(@one_view A f hs start limit pin pad cap(Some k)gs o O Lim Cap Span)as[e[Q E]].
 eexists;split.
 - step1;eapply W.link;[apply convert|];step1;eapply W.link;[exact Q|];eapply W.link;[exact P0|fire].
 - clear -D E;cbn[snd];change(fee f((k,hs)::gs))with(cost f hs+fee f gs);unfold cost;set(n:=length hs)in *;set(t:=fee f gs)in *;clearbody t n;nia.
Qed.
Definition begin_ {A:Set} f gs start limit pin pad cap(o:term label A):=equation(g G.Collected[groups f gs])(c Start[header f start limit pad;field f pin;field f cap;o]).
Definition finish {A:Set} f gs start limit pin pad cap(o:term label A):=
 returned(atlas f(material pin start limit pad cap []::views pin start limit pad cap gs))
 (directory f((None,measure pin start limit [])::lengths_ pin start limit gs))(header f start limit pad)(field f pin)(field f cap)o.
Theorem bundle {A:Set} f gs start limit pin pad cap(o:term label A):Forall(fun z:group=>P.ordered start limit(snd z))gs->
 start<=limit->limit<2^f->cap<2^f->limit-start<=cap->exists d,W.path pos table(begin_ f gs start limit pin pad cap o)d d
 (finish f gs start limit pin pad cap o) /\ d<=fee f gs+17*f+40.
Proof. intros Ordered Good Lim Cap Rate;set(v:=material pin start limit pad cap []);set(len:=measure pin start limit []).
 destruct(@one_view A f [] start limit pin pad cap None gs o Good Lim Cap Rate)as[d[P0 D]].
 destruct(@traverse A f pin start limit pad cap gs Ordered Lim Cap Rate(prepend f v None len o))as[e[Q E]].
 eexists;split;[step1;step1;eapply W.link;[exact P0|];eapply W.link;[exact Q|fire]|cbn[length]in D;lia].
Qed.
Definition mass(gs:list group):=fold_right Nat.add 0(map(fun z=>length(snd z))gs).
Theorem total f gs:fee f gs=(12*f+23)*mass gs+(17*f+40)*length gs.
Proof. induction gs as[|[k hs]gs IH];[cbn;lia|];change(cost f hs+fee f gs=(12*f+23)*(length hs+mass gs)+(17*f+40)*S(length gs)).
 rewrite IH;unfold cost;nia. Qed.
Print Assumptions bundle.
Print Assumptions total.
