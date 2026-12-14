From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixSliceRows.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition bits:=list bool.
Record site:=Site { id:bits; start:nat; last:nat; token:bits }.
Definition occurrence:=(bits*(nat*nat))%type.
Record owner:=Owner { base:nat; limit:nat; occurrences:list occurrence }.
Record state:=State { bound:nat; current:option owner; completed:list owner; text:list bits }.
Definition entry a z:occurrence:=(id z,(start z-a,last z-a)).
Definition next a z s:=match M.region(start z)a(bound s)with
 |M.Prefix=>Some s
 |M.Inside=>match current s with None=>None|Some h=>Some(State(bound s)(Some(Owner(base h)(limit h)(entry a z::occurrences h)))(completed s)(token z::text s))end
 |M.Owner=>let done:=match current s with None=>completed s|Some h=>h::completed s end in
 Some(State(last z)(Some(Owner(start z-a)(last z-a)[entry a z]))done(token z::text s))end.
Fixpoint advance a xs s:=match xs with []=>Some s|z::tl=>match next a z s with Some u=>advance a tl u|None=>None end end.
Definition word {U:Set} bs:=rename K(@M.word U bs).
Definition relative {U:Set} bs:=rename K(@M.relative U bs).
Definition field {U:Set} f x:term label U:=word(digits f x).
Definition local {U:Set} f x:term label U:=relative(digits f x).
Fixpoint bytes {U:Set} bs:term label U:=match bs with []=>c TokenEnd[]|b::tl=>c(TokenBit b)[bytes tl]end.
Fixpoint ids {U:Set} xs:term label U:=match xs with []=>c Nil[]|bs::tl=>c IDs[word bs;ids tl]end.
Fixpoint spans {U:Set} f(xs:list(nat*nat)):term label U:=match xs with []=>c Nil[]|(p,e)::tl=>c Ranges[field f p;field f e;spans f tl]end.
Fixpoint words {U:Set} xs:term label U:=match xs with []=>c TokenNil[]|bs::tl=>c Tokens[bytes bs;words tl]end.
Fixpoint rows {U:Set} f(xs:list occurrence):term label U:=match xs with []=>c EndRows[]|(bs,(p,e))::tl=>row(relative bs)(local f p)(local f e)(rows f tl)end.
Definition open_ {U:Set} f(h:option owner):term label U:=match h with None=>c Empty[]|Some g=>c Open[local f(base g);local f(limit g);rows f(occurrences g)]end.
Fixpoint owners {U:Set} f(gs:list owner):term label U:=match gs with []=>c Empty[]|g::tl=>c Owners[local f(base g);local f(limit g);rows f(occurrences g);owners f tl]end.
Definition coords z:=(start z,last z).
Definition run {U:Set} f a zs s(o:term label U):=walk(ids(map id zs))(spans f(map coords zs))(words(map token zs))(field f a)(field f(bound s))(open_ f(current s))(owners f(completed s))(words(text s))o.
Definition out {U:Set} f a s(o:term label U):=equation(c Finished[words(rev(text s));open_ f(current s);owners f(completed s);field f a;field f(bound s)])o.
Definition valid f z:=start z<=last z /\ last z<2^f /\ length(id z)=f /\ length(token z)=f.
Lemma ground {U V:Set} bs(s:U->term label V):sub_term s(rename K(@M.word U bs))=word bs.
Proof. induction bs;[reflexivity|change(k(M.Bit a)[sub_term s(rename K(M.word bs))]=k(M.Bit a)[word bs]);now rewrite IHbs]. Qed.
Lemma ground_relative {U V:Set} bs(s:U->term label V):sub_term s(rename K(@M.relative U bs))=relative bs.
Proof. induction bs;[reflexivity|change(k(M.LocalBit a)[sub_term s(rename K(M.relative bs))]=k(M.LocalBit a)[relative bs]);now rewrite IHbs]. Qed.
Definition classification {U:Set} f a p e k0(o:term label U):=let m:=M.region p a k0 in equation(k(M.C(M.Result m))
 (M.select_ m(field f e)(field f a)(field f k0)(local f(p-a))(local f(e-a))))o.
Lemma classify {U:Set} f p e a k0(o:term label U):p<=e->e<2^f->a<2^f->k0<2^f->W.path pos table
 (equation(field f p)(k(M.C(M.Read false false true))[field f e;field f a;field f k0;o]))(5*f+4)(5*f+4)(classification f a p e k0 o).
Proof. intros PE E A0 B;pose proof(@M.site unit f p e a k0(var tt)PE E A0 B)as P.
 pose proof(@W.transferred _ _ _ _ K(fun _:unit=>o)M.pos pos M.table table(fun _=>eq_refl)inherited _ _ _ _ P)as G.
 unfold classification;destruct(M.region p a k0);cbn[graft M.c M.input M.answer M.select_ place rename sub_graph sub_term map]in G;rewrite !ground,?ground_relative in G;exact G. Qed.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma drop {U:Set} bs(o:term label U):W.path pos table(equation(word bs)(c Drop[o]))(S(length bs))(S(length bs))(equation(c Done[])o).
Proof. induction bs;[fire|];eapply W.step with(v:=1)(n:=S(length bs))(w:=S(length bs));[apply W.firing;reflexivity|exact IHbs]. Qed.
Lemma trim {U:Set} bs(o:term label U):W.path pos table(equation(bytes bs)(c Trim[o]))(S(length bs))(S(length bs))(equation(c Done[])o).
Proof. induction bs;[fire|];eapply W.step with(v:=1)(n:=S(length bs))(w:=S(length bs));[apply W.firing;reflexivity|exact IHbs]. Qed.
Lemma convert {U:Set} bs(o:term label U):W.path pos table(equation(word bs)(c Translate[o]))(1+2*length bs)(1+2*length bs)(equation(c ID[relative bs])o).
Proof. revert o;induction bs as[|b bs IH];intro o;[fire|].
 replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn;lia);step1;eapply W.link;[apply IH|fire]. Qed.
Lemma step {U:Set} f a z zs s u(o:term label U):valid f z->a<2^f->bound s<2^f->next a z s=Some u->
 exists d,W.path pos table(run f a(z::zs)s o)d d(run f a zs u o) /\ d<=7*f+14.
Proof. destruct z as[id0 p e tok],s as[k0 cur gs acc];intros[PE[E[Id Tok]]] A0 Bound Next.
 cbn[start last id token]in PE,E,Id,Tok;cbn[bound]in Bound.
 set(cont:=c Receive[word id0;ids(map id zs);spans f(map coords zs);bytes tok;words(map token zs);open_ f cur;owners f gs;words acc;o]).
 pose proof(@classify U f p e a k0 cont PE E A0 Bound)as Q;unfold classification in Q;unfold next in Next;cbn[start last bound current completed text token]in Next;
 destruct(M.region p a k0)eqn:Kind.
 - injection Next as <-;eexists;split.
   + step1;step1;step1;eapply W.link;[exact Q|];step1;eapply W.link;[apply drop|];step1;eapply W.link;[apply trim|fire].
   + cbn[id token];lia.
 - destruct cur as[g|];try discriminate;injection Next as <-;eexists;split.
   + step1;step1;step1;eapply W.link;[exact Q|];step1;eapply W.link;[apply convert|];step1;fire.
   + cbn[id];lia.
 - destruct cur as[g|];injection Next as <-;eexists;split.
   all:try(step1;step1;step1;eapply W.link;[exact Q|];step1;eapply W.link;[apply convert|];step1;fire).
   all:cbn[id];lia.
Qed.
Lemma preserved f a z s u:valid f z->bound s<2^f->next a z s=Some u->bound u<2^f /\ length(text u)<=S(length(text s)).
Proof. intros[_[B _]]Bound;unfold next;destruct(M.region(start z)a(bound s)),(current s);try discriminate;intro E;injection E as <-;cbn[bound text length];lia. Qed.
Lemma reverse {U:Set} xs:forall acc(o:term label U),W.path pos table(equation(words xs)(c Unreverse[words acc;o]))(S(length xs))(S(length xs))
 (equation(c List_[words(rev xs++acc)])o).
Proof. induction xs;intros;[fire|];cbn[rev];rewrite <-app_assoc;cbn[List.app];eapply W.step with(v:=1)(n:=S(length xs))(w:=S(length xs));[apply W.firing;reflexivity|exact(IHxs(a::acc)o)]. Qed.
Theorem execute {U:Set} f a xs:Forall(valid f)xs->a<2^f->forall s u(o:term label U),bound s<2^f->advance a xs s=Some u->
 exists d,W.path pos table(run f a xs s o)d d(out f a u o) /\ d<=(7*f+15)*length xs+length(text s)+5.
Proof. induction 1 as[|z xs Z All IH];intros A0 s u o Bound Run.
 - injection Run as <-;pose proof(@reverse U(text s)[](c Emit[field f a;field f(bound s);open_ f(current s);owners f(completed s);o]))as R;
   rewrite app_nil_r in R;eexists;split;[step1;step1;step1;eapply W.link;[exact R|fire]|cbn[length];rewrite Nat.mul_0_r;change(1+(1+(1+(S(length(text s))+1)))<=0+length(text s)+5);lia].
 - cbn[advance]in Run;destruct(next a z s)as[v|]eqn:N;try discriminate;destruct(@preserved f a z s v Z Bound N)as[B L].
   destruct(@step U f a z xs s v o Z A0 Bound N)as[d[P D]];destruct(IH A0 v u o B Run)as[e[Q E]].
   exists(d+e);split;[eapply W.link;[exact P|exact Q]|clear -D E L;cbn[length];nia].
Qed.
Print Assumptions execute.
