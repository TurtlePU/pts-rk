From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph ClosedTarget Intervals PRAMNames.
From PTSrk.ExplicitPTS.research Require Import RadixInternKeys.
From PTSrk.ExplicitPTS.research Require RadixInternPorts RadixInternScan RadixRAMTrie RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module S:=RadixInternScan.
Module P:=RadixInternPorts.
Module W:=RadixBackendWire.

Fixpoint nodes(t:syntax):nat:=match t with Atom _=>1|Binary _ l r=>1+nodes l+nodes r end.
Fixpoint preorder(t:syntax):list syntax:=t::match t with Atom _=>[]|Binary _ l r=>preorder l++preorder r end.
Fixpoint fixed f(t:syntax):Prop:=match t with Atom op=>length op=f|Binary op l r=>length op=f /\ fixed f l /\ fixed f r end.
Fixpoint tokens f p(t:syntax):list S.input:=match t with
 |Atom op=>[S.Token false op(digits f p)]
 |Binary op l r=>tokens f(S p+nodes l)r++tokens f(S p)l++[S.Token true op(digits f p)]end.
Definition frontier p(rs:list row):=forall r,In r rs->p<=number(name r).
Definition fee f:=22*f+23.
Lemma preserve_has a b t id:extends a b->has a t id->has b t id.
Proof. intros E[r[I H]];exists r;auto. Qed.
Lemma preserve_rows a b xs ys:extends a b->Forall2(has a)xs ys->Forall2(has b)xs ys.
Proof. intros E H;induction H;constructor;eauto using preserve_has. Qed.
Lemma id_length f t rs u i:valid f t rs->has rs u i->length i=f.
Proof. intros Good[r[I [T <-]]];exact(proj1(Forall_forall _ _)(rows_sized Good)_ I). Qed.
Lemma commit f p m rs t h:valid f m rs->describes f rs t h->p<2^f->frontier(S p)rs->
 let a:=digits f p in let n:=P.update h a m in let id:=P.assigned h a m in let rs':=kept h t a m rs in
 valid f n rs' /\ has rs' t id /\ length id=f /\ extends rs rs' /\ frontier p rs'.
Proof.
 intros M D Bound Fr a n id rs';assert(V:number a=p)by(apply digits_number,Bound).
 assert(Fresh:fresh a rs)by(intros r I E;specialize(Fr r I);rewrite E,V in Fr;lia).
 destruct(insert M D (digits_length f p) Fresh)as[Good [H [Ext Grow]]];fold a n id rs' in Good,H,Ext,Grow.
 split;[exact Good|];split;[exact H|];split;[eapply id_length;eassumption|];split;[exact Ext|].
 intros r I;destruct(Grow r I)as[Y|Y];[specialize(Fr r Y);lia|rewrite Y,V;lia].
Qed.
Definition run {A:Set} xs m stk acc(o:term S.label A):=S.scan(S.stream xs)(S.store m)(S.words stk)(S.words acc)o.
Theorem tree {A:Set} f t:fixed f t->forall p m rs xs stk acc(o:term S.label A),
 p+nodes t<=2^f->valid f m rs->frontier(p+nodes t)rs->
 exists m' rs' id ids d, valid f m' rs' /\ has rs' t id /\ extends rs rs' /\ frontier p rs' /\
 Forall2(has rs')(preorder t)ids /\
 W.path S.pos S.table(run(tokens f p t++xs)m stk acc o)d d(run xs m'(id::stk)(ids++acc)o) /\ d<=fee f*nodes t.
Proof.
 induction t as[op|op l L r R];intros Fixed p m rs xs stk acc o Bounds Good Fr.
 - change(length op=f)in Fixed;set(h:=S.key false op op op);set(a:=digits f p).
   assert(B:p<2^f)by(cbn[nodes]in Bounds;lia).
   assert(F:frontier(S p)rs)by(replace(S p)with(p+nodes(Atom op))by(cbn;lia);exact Fr).
   assert(D:describes f rs(Atom op)h)by(apply atom,Fixed).
   destruct(commit Good D B F)as[G [H [IL [E FF]]]];fold a in G,H,IL.
   destruct(@S.atom A op a xs m stk acc o ltac:(change(RadixRAMTrie.fits(length h)m);rewrite(sized D);exact(shaped Good)))as[d[Run C0]].
   fold h in C0,Run;exists(P.update h a m),(kept h(Atom op)a m rs),(P.assigned h a m),[P.assigned h a m],d.
   split;[exact G|];split;[exact H|];split;[exact E|];split;[exact FF|];split;[constructor;auto|].
   split;[exact Run|];rewrite(sized D),IL in C0;unfold a in C0;rewrite digits_length,Fixed in C0;unfold fee,width in *;cbn[nodes];lia.
 - destruct Fixed as[Op [FL FR]];set(mid:=S p+nodes l);set(a:=digits f p);set(last:=S.Token true op a::xs).
   assert(High:mid+nodes r=p+nodes(Binary op l r))by(unfold mid;cbn[nodes];lia).
   destruct(R FR mid m rs (tokens f(S p)l++last)stk acc o ltac:(lia) Good ltac:(rewrite High;exact Fr))
    as(mr & sr & ir & idsR & dr & Gr & HR & ER & FrR & AllR & RunR & CR).
   destruct(L FL (S p) mr sr last (ir::stk)(idsR++acc)o ltac:(cbn[nodes]in Bounds;lia) Gr FrR)
    as(ml & sl & il & idsL & dl & Gl & HL & EL & FrL & AllL & RunL & CL).
   assert(HR':has sl r ir)by(eapply preserve_has;eassumption).
   assert(Li:length il=f)by(eapply id_length;eassumption).
   assert(Ri:length ir=f)by(eapply id_length;[exact Gl|exact HR']).
   set(h:=S.key true op il ir);assert(D:describes f sl(Binary op l r)h)by(eapply binary;eassumption).
   assert(B:p<2^f)by(cbn[nodes]in Bounds;lia).
   destruct(commit Gl D B FrL)as[G[H[IL[E FF]]]];fold a in G,H,IL,E,FF.
   destruct(@S.binary A op a xs ml il ir stk (idsL++idsR++acc)o ltac:(change(RadixRAMTrie.fits(length h)ml);rewrite(sized D);exact(shaped Gl)))as[db[RunB CB]];fold h in CB,RunB.
   exists(P.update h a ml),(kept h(Binary op l r)a ml sl),(P.assigned h a ml),
    (P.assigned h a ml::idsL++idsR),(dr+(dl+db)).
   split;[exact G|];split;[exact H|];split;[intros z Z;apply E,EL,ER,Z|];split;[exact FF|];split.
   + constructor;[exact H|];apply Forall2_app;[eapply preserve_rows;eassumption|].
     apply (preserve_rows E),(preserve_rows EL),AllR.
   + split.
     * change(W.path S.pos S.table(run((tokens f mid r++tokens f(S p)l++[S.Token true op a])++xs)m stk acc o) (dr+(dl+db)) (dr+(dl+db))
       (run xs (P.update h a ml)(P.assigned h a ml::stk)((P.assigned h a ml::idsL++idsR)++acc)o)).
       rewrite <-!app_assoc;cbn [List.app];eapply W.link;[exact RunR|];eapply W.link;[exact RunL|rewrite <-app_assoc;exact RunB].
     * rewrite(sized D),IL,Li,Op in CB;unfold a in CB;rewrite digits_length in CB.
       cbn[nodes];rewrite !Nat.mul_add_distr_l;unfold fee,width in *;lia.
Qed.
Print Assumptions tree.
