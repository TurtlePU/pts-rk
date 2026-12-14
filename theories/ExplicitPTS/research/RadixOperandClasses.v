From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals ClosedTarget RAMPortGraph RAMPortAlgebra RAMPortInjection RAMPortGraft RAMPortFusion CompactRecords.
From PTSrk.ExplicitPTS.research Require Import RadixOperandClassHost.
From PTSrk.ExplicitPTS.research Require RadixOperandTokenFlow RadixInternBank RadixInternTree RadixInternKeys RadixCatalog RadixOperands AdaptiveMarker.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module F:=RadixOperandTokenFlow.
Module B:=RadixInternBank.
Definition src {A:Set} bs:=rename Input(@F.bytes A bs).
Definition dst {A:Set} bs:=rename Names(@N.word A bs).
Definition old {A:Set} w ts:=rename Input(@F.word_bank A w ts).
Definition target {A:Set} xs:=rename Names(@N.words A xs).
Definition field w t:=digits(S(S w))(token_word t).
Lemma in_nil {A:Set} w:@old A w []=node(Input(name Nil))[].
Proof. reflexivity. Qed.
Lemma in_cons {A:Set} w t ts:@old A w(t::ts)=node(Input(name Cons))[src(field w t);old w ts].
Proof. reflexivity. Qed.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma translate {A:Set} bs(o:term label A):W.path pos table(equation(src bs)(j Translate[o]))(1+2*length bs)(1+2*length bs)(equation(j Word[dst bs])o).
Proof. revert o;induction bs as [|b bs IH];intro o;[fire|].
 replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn;lia).
 step1;eapply W.link;[apply IH|fire]. Qed.
Lemma zero {A:Set} bs(o:term label A):W.path pos table(equation(src bs)(j Zero[o]))(1+2*length bs)(1+2*length bs)
 (equation(j Pair[dst bs;dst(repeat false(length bs))])o).
Proof. revert o;induction bs as [|b bs IH];intro o;[fire|].
 replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn;lia).
 step1;eapply W.link;[apply IH|fire]. Qed.
Lemma read {A:Set} w ts(o:term label A):let f:=S(S w)in
 W.path pos table(equation(old w ts)(j Read[o]))(1+(2*f+4)*length ts)(1+(2*f+4)*length ts)
 (equation(j List_[target(map(field w)ts)])o).
Proof. intro f;revert o;induction ts as [|t ts IH];intro o.
 - rewrite Nat.mul_0_r;fire.
 - replace(1+(2*f+4)*length(t::ts))with(1+((1+2*length(field w t))+(1+((1+(2*f+4)*length ts)+1))))by(unfold field,f;rewrite digits_length;cbn[length];lia).
   rewrite in_cons;step1;eapply W.link;[apply (@translate A (field w t)(j Splice[old w ts;o]))|];step1;eapply W.link;[apply(IH(j ConsBack[dst(field w t);o]))|fire].
Qed.
Definition hold {A:Set} m(pt h bank o:term H.label A):=j(Saved m)[rename Input pt;rename Input h;rename Input bank;rename Input o].
Definition at_archive {A:Set} w m ts(pt h bank o:term H.label A):=
 equation(old w ts)(rename Input(F.archive m pt h bank o)).
Definition launch {A:Set} w ts(o:term label A):=equation(target(map(field w)ts))
 (node(Names(N.C N.Walk))[dst(digits(S(S w))0);sc S.Nil[];o]).
Lemma zeros f:repeat false f=digits f 0. Proof. induction f;[reflexivity|cbn [repeat digits];now rewrite IHf]. Qed.
Lemma handoff {A:Set} w m t ts(pt h bank o:term H.label A):let f:=S(S w)in
 W.path pos table(at_archive w m(t::ts)pt h bank o)(1+((1+2*f)+(1+((1+(2*f+4)*length ts)+1))))
 (1+((1+2*f)+(1+((1+(2*f+4)*length ts)+1))))(launch w(t::ts)(hold m pt h bank o)).
Proof. intro f;assert(L:length(field w t)=f)by apply digits_length.
 replace(1+2*f)with(1+2*length(field w t))by lia;unfold at_archive;rewrite in_cons;step1;eapply W.link;[apply (@zero A (field w t)(j First[old w ts;hold m pt h bank o]))|].
 rewrite L,zeros;step1;eapply W.link;[apply read|fire]. Qed.
Lemma sub_src {A D:Set}(f:A->term label D)bs:sub_term f(rename Input(@F.bytes A bs))=src bs.
Proof. induction bs;[reflexivity|change(node(Input(name(Bit a)))[sub_term f(rename Input(F.bytes bs))]=node(Input(name(Bit a)))[src bs]);now rewrite IHbs]. Qed.
Lemma sub_old {A D:Set}(f:A->term label D)w ts:sub_term f(rename Input(@F.word_bank A w ts))=old w ts.
Proof. induction ts;[reflexivity|change(node(Input(name Cons))[sub_term f(rename Input(F.bytes(field w a)));sub_term f(rename Input(F.word_bank w ts))]=
 node(Input(name Cons))[src(field w a);old w ts]);now rewrite sub_src,IHts]. Qed.
Lemma sub_dst {A D:Set}(f:A->term label D)bs:sub_term f(rename Names(@N.word A bs))=dst bs.
Proof. induction bs;[reflexivity|change(k(P.Bit a)[sub_term f(rename Names(N.word bs))]=k(P.Bit a)[dst bs]);now rewrite IHbs]. Qed.
Lemma sub_target {A D:Set}(f:A->term label D)xs:sub_term f(rename Names(@N.words A xs))=target xs.
Proof. induction xs;[reflexivity|change(sc S.Cons[sub_term f(rename Names(N.word a));sub_term f(rename Names(N.words xs))]=sc S.Cons[dst a;target xs]);now rewrite sub_dst,IHxs]. Qed.
Definition store {A:Set} m:=rename Names(@B.store A m).
Lemma store_ground {A D:Set}(f:A->term label D)m:sub_term f(rename Names(@B.store A m))=store m.
Proof. induction m as[|v|l L r R];[reflexivity| |].
 - change(k P.Tip[sub_term f(rename Names(N.word(P.id_of v)))]=k P.Tip[dst(P.id_of v)]);now rewrite sub_dst.
 - change(k P.Branch[sub_term f(rename Names(B.store l));sub_term f(rename Names(B.store r))]=k P.Branch[store l;store r]);now rewrite L,R.
Qed.
Definition exit_ {A:Set} m rr ids(o:term label A):=equation(sc S.Bank[store m;target rr;target ids])o.
Definition forest lib:=RadixOperands.file_operands lib++[AdaptiveMarker.marker].
Lemma bank_text lib:B.source(forest lib)=RadixCatalog.catalog_text(RadixOperands.file_operands lib).
Proof. unfold B.source,forest,RadixCatalog.catalog_text;rewrite flat_map_app;cbn[flat_map];now rewrite app_nil_r. Qed.
Lemma nonempty lib:RadixCatalog.catalog_text(RadixOperands.file_operands lib)<>[].
Proof. unfold RadixCatalog.catalog_text;intro X;apply app_eq_nil in X;destruct X;discriminate. Qed.
Lemma place_trace {X A:Set}(i:X->label)(a:X->bool)(t:X->X->option(graph@{Set Set Set Set} X nat)):
 (forall s,pos(i s)=a s)->(forall p n g,t p n=Some g->table(i p)(i n)=Some(place i g))->
 forall (g u:graph X A) d b,W.path a t g d b u->W.path pos table(place i g)d b(place i u).
Proof. intros Z Rows g u d b Path;pose proof(@transfer _ _ _ i (@var label A) a t Z Rows _ _ _ _ Path)as G.
 unfold graft in G;now rewrite !RAMPortAlgebra.graph_id in G. Qed.
Theorem classes {A:Set} mode pt lib(h bank o:term H.label A) srcw w:
 RadixBackendSyntax.represents pt(CompactRecords.library_node lib)->RadixBackendSyntax.width_ok srcw pt->srcw<=w->
 CompactRecords.nodes(CompactRecords.library_node lib)<2^w->
 let ts:=forest lib in let text:=B.source ts in let f:=S(S w) in
 length text<2^f->Forall(fun z=>token_word z<2^f)text->
 exists m rs rr ids d,RadixInternKeys.valid f m rs /\
 Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
 Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)(flat_map B.roots ts))ids /\
 (forall i j x y a b,nth_error(flat_map B.roots ts)i=Some x->nth_error(flat_map B.roots ts)j=Some y->
  nth_error ids i=Some a->nth_error ids j=Some b->(a=b <->x=y)) /\
 W.path pos table(place Input(F.entry mode pt h bank o w))d d
 (exit_ m rr ids(hold mode(rename F.syntax pt)h bank o)) /\
 d<=5*agents pt+(9*w+17)*CompactRecords.nodes(CompactRecords.library_node lib)+3*w+10+
      (28*f+36)*length text+3*f+12.
Proof.
 intros Rep Width Wide Space ts text f Len Fit.
 destruct(@F.catalog_words A mode pt lib h bank o srcw w Rep Width Wide Space)as[d[Path D]].
 pose proof(@place_trace _ A Input H.pos H.table (fun _=>eq_refl)input_hit _ _ _ _ Path)as Front.
 set(kont:=hold mode(rename F.syntax pt)h bank o).
 destruct(@B.source_names unit w ts Len Fit(var tt))as(m & rs & rr & ids & e & Good & Roots & All & Eq & End & E).
 pose proof(@W.transferred _ _ _ _ Names(fun _:unit=>kont)N.pos pos N.table table(fun _=>eq_refl)names_table _ _ _ _ End)as NamesPath.
 change(W.path pos table
   (equation(sub_term(fun _:unit=>kont)(rename Names(N.words(map(field w)text))))
    (node(Names(N.C N.Walk))[sub_term(fun _:unit=>kont)(rename Names(N.word(digits f 0)));sc S.Nil[];kont]))
   e e(equation(sc S.Bank[sub_term(fun _:unit=>kont)(rename Names(B.store m));
   sub_term(fun _:unit=>kont)(rename Names(N.words rr));sub_term(fun _:unit=>kont)(rename Names(N.words ids))])kont))in NamesPath.
 rewrite !sub_target,sub_dst,store_ground in NamesPath;fold (launch w text kont) (exit_ m rr ids kont) in NamesPath.
 assert(T:text=RadixCatalog.catalog_text(RadixOperands.file_operands lib))by apply bank_text.
 change(W.path pos table(place Input(F.entry mode pt h bank o w))d d(at_archive w mode(RadixCatalog.catalog_text(RadixOperands.file_operands lib))(rename F.syntax pt)h bank o))in Front.
 rewrite <-T in Front;assert(Non:text<>[])by(rewrite T;apply nonempty).
 change(e<=(26*f+30)*length text+f+4)in E.
 destruct text as[|a rest]eqn:Parts;[contradiction|].
 pose proof(@handoff A w mode a rest(rename F.syntax pt)h bank o)as Handoff;fold f kont in Handoff.
 eexists m,rs,rr,ids,_;split;[exact Good|];split;[exact Roots|];split;[exact All|];split;[exact Eq|];split.
 - eapply W.link;[exact Front|];eapply W.link;[exact Handoff|exact NamesPath].
 - cbn [length]in E|-*;rewrite !Nat.mul_succ_r in E|-*;rewrite !Nat.mul_add_distr_r in E|-*;lia.
Qed.
Print Assumptions classes.
