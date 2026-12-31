From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector PRAMNames Intervals ClosedTarget RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixForestPorts.
From PTSrk.ExplicitPTS.research Require RadixBundleCatalog RadixBundleRun RadixClassGroups RadixGroupRelease RadixSpanBank RadixCatalog SparseViewNames.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation "'sortword' bs" := (rename Bundle(RadixBundleRun.word bs)) (at level 10).
Definition field {A:Set} f x:term label A:=sortword(digits f x).
Definition itemword {A:Set} bs:=rename Bundle(@RadixBundleRun.gword A bs).
Definition atlas {A:Set} f vs:=rename Bundle(@RadixBundleRun.atlas A f vs).
Definition directory {A:Set} f ds:=rename Bundle(@RadixBundleRun.directory A f ds).
Definition field_inputs t p f (ids:list(list bool)):=combine ids(map(RadixSpanBank.interval_at f)(OccurrenceViews.roots t p)).
Definition row_wire {A:Set} xs:=rename Bundle(rename RadixBundleHost.Groups(@RadixGroupCollect.stream A xs)).
Definition directory_contents f rr t p pin:=let e:=p+ClosedTarget.size t in
 (None,RadixBundleRun.measure pin p e [])::RadixBundleRun.lengths_ pin p e(RadixBundleCatalog.located f rr t p).
Definition block t p pin(bank:list nat)cap:=map(SparseViewNames.pad_view bank cap)(RadixCatalog.bundle pin(t,p)).
Definition frame {A:Set} p e rs tail:=@c A Owners[p;e;rs;tail].
Definition pushdir {A:Set} f p e es(ds:term label A):=c Dir[field f p;field f e;directory f es;ds].
Definition cast {A:Set}(o:term label A)(t:term RadixBundleHost.label unit):=sub_term(fun _:unit=>o)(rename Bundle t).
Lemma word_eq {A:Set}(o:term label A)xs:cast o(RadixBundleRun.word xs)=sortword xs.
Proof. induction xs;[reflexivity|change(data(RadixPorts.Digit a)[cast o(RadixBundleRun.word xs)]=data(RadixPorts.Digit a)[sortword xs]);now rewrite IHxs]. Qed.
Lemma group_eq {A:Set}(o:term label A)xs:cast o(RadixBundleRun.gword xs)=itemword xs.
Proof. induction xs;[reflexivity|change(b(RadixBundleHost.Groups(RadixGroupCollect.K(RadixMoveTrie.Bit a)))[cast o(RadixBundleRun.gword xs)]=
 b(RadixBundleHost.Groups(RadixGroupCollect.K(RadixMoveTrie.Bit a)))[itemword xs]);now rewrite IHxs]. Qed.
Lemma dir_eq {A:Set}(o:term label A)f xs:cast o(RadixBundleRun.directory f xs)=directory f xs.
Proof. induction xs as[|[tag n]xs IH];[reflexivity|].
 change(b(RadixBundleHost.C RadixBundleHost.Directory)[cast o(RadixBundleRun.key tag);cast o(RadixBundleRun.word(digits f n));cast o(RadixBundleRun.directory f xs)]=
 b(RadixBundleHost.C RadixBundleHost.Directory)[rename Bundle(RadixBundleRun.key tag);field f n;directory f xs]).
 rewrite word_eq,IH;destruct tag as[bs|];[change(cast o(RadixBundleRun.key(Some bs)))with(b(RadixBundleHost.C RadixBundleHost.Key)[cast o(RadixBundleRun.gword bs)]);rewrite group_eq|];reflexivity. Qed.
Lemma view_eq {A:Set}(o:term label A)f xs:cast o(RadixBundleRun.view f xs)=rename Bundle(@RadixBundleRun.view A f xs).
Proof. induction xs as[|[p e]xs IH];[reflexivity|];change(snoc(data RadixPorts.Single[cast o(RadixBundleRun.word(digits f p));cast o(RadixBundleRun.word(digits f e))])
 (cast o(RadixBundleRun.view f xs))=snoc(data RadixPorts.Single[field f p;field f e])(rename Bundle(RadixBundleRun.view f xs)));now rewrite !word_eq,IH. Qed.
Lemma atlas_eq {A:Set}(o:term label A)f xs:cast o(RadixBundleRun.atlas f xs)=atlas f xs.
Proof. induction xs;[reflexivity|change(snoc(cast o(RadixBundleRun.view f a))(cast o(RadixBundleRun.atlas f xs))=snoc(rename Bundle(RadixBundleRun.view f a))(atlas f xs));now rewrite view_eq,IHxs]. Qed.
Definition groupcast {A:Set}(o:term RadixBundleHost.label A)t:=sub_term(fun _:unit=>o)(rename RadixBundleHost.Groups t).
Lemma gcword {A:Set}(o:term RadixBundleHost.label A)bs:groupcast o(RadixGroupCollect.word bs)=RadixBundleRun.gword bs.
Proof. apply RadixBundleCatalog.ground_gword. Qed.
Lemma gcrows {A:Set}(o:term RadixBundleHost.label A)xs:groupcast o(RadixGroupCollect.stream xs)=rename RadixBundleHost.Groups(@RadixGroupCollect.stream A xs).
Proof. induction xs as[|[bs[p e]]xs IH];[reflexivity|];change(RadixBundleHost.g RadixGroupCollect.Row[groupcast o(RadixGroupCollect.word bs);
 RadixBundleHost.g RadixGroupCollect.Bounds[groupcast o(RadixGroupCollect.word p);groupcast o(RadixGroupCollect.word e)];groupcast o(RadixGroupCollect.stream xs)]=rename RadixBundleHost.Groups(@RadixGroupCollect.stream A((bs,(p,e))::xs)));
 rewrite !gcword,IH;reflexivity. Qed.
Lemma rows_eq {A:Set}(o:term label A)xs:cast o(rename RadixBundleHost.Groups(RadixGroupCollect.stream xs))=row_wire xs.
Proof. induction xs as[|[bs[p e]]xs IH];[reflexivity|];change(g RadixGroupCollect.Row[cast o(RadixBundleRun.gword bs);
 g RadixGroupCollect.Bounds[cast o(RadixBundleRun.gword p);cast o(RadixBundleRun.gword e)];cast o(rename RadixBundleHost.Groups(RadixGroupCollect.stream xs))]=row_wire((bs,(p,e))::xs));
 rewrite !group_eq,IH;reflexivity. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Lemma append {A:Set} f xs:forall ys(o:term label A),RadixBackendWire.path pos table(equation(atlas f xs)(c Append[atlas f ys;o]))(1+2*length xs)(1+2*length xs)
 (equation(c Joined[atlas f(xs++ys)])o).
Proof. induction xs;intros;[fire|];replace(1+2*length(a::xs))with(1+((1+2*length xs)+1))by(cbn;lia);step1;eapply RadixBackendWire.link;[apply IHxs|fire]. Qed.
Lemma charge d total len:d<=total+46->1+(d+(1+(1+(1+(1+(1+2*len+1))))))<=total+53+2*len. Proof. lia. Qed.
Theorem one {A:Set} f m rr t p pin bank cap ids suffix(tail ds o:term label A):
 RadixInternKeys.valid f m rr->Forall2(RadixClassGroups.aligned f rr)(OccurrenceViews.roots t p)ids->
 Forall(fun z=>token_word z<2^f)(prefix t)->p+ClosedTarget.size t<2^f->cap<2^f->ClosedTarget.size t<=cap->
 let xs:=field_inputs t p f ids in let e:=p+ClosedTarget.size t in let views:=block t p pin bank cap in
 exists d,RadixBackendWire.path pos table(walk(frame(field f p)(field f e)(row_wire(rev xs))tail)(field f pin)(field f(length bank))(field f 0)(field f cap)(atlas f suffix)ds o)d d
 (walk tail(field f pin)(field f(length bank))(field f 0)(field f cap)(atlas f(views++suffix))(pushdir f p e(directory_contents f rr t p pin)ds)o) /\
 d<=(44*f+83)*ClosedTarget.size t+17*f+53+2*length views.
Proof. intros Good Align Safe Bound Cap Sz xs e views;set(kont:=c After[tail;atlas f suffix;ds;o]).
 destruct(@RadixBundleCatalog.operand unit f m rr t p pin bank cap ids(var tt)Good Align Safe Bound Cap Sz)as[d[P C0]].
 pose proof(@RadixBackendWire.transferred _ _ _ _ Bundle(fun _:unit=>kont)RadixBundleHost.pos pos RadixBundleHost.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 change(RadixBundleCatalog.input f t p pin(length bank)cap ids(var tt))with
 (equation(groupcast(RadixBundleCatalog.callback f p e pin(length bank)cap(var tt))(RadixGroupCollect.stream(rev xs)))
 (RadixBundleHost.g RadixGroupCollect.Scan[node(RadixBundleHost.Groups(RadixGroupCollect.K RadixMoveTrie.Nil))[];RadixBundleHost.g RadixGroupCollect.Stop[];
 RadixBundleHost.g RadixGroupCollect.Output[RadixBundleHost.g RadixGroupCollect.Stop[];RadixBundleCatalog.callback f p e pin(length bank)cap(var tt)]]))in Run.
 rewrite gcrows in Run.
 lazymatch type of Run with RadixBackendWire.path _ _ ?initial _ _ ?final=>change (RadixBackendWire.path pos table
 (equation(cast kont(rename RadixBundleHost.Groups(RadixGroupCollect.stream(rev xs))))(g RadixGroupCollect.Scan[b(RadixBundleHost.Groups(RadixGroupCollect.K RadixMoveTrie.Nil))[];
  g RadixGroupCollect.Stop[];g RadixGroupCollect.Output[g RadixGroupCollect.Stop[];b(RadixBundleHost.C RadixBundleHost.Start)[
  header(cast kont(RadixBundleRun.word(digits f p)))(cast kont(RadixBundleRun.word(digits f e)))(cast kont(RadixBundleRun.word(digits f(length bank))))(cast kont(RadixBundleRun.word(digits f 0)));
  cast kont(RadixBundleRun.word(digits f pin));cast kont(RadixBundleRun.word(digits f cap));kont]]])) d d
 (equation(b(RadixBundleHost.C RadixBundleHost.Resolved)[cast kont(RadixBundleRun.atlas f views);cast kont(RadixBundleRun.directory f(directory_contents f rr t p pin));
 header(cast kont(RadixBundleRun.word(digits f p)))(cast kont(RadixBundleRun.word(digits f e)))(cast kont(RadixBundleRun.word(digits f(length bank))))(cast kont(RadixBundleRun.word(digits f 0)));
 cast kont(RadixBundleRun.word(digits f pin));cast kont(RadixBundleRun.word(digits f cap))])kont))in Run end.
 rewrite rows_eq,atlas_eq,dir_eq,!word_eq in Run.
 eexists;split.
 - step1;eapply RadixBackendWire.link;[exact Run|];step1;step1;step1;step1;eapply RadixBackendWire.link;[apply append|fire].
 - apply charge,C0. Qed.
Print Assumptions one.
