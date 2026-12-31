From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactHandoffPorts RadixRAMTreeRecode RadixPortUnion.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module H:=RadixCompactHandoffPorts.
Section Run.
Context {T A:Set}(i:H.label->T)(pos:T->bool)(aux:T->nat)(table:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses(pol:forall x,pos(i x)=H.pos x)(hit:forall p n h,H.table p n=Some h->table(i p)(i n)=Some(place i h)).
Local Abbreviation run:=(RadixBackendWire.path pos table).
Local Abbreviation wire:=(term T A).
Definition s k(xs:list wire):=node(i(H.Existing k))xs.
Definition c k(xs:list wire):=node(i(H.Fresh k))xs.
Definition gc k:=i(H.gc k).
Hypotheses(collect:forall x,pos x=true->aux x<=10->table x(gc RadixPositiveErase.Erase)=Some(RadixPositiveErase.template gc(aux x)))
 (again:table(gc RadixPositiveErase.Done)(gc RadixPositiveErase.Pending)=Some(RadixPositiveErase.restart gc)).
Definition heap(xs:list wire):=fold_right Nat.add 0(map agents xs).
Definition clean(xs:list wire):=forallb(RadixPositiveErase.owned pos aux 10)xs=true.
Lemma drain xs o:clean xs->run(RadixPositiveErase.batch gc xs o)(2*heap xs)(2*heap xs)(RadixPositiveErase.ran gc o).
Proof. intro Good;destruct(@RadixPositiveErase.retire T gc pos aux table 10(fun k=>pol(H.GC k))collect again A xs o Good)as[d[Trace EQ]];assert(L:forall g n h,@RadixScatterNextLinearTrace.line T A pos table g n h->run g n n h)by(intros g n h P;induction P;[constructor|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;eassumption|assumption]]).
 unfold heap;rewrite <-EQ;apply L,Trace. Qed.
Ltac fire:=cbn [sub_graph sub_term rename map app load nth];apply RadixBackendWire.one,RadixBackendWire.firing;cbn [encounter s c RadixPositiveErase.ran RadixPositiveErase.opterm gc H.gc];
 rewrite !pol;cbn[H.pos RadixPositiveErase.polarity];erewrite hit by reflexivity;
 cbn [place sub_graph sub_term rename H.dispatch H.activate H.retire H.collect H.stack H.gates H.s H.c H.v H.gc
 RadixPositiveErase.batch RadixPositiveErase.queue RadixPositiveErase.ran RadixPositiveErase.opterm gc s c map seq fold_right app load nth];reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Definition stack o:=fold_right(fun g t=>s(H.Gate g)[t])o H.gates.
Lemma wake_bank bank ordinary pool origin slots o:run(RadixPositiveErase.ran gc(c H.Wake[bank;ordinary;pool;origin;slots;o]))1 1
 (equation bank(s H.Visit[c H.AfterMove[ordinary;pool;origin;slots;o]])).
Proof. unfold RadixPositiveErase.ran,RadixPositiveErase.opterm,gc,H.gc;fire. Qed.
Lemma ready_bank bank ordinary pool origin slots o:run(equation(s H.Returned[bank])(c H.AfterMove[ordinary;pool;origin;slots;o]))1 1
 (equation(s H.NativeReady[bank])(stack(s H.Enter[ordinary;pool;origin;slots;s H.JobNil[];s H.WordNil[];o]))).
Proof. fire. Qed.
Lemma publish jobs outer:run(RadixPositiveErase.ran gc(c H.Publish[jobs;outer]))1 1(equation(s H.Jobs[jobs])outer).
Proof. unfold RadixPositiveErase.ran,RadixPositiveErase.opterm,gc,H.gc;fire. Qed.
Section Live.
Variable recode:RadixRAMTreeRecode.label->T.
Hypotheses(rpol:forall x,pos(recode x)=RadixRAMTreeRecode.pos x)
 (rhit:forall p n z,RadixRAMTreeRecode.table p n=Some z->table(recode p)(recode n)=Some(place recode z))
 (visit:recode(RadixRAMTreeRecode.Control RadixRAMTreeRecode.Visit)=i(H.Existing H.Visit))
 (returned:recode(RadixRAMTreeRecode.Control RadixRAMTreeRecode.Returned)=i(H.Existing H.Returned)).
Definition bank side t:=@datum T (fun h=>recode(side h)) A(fun _=>node(recode(side NetWords.E))[])t.
Lemma literal side t(f:unit->wire):sub_term f(rename recode(@RadixRAMTreeRecode.physical unit side t))=bank side t.
Proof. unfold bank,RadixRAMTreeRecode.physical;induction t;cbn[datum sub_term rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma move w ws t(o:wire):let q:=length ws in let h:=Nat.log2_up q in
 Forall(fun x:list bool=>length x=w)ws->NetWords.regular h t->NetWords.words t=map NetBits.stream ws++repeat NetWords.Blank(2^h-q)->
 exists d,run(equation(bank RadixRAMTreeRecode.Input t)(s H.Visit[o]))d d(equation(s H.Returned[bank RadixRAMTreeRecode.Output t])o) /\ d<=25*(q+1)*(w+1).
Proof. intros q h W R E;destruct(@RadixRAMTreeRecode.serial_bank unit w ws t(var tt)W R E)as[d[P Bound]];
 pose proof(@RadixPortUnion.grafted _ _ unit A recode(fun _:unit=>o) RadixRAMTreeRecode.pos pos RadixRAMTreeRecode.table table rpol rhit _ _ _ _ P)as G.
 unfold graft,RadixRAMTreeRecode.visit,RadixRAMTreeRecode.got in G;cbn[place rename sub_graph sub_term map]in G;rewrite !literal,visit,returned in G;exists d;auto. Qed.
Theorem launch w ws t pt depth synth aliases sites archive count mark origin slots pool past front saved:
 let q:=length ws in let mem:=[pt;depth;archive;count;mark]in let o:=s H.Finish[past;front;saved]in
 let ordinary:=s H.Ordinary[synth;aliases;sites]in let h:=Nat.log2_up q in
 Forall(fun x:list bool=>length x=w)ws->NetWords.regular h t->NetWords.words t=map NetBits.stream ws++repeat NetWords.Blank(2^h-q)->clean mem->
 exists d,run(equation(s H.Ready[pt;depth;bank RadixRAMTreeRecode.Input t])
 (s H.Context[synth;aliases;sites;archive;count;s H.Continue[mark;origin;slots;pool;past;front;saved]]))d d
 (equation(s H.NativeReady[bank RadixRAMTreeRecode.Output t])(stack(s H.Enter[ordinary;pool;origin;slots;s H.JobNil[];s H.WordNil[];o])))
 /\ d<=25*(q+1)*(w+1)+2*heap mem+4.
Proof. intros q mem o ordinary h W R Content Safe;set(post:=c H.AfterMove[ordinary;pool;origin;slots;o]);set(wake:=c H.Wake[bank RadixRAMTreeRecode.Input t;ordinary;pool;origin;slots;o]).
 destruct(@move w ws t post W R Content)as[d[G D]];pose proof(@drain mem wake Safe)as Clean.
 exists(1+(1+(2*heap mem+(1+(d+1)))));split;[|lia]. step1;step1;eapply RadixBackendWire.link;[exact Clean|];eapply RadixBackendWire.link;[apply wake_bank|];eapply RadixBackendWire.link;[exact G|apply ready_bank]. Qed.
End Live.
Theorem finish jobs balanced raw sources heads synth aliases positions count pool origin slots env height marks payload past front saved:
 let ordinary:=s H.Ordinary[synth;aliases;positions]in let private_:=s H.Private[raw;sources;heads;ordinary;count;pool;origin;slots]in let carry:=s H.Carry[private_;env;height;marks;payload]in let outer:=s H.Finish[past;front;saved]in
 let mem:=[raw;sources;heads;count;pool;origin;slots;balanced;env;height;marks;payload;synth;aliases;positions]in clean mem->
 run(equation(s H.Emitted[jobs;balanced;carry])outer)(5+2*heap mem)(5+2*heap mem)(equation(s H.Jobs[jobs])outer).
Proof. intros ordinary private_ carry outer mem Safe;replace(5+2*heap mem)with(1+(1+(1+(1+(2*heap mem+1)))))by lia;unfold carry,private_,ordinary,outer;step1;step1;step1;step1;
 eapply RadixBackendWire.link;[apply(@drain mem _ Safe)|apply publish]. Qed.
End Run.
Print Assumptions launch.
Print Assumptions finish.
