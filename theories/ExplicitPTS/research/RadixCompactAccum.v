From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixFileDemands RadixCompactListRules RadixCompactListSteps RadixRAMRequests RadixRAMCompactItems RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Host.
Variables (H:Set)(ctrl:RadixCompactListRules.label->H)(nil_:H)(applied:bool->H)(positive:H->bool)(table:H->H->option(graph@{Set Set Set Set} H nat)).
Hypotheses (pc:forall s,positive(ctrl s)=RadixCompactListRules.pos s)(rc:forall p n g,RadixCompactListRules.table p n=Some g->table(ctrl p)(ctrl n)=Some(place ctrl g)).
Context{U:Set}.
Variable word:list bool->term H U.
Definition x s(ps:list(term H U)):=node(ctrl(RadixCompactListRules.X s))ps.
Definition c s(ps:list(term H U)):=node(ctrl(RadixCompactListRules.C s))ps.
Definition tag k:=match k with RadixRAMRequests.JSort=>RadixCompactListRules.Job RadixCompactListRules.Sort|RadixRAMRequests.JInline=>RadixCompactListRules.Job RadixCompactListRules.Inline|RadixRAMRequests.JVirtual=>RadixCompactListRules.Job RadixCompactListRules.Virtual|RadixRAMRequests.JEq=>RadixCompactListRules.Job RadixCompactListRules.Equal|RadixRAMRequests.JPaths=>RadixCompactListRules.Job RadixCompactListRules.Paths|RadixRAMRequests.JShared=>RadixCompactListRules.SharedJob end.
Definition item j tail:=x(tag(RadixRAMRequests.tag j))(map word(RadixRAMRequests.fields_of j)++[tail]).
Fixpoint queue js:=match js with []=>x RadixCompactListRules.Nil[]|j::js=>item j(queue js)end.
Definition emit f r rest:=match r with RadixFileDemands.Guarded b=>x(RadixCompactListRules.Guard b)[rest]|RadixFileDemands.Applied i j key cl=>node(applied cl)[word(digits f i);word(digits f j);word key;rest]end.
Fixpoint output f rs tail:=match rs with []=>tail|r::rs=>emit f r(output f rs tail)end.
Lemma append_output f us vs tail:output f(us++vs)tail=output f us(output f vs tail).
Proof. induction us;cbn;congruence. Qed.
Variables(raw src heads ord count pool org slots:term H U).
Definition run q acc o:=equation q(c RadixCompactListRules.Loop[raw;src;heads;ord;count;pool;org;slots;acc;o]).
Definition priv:=c RadixCompactListRules.Private[raw;src;heads;ord;count;pool;org;slots].
Definition exec f (ok:RadixRAMRequests.job(list bool)->RadixFileDemands.job->Prop) rate j z:=forall rest acc o,exists r n,
 ok j r /\RadixBackendWire.path positive table(run(item j rest)acc o)n n(run rest(emit f r acc)o) /\n<=rate*RadixRAMCompactItems.weight z.
Theorem sequence f ok rate js zs:Forall2(exec f ok rate)js zs->forall acc o,exists rs n,Forall2 ok js rs /\
 RadixBackendWire.path positive table(run(queue js)acc o)n n(equation(c RadixCompactListRules.Done[output f(rev rs)acc;priv])o) /\n<=rate*RadixRAMCompactItems.total zs+1.
Proof. induction 1 as[|j z js zs Head More IH];intros acc o.
 - exists[],1;split;[constructor|split;[|cbn[RadixRAMCompactItems.total fold_right];lia]].
   exact(@RadixOrdinaryLift.active _ _ _ _ ctrl(fun q:term H U=>q)RadixCompactListRules.pos positive RadixCompactListRules.table table pc rc _ _ _ _
     (@RadixCompactListSteps.finish(term H U)(var raw)(var src)(var heads)(var ord)(var count)(var pool)(var org)(var slots)(var acc)(var o))).
 - destruct(Head(queue js)acc o)as[r[d[Good[Go D]]]];destruct(IH (emit f r acc)o)as[rs[n[Others[Finish Bound]]]];exists(r::rs),(d+n);split;[now constructor|split;[|cbn[RadixRAMCompactItems.total fold_right]in *;nia]];cbn[rev];rewrite append_output;cbn[output];eapply RadixBackendWire.link;[exact Go|exact Finish]. Qed.
Variables(bank env h marks extra:term H U).
Definition enter js acc o:=equation(x RadixCompactListRules.Collected[raw;queue js;x RadixCompactListRules.Archive[count;src;env;h;heads;marks;extra]])(c RadixCompactListRules.Enter[ord;pool;org;slots;acc;bank;o]).
Definition exited a o:=equation(c RadixCompactListRules.Emitted[a;bank;c RadixCompactListRules.Carry[priv;env;h;marks;extra]])o.
Theorem collected f ok rate js zs o:Forall2(exec f ok rate)js zs->exists rs n,Forall2 ok js rs /\
 RadixBackendWire.path positive table(enter js(node nil_[])o)n n(exited(output f(rev rs)(node nil_[]))o) /\n<=rate*RadixRAMCompactItems.total zs+4.
Proof. intro Fit;set(k:=c RadixCompactListRules.ExportAll[bank;env;h;marks;extra;o]);destruct(@sequence f ok rate js zs Fit(node nil_[])k)as[rs[n[Letters[Run Bound]]]];
 set(res:=output f(rev rs)(node nil_[]));exists rs,(2+(n+1));split;[exact Letters|split;[|lia]];eapply RadixBackendWire.link.
 - exact(@RadixOrdinaryLift.active _ _ _ _ ctrl(fun q:term H U=>q)RadixCompactListRules.pos positive RadixCompactListRules.table table pc rc _ _ _ _
     (@RadixCompactListSteps.open_queue(term H U)(var raw)(var src)(var heads)(var ord)(var count)(var pool)(var org)(var slots)(var(node nil_[]))(var o)(var bank)(var env)(var h)(var marks)(var extra)(var(queue js)))).
 - eapply RadixBackendWire.link;[exact Run|];exact(@RadixOrdinaryLift.active _ _ _ _ ctrl(fun q:term H U=>q)RadixCompactListRules.pos positive RadixCompactListRules.table table pc rc _ _ _ _
     (@RadixCompactListSteps.export_done(term H U)(var raw)(var src)(var heads)(var ord)(var count)(var pool)(var org)(var slots)(var o)(var bank)(var env)(var h)(var marks)(var extra)(var res))). Qed.
End Host.
Print Assumptions collected.
