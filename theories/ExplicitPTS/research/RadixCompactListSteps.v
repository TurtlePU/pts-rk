From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixCompactListRules.
From PTSrk.ExplicitPTS.research Require RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Steps.
Context {U:Set}.
Local Notation t:=(@term label U).
Local Notation path:=(@RadixBackendWire.path label U pos table).
Local Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Variables (raw src heads ordinary count pool origin slots acc outer:t).
Definition run q a:=loop q raw src heads ordinary count pool origin slots a outer.
Definition resume q:=c Resume[q;count;pool;origin;slots;acc].
Definition scalar_ b q:=equation q(x(ScalarLoop b)[raw;src;heads;ordinary;outer]).
Lemma scalar_start k fields tail:length fields=live k->path(run(x(Job k)(fields++[tail]))acc)1 1(scalar_ true(x(Job k)(fields++[resume tail]))).
Proof. destruct k;destruct fields as[|a[|b[|d[|e fs]]]];cbn[length live];intro L;try discriminate;fire. Qed.
Lemma scalar_return b tail:path(scalar_ b(resume tail))1 1(run tail(guard b acc)).
Proof. destruct b;fire. Qed.
Definition shared a q:=c Shared[a;q;src;heads;ordinary;pool;origin;slots;acc;outer].
Definition choose id a q:=x DeclCalc[id;x DeclSelect[raw;x DomainTake[shared a q]]].
Lemma remote_start site id a q:path(run(x SharedJob[site;id;a;q])acc)1 1(equation site(x Drop[count;choose id a q])).
Proof. fire. Qed.
Definition after q:=c After[q;count;pool;origin;slots;acc;outer].
Definition classify q:=c Classify[ordinary;after q].
Lemma remote_present a d q:path(equation(x DomainPresent[raw;count;d])(shared a q))1 1
 (equation a(x Copy[x ReadSource[raw;src;heads;x Raw[d];classify q]])).
Proof. fire. Qed.
Lemma remote_absent a q:path(equation(x DomainAbsent[raw;count])(shared a q))1 1
 (equation a(x Drop[q;c Loop[raw;src;heads;ordinary;count;pool;origin;slots;guard false acc;outer]])).
Proof. fire. Qed.
Definition answer b q:=equation(x(One b)[raw;src;heads;ordinary])(after q).
Lemma simple b q:path(equation(x(ScalarResult b)[raw;src;heads])(classify q))1 1(answer b q).
Proof. destruct b;fire. Qed.
Definition borrowed k site a b d:=x(Borrow k)[raw;src;heads;site;a;b;x Raw[d]].
Lemma compare k site a b d q:k<>Applied->path(equation(borrowed k site a b d)(classify q))1 1(equation(borrowed k site a b d)(x ScalarCase[ordinary;after q])).
Proof. destruct k;intro N;try contradiction;fire. Qed.
Lemma accept b q:path(answer b q)1 1(run q(guard b acc)).
Proof. destruct b;fire. Qed.
Definition application a b q:=c AppliedAt[a;b;raw;src;heads;ordinary;after q].
Lemma applied site a b d q:path(equation(borrowed Applied site a b d)(classify q))1 1(equation site(x Drop[x Raw[d];application a b q])).
Proof. fire. Qed.
Definition await q:=c Await[q;count;raw;src;heads;ordinary;outer].
Lemma issue a b d q:path(equation(x Raw[d])(application a b q))(1+1)(1+1)(equation a(x Pad[x PadLeft[d;b;pool;origin;slots;acc;await q]])).
Proof. eapply RadixBackendWire.link with(h:=equation(c Issue[a;d;b;raw;src;heads;ordinary])(after q));fire. Qed.
Lemma inserted q acc':path(equation(x Issued[pool;origin;slots;acc'])(await q))1 1(run q acc').
Proof. fire. Qed.
Definition private_:=c Private[raw;src;heads;ordinary;count;pool;origin;slots].
Lemma finish:path(run(x Nil[])acc)1 1(equation(c Done[acc;private_])outer). Proof. fire. Qed.
Variables(bank env h marks extra:t).
Definition export_:=c ExportAll[bank;env;h;marks;extra;outer].
Definition collected q:=equation(x Collected[raw;q;x Archive[count;src;env;h;heads;marks;extra]])(c Enter[ordinary;pool;origin;slots;acc;bank;outer]).
Lemma open_queue q:path(collected q)(1+1)(1+1)(loop q raw src heads ordinary count pool origin slots acc export_).
Proof. eapply RadixBackendWire.link with(h:=equation(x Archive[count;src;env;h;heads;marks;extra])(c Open[raw;q;ordinary;pool;origin;slots;acc;bank;outer]));fire. Qed.
Lemma export_done a:path(equation(c Done[a;private_])export_)1 1(equation(c Emitted[a;bank;c Carry[private_;env;h;marks;extra]])outer). Proof. fire. Qed.
End Steps.
Print Assumptions issue.
Print Assumptions open_queue.
