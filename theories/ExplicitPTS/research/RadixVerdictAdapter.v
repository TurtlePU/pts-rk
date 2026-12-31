From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead.
From PTSrk.ExplicitPTS.research Require RadixVerdictRender RadixVerdictJoin RadixVerdictWire RadixVerdictNumbers RadixVerdictRows RadixVerdictPack RadixCatalogVerdict RadixVerdictRoots RadixCatalogCost RadixCatalogRun RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixVerdictRender. Module W:=RadixVerdictWire. Module Z:=RadixVerdictJoin. Module U:=RadixScatterNextLinearTrace.
Section Install.
Context {T:Set}(i:W.symbol->T)(k:R.H.symbol->T)(p:T->bool)(t:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses(pol:forall s,p(i s)=W.pos s)(hits:forall a b g,W.table a b=Some g->t(i a)(i b)=Some(place i g))
 (tags:forall d s,R.native_data d=Some s->i(W.D d)=k s).
Definition socket {X:Set} w coord rw xs (out next:term T X):=equation(rename i(W.roots w xs))
 (node(i(W.C W.Count))[node(i(W.C W.CountReturn))[rename i(W.field coord);rename i(W.field rw);out;next]]).
Definition delivered {X:Set}b q parents(out:term R.H.symbol X)(next:term T X):=let coord:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits b q in
 equation(node(i(W.R W.Packed))[rename i(W.field coord);rename i(W.field rw);rename k(RadixCatalogVerdict.verdict_ports b q parents out)])next.
Section Ground.
Context {A B:Set}(s:A->term T B).
Lemma ground_raw xs:sub_term s(rename i(W.raw xs))=rename i(W.raw xs).
Proof. induction xs;[reflexivity|change(node(i(W.D(W.RawBit a)))[sub_term s(rename i(W.raw xs))]=node(i(W.D(W.RawBit a)))[rename i(W.raw xs)]);now rewrite IHxs]. Qed.
Lemma ground_root w x:sub_term s(rename i(W.root w x))=rename i(W.root w x).
Proof. destruct x;cbn [W.root W.d rename sub_term map];now rewrite !ground_raw. Qed.
Lemma ground_roots w xs:sub_term s(rename i(W.roots w xs))=rename i(W.roots w xs).
Proof. induction xs as[|[l r] xs IH];[reflexivity|cbn [W.roots W.d rename sub_term map];now rewrite !ground_root,IH]. Qed.
Lemma ground_field f:sub_term s(rename i(W.field f))=rename i(W.field f).
Proof. induction f;[reflexivity|change(node(i(W.D W.GaugeBit))[sub_term s(rename i(W.field f))]=node(i(W.D W.GaugeBit))[rename i(W.field f)]);now rewrite IHf]. Qed.
End Ground.
Theorem prepared {X:Set} b q xs(out:term R.H.symbol X)(next:term T X):
 let w:=NetBits.width b q in let coord:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits b q in
 0<b->0<length xs<=RadixCatalogRun.size_bound q->Forall(RadixVerdictRows.ok(w+5))xs->
 exists parents steps,seq_of parents=map Z.pair_roots xs /\ leaves parents=length xs /\ height parents<=Z.hwidth(length xs) /\
 U.line p t(socket(w+5)coord rw xs(rename k out)next)steps(delivered b q parents out next) /\steps<=2000*(q+1)*(w+5).
Proof. intros w coord rw B [N Size] Ok;set(h:=Z.hwidth(length xs)).
 destruct(@Z.compile bool(w+5)coord rw xs(var true)(var false)N Ok)as[pr[qt[steps[Shape[Seq[Height[Q[Run Bound]]]]]]]].
 set(f:=fun test:bool=>if test then rename k out else next).
 pose proof(@U.install _ _ bool X i W.pos p W.table t pol hits f _ _ _ Run)as S0.
 set(parents:=rmap Z.pair_roots pr);assert(Seq0:seq_of parents=map Z.pair_roots xs)by(unfold parents;now rewrite mapped_contents,Seq).
 destruct(mapped_shape Z.pair_roots pr)as[L H];fold parents in L,H;rewrite <-(seq_length pr),Seq in L.
 assert(Home:RadixCatalogVerdict.home parents=h)by(unfold RadixCatalogVerdict.home;now rewrite L).
 assert(Dir:RadixCatalogVerdict.directory coord parents=qt)by(unfold RadixCatalogVerdict.directory;rewrite Home,Seq0;fold h in Q;rewrite Q;reflexivity).
 exists parents,steps;split;[exact Seq0|split;[exact L|split;[lia|split]]].
 - unfold W.entry,graft in S0;cbn [place sub_graph W.c W.r rename sub_term map]in S0;rewrite ground_roots,!ground_field in S0.
   fold h in S0;set(vv:=RadixVerdictPack.verdict coord rw h(RadixVerdictPack.tree W.Query(rmap Z.qrow qt))(RadixVerdictPack.tree W.Length(rmap(RadixVerdictRows.lenpair rw)pr))(var true))in S0.
   pose proof(@R.body T i k tags bool X f coord rw h qt pr true out eq_refl)as Body;fold vv in Body;unfold R.im in Body;rewrite Body in S0.
   unfold delivered,RadixCatalogVerdict.verdict_ports;fold coord rw;rewrite Home,Dir;exact S0.
 - eapply Nat.le_trans;[exact Bound|apply Z.serial_charge;assumption]. Qed.
End Install.
Print Assumptions prepared.
