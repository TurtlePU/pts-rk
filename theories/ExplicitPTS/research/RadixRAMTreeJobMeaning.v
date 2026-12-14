From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd ClosedTarget CompactViews CompactMachine RecordRequests RecordDecision RecordContents FileBindings.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeFacts RadixRAMTreeExecution RadixRAMSource RadixRAMDispatch.
Import ListNotations.
Set Implicit Arguments.
Definition result a(v:RadixRAMSource.description(list bool)):=let x:=number(RadixRAMSource.first v)in let y:=number(RadixRAMSource.second v)in
 match RadixRAMSource.shape v with
 |RadixRAMSource.Local=>ClosedTarget.lift x 0(erased a y)
 |RadixRAMSource.Global=>ClosedTarget.lift x 0(ordinary a y)
 |RadixRAMSource.Product=>ClosedTarget.node prod_tag(erased a x)(ordinary a y)
 |RadixRAMSource.Applied=>ClosedTarget.substitute 0(erased a y)(ordinary a x)
 |RadixRAMSource.Erased=>erased a x|_=>rank 0 end.
Definition target a(d:RadixRAMDispatch.destination(list bool)):=match d with RadixRAMDispatch.single k=>ordinary a(number k)
 |RadixRAMDispatch.product l r=>ClosedTarget.node prod_tag(ordinary a(number l))(ordinary a(number r))end.
Theorem source_guard rs f p d src:let xs:=map RadixRAMTrie.I.decoded rs in RadixRAMSource.read_desc(number p)src=source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMDispatch.simple(RadixRAMSource.shape src)=false->
 (RadixRAMTreeExecution.wants rs f p d=true <-> result(contents_at xs)src=target(contents_at xs)d).
Proof. intros xs Eq Used;set(D0:=RadixRAMTreeFacts.dtab xs f)in *;set(a:=contents_at xs);change(demand_value(RecordRequests.contents a(read_rank xs D0 a)(source xs D0(number p)))(RecordRequests.value a(RadixRAMTreeExecution.target_value xs d))=true <->result a src=target a d);rewrite <-Eq;destruct src as[k x y];destruct k;cbn[RadixRAMSource.shape RadixRAMDispatch.simple]in Used;try discriminate;destruct d;cbn[RadixRAMSource.read_desc RadixRAMSource.shape RadixRAMSource.first RadixRAMSource.second RadixRAMTreeExecution.target_value RecordRequests.contents CompactViews.demand_value];
 rewrite compare_view_exact;reflexivity. Qed.
Theorem literal_guard rs f p t: let xs:=map RadixRAMTrie.I.decoded rs in RadixRAMTreeExecution.eq_value rs f p t=true <-> erased(contents_at xs)(number p)=ordinary(contents_at xs)(number t).
Proof. intro xs;unfold RadixRAMTreeExecution.eq_value,RadixRAMTreeFacts.truth;cbn[RecordDecision.test demand_value];rewrite compare_view_exact;reflexivity. Qed.
Print Assumptions source_guard.
Print Assumptions literal_guard.
