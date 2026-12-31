From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd Framing ClosedTarget CompactMachine CompactScope ParallelJudgments RecordRequests RecordDecision RecordContents FileBindings.
From PTSrk.ExplicitPTS.research Require RadixCompactRowMeaning RadixCompactRowIssued RadixFileDemands RadixRAMRequests RadixRAMSource RadixRAMTreeFacts RadixRAMTreeExecution RadixRAMDispatch.
Import ListNotations.
Set Implicit Arguments.
Definition field xs f j:=let D:=file_indices xs(CompactScope.entries f)in RadixRAMRequests.interpret xs D(RadixRAMRequests.map_job number j).
Definition meaning xs f j:=RadixCompactRowMeaning.demand xs(file_indices xs(CompactScope.entries f))(contents_at xs)(field xs f j).
Lemma scalar xs f j ts k rr:RadixRAMRequests.tag j<>RadixRAMRequests.JShared->
 RadixCompactRowIssued.matches ts k rr(meaning xs f j)(RadixFileDemands.Guarded(RadixRAMTreeFacts.truth xs f(field xs f j))).
Proof. destruct j;intro K;try contradiction;reflexivity. Qed.
Lemma absent xs f owner id p ts k rr:let D:=file_indices xs(CompactScope.entries f)in is_pi xs(statement_pos D(number id))=false->
 RadixCompactRowIssued.matches ts k rr(meaning xs f(RadixRAMRequests.shared owner id p))(RadixFileDemands.Guarded false).
Proof. intros D V;unfold meaning,field;cbn [RadixRAMRequests.interpret RadixRAMRequests.map_job];fold D;rewrite V;reflexivity. Qed.
Lemma shared rs f owner id p q g ts k rr:let xs:=map RadixBackendIndexed.decoded rs in let D:=file_indices xs(CompactScope.entries f)in let pos:=statement_pos D(number id)in
 is_pi xs pos=true->number q=child xs pos 0->RadixRAMSource.read_desc(number p)g=source xs D(number p)->RadixRAMSource.shape g<>RadixRAMSource.Applied->
 RadixCompactRowIssued.matches ts k rr(meaning xs f(RadixRAMRequests.shared owner id p))(RadixFileDemands.Guarded(RadixRAMTreeExecution.wants rs f p(RadixRAMDispatch.single q))).
Proof. intros xs D pos E A Law K;unfold meaning,field,RadixRAMTreeExecution.wants,RadixRAMTreeFacts.truth;fold xs D;cbn[RadixRAMRequests.interpret RadixRAMRequests.map_job RadixRAMTreeExecution.target_value];fold pos;rewrite E,A;
 unfold RadixCompactRowIssued.matches,RadixCompactRowMeaning.demand;cbn [snd fst];rewrite <-Law;
 destruct g as[z b c];destruct z;try contradiction;cbn [RadixRAMSource.read_desc RadixRAMSource.shape contents RadixCompactRowMeaning.type_mark RadixCompactRowMeaning.mark]in *;try reflexivity;
 match goal with |-context[rank_view ?r]=>destruct r;reflexivity end. Qed.
Print Assumptions shared.
