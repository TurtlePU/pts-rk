From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations ClosedTarget CompactMachine CompactScope CompactRecords RecordRequests RecordDecision RecordContents FileBindings.
From PTSrk.ExplicitPTS.research Require RadixCompactPoolOperands RadixCompactPoolSites RadixPoolSites RadixPoolPlacement RadixPoolHeadFacts RadixArgumentLayout RadixOperands RadixCompactRowIssued RadixCompactRowMeaning RadixFileDemands RadixPositionTable.
Import ListNotations.
Set Implicit Arguments.
Local Notation sites:=RadixPoolSites.file_at.
Local Notation nlib:=CompactScope.entries.
Local Notation dir:=FileBindings.file_indices.
Definition observed xs lib id p d:=RadixCompactRowMeaning.demand xs(dir xs(nlib lib))(contents_at xs)(type_test p(ParallelJudgments.statement_field id)(single(raw_at d))).
Theorem exact_fields xs lib id p c g h b r d:xs=emit 0(library_node lib)[]->scoped_file lib=true->RadixArgumentLayout.legal_file lib->g<=nlib lib->
 placed xs p(proof_node c)->scoped_code g h c=true->source xs(dir xs(nlib lib))p=applied(raw_at b)(erased_at r)->In(false,d)(sites lib 0)->
 exists i j ac,nth_error(sites lib 0)i=Some(true,b) /\nth_error(sites lib 0)j=Some(false,d) /\In(r,ac)(RadixArgumentLayout.records lib 0) /\
 forall f rr u,let e:=RadixPositionTable.at_pos f rr(AdaptiveMarker.embed(RecordRequests.erase ac),u)in
 (RadixPositionTable.closed0 e=true<->closed 0(RecordRequests.erase ac))->
 RadixCompactRowIssued.matches(RadixOperands.file_operands lib)f rr(observed xs lib id p d)(RadixFileDemands.Applied i j(RadixPositionTable.name e)(RadixPositionTable.closed0 e)).
Proof. intros Expr Sc Legal Cap Place Scope Source Dom;destruct(@RadixCompactPoolOperands.source_operands xs lib c p g h b r Expr Sc Legal Cap Place Scope Source)as[Body[ac[Occ Er]]].
 apply In_nth_error in Body as[i I];apply In_nth_error in Dom as[j J];exists i,j,ac;split;[exact I|split;[exact J|split;[exact Occ|]]].
 assert(File:placed xs 0(library_node lib))by(rewrite Expr;now exists []);pose proof(@RadixCompactPoolOperands.operand xs lib true b i File I)as B;pose proof(@RadixCompactPoolOperands.operand xs lib false d j File J)as T.
 intros f rr u e Close;unfold observed,RadixCompactRowMeaning.demand,RadixCompactRowIssued.matches;cbn[snd];rewrite Source;cbn [contents RadixCompactRowMeaning.type_mark RadixCompactRowMeaning.mark value fetch];rewrite Er;split;[exact B|split;[exact T|split;[reflexivity|exact Close]]]. Qed.
Print Assumptions exact_fields.
