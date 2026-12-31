From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations ClosedTarget CompactMachine CompactScope CompactRecords RecordRequests RecordDecision RecordContents FileBindings.
From PTSrk.ExplicitPTS.research Require RadixCompactPoolSites RadixPoolSites RadixPoolPlacement RadixPoolHeadFacts RadixArgumentLayout RadixOperands RadixOperandForest RadixAddressed RadixRAMProofAddresses.
Import ListNotations.
Set Implicit Arguments.
Local Notation sites:=RadixPoolSites.file_at.
Local Notation nlib:=CompactScope.entries.
Local Notation dir:=FileBindings.file_indices.
Lemma operand xs lib b p i:placed xs 0(library_node lib)->nth_error(sites lib 0)i=Some(b,p)->
 nth_error(RadixOperands.file_operands lib)i=Some(if b then AdaptiveMarker.mark 0(ordinary(contents_at xs)p)else AdaptiveMarker.embed(ordinary(contents_at xs)p)).
Proof. intros X At;destruct(@RadixAddressed.aligned_at _ _ _ _ _ (RadixPoolPlacement.file_sites lib X)i _ At)as[[mode v][Raw Eq]];unfold RadixPoolPlacement.located in Eq;cbn[fst snd]in Eq;destruct Eq as[<- Pl].
 rewrite <-RadixOperandForest.file_correct,nth_error_map,Raw;cbn[option_map RadixOperandForest.compile fst snd];now rewrite(proj1(contents_laws xs)p v Pl). Qed.
Lemma argument xs lib p c g h:xs=emit 0(library_node lib)[]->RadixArgumentLayout.legal_file lib->placed xs p(proof_node c)->scoped_code g h c=true->
 In(p,c)(RadixArgumentLayout.records lib 0) /\erased(contents_at xs)p=RecordRequests.erase c.
Proof. intros Expr Legal X Sc;split;[eapply RadixRAMProofAddresses.placed_proof;[exact Expr|exact Legal|eapply RadixArgumentLayout.scoped_legal;exact Sc|exact X]|eapply(proj1(proj2(contents_laws xs)));[exact X|now exists g,h]]. Qed.
Theorem source_operands xs lib c p g h b r:xs=emit 0(library_node lib)[]->scoped_file lib=true->RadixArgumentLayout.legal_file lib->g<=nlib lib->
 placed xs p(proof_node c)->scoped_code g h c=true->source xs(dir xs(nlib lib))p=applied(raw_at b)(erased_at r)->
 In(true,b)(sites lib 0) /\exists ac,In(r,ac)(RadixArgumentLayout.records lib 0) /\erased(contents_at xs)r=RecordRequests.erase ac.
Proof. intros Expr Scope Legal Globals P Sc Actual;assert(File:placed xs 0(library_node lib))by(rewrite Expr;now exists []).
 assert(Kid:forall i y,nth_error(children_of(proof_node c))i=Some y->placed xs(child xs p i)y)by(intros;eapply located_child;eassumption).
 unfold source in Actual;rewrite(known_tag _ _ _ P)in Actual;destruct c as[t|v|l u|l t u|A B f a|l v dl dr|id a];cbn[proof_node top]in Actual;try discriminate.
 - destruct t;cbn[proof_node top load_arg]in Actual;try discriminate;destruct(_<?_)in Actual;discriminate.
 - injection Actual as <- <-;split.
   + assert(App:In(p,application_code A B f a)(RadixArgumentLayout.records lib 0))by(eapply RadixRAMProofAddresses.placed_proof;[exact Expr|exact Legal|eapply RadixArgumentLayout.scoped_legal;exact Sc|exact P]).
     change(In(true,child xs p 1)(sites lib 0));rewrite(@physical_child xs p _ 1 P)by(cbn;lia);eapply RadixCompactPoolSites.inline_file;exact App.
   + exists a;cbn[scoped_code]in Sc;repeat rewrite andb_true_iff in Sc;eapply(@argument xs lib _ a g h);[exact Expr|exact Legal|exact(Kid 3(proof_node a)eq_refl)|tauto].
 - cbn[scoped_code]in Sc;apply andb_true_iff in Sc as[Id Asc];apply Nat.ltb_lt in Id;
   destruct(@RadixCompactPoolSites.statement xs lib 0(nlib lib)id File Scope eq_refl ltac:(lia))as[t[Decl Tags]].
   change ((if is_pi xs(RadixPoolHeadFacts.stmt xs(nlib lib)id)then applied(raw_at(child xs(RadixPoolHeadFacts.stmt xs(nlib lib)id)1))(erased_at(child xs p 0))else missing)=applied(raw_at b)(erased_at r)) in Actual.
   rewrite(ordinary_pi _ _ _ Decl)in Actual;destruct t as[| | |[| |]t u];try discriminate;injection Actual as <- <-;split;[exact(proj1(proj2 Tags))|exists a;eapply(@argument xs lib _ a g h);[exact Expr|exact Legal|exact(Kid 0(proof_node a)eq_refl)|exact Asc]]. Qed.
Print Assumptions source_operands.
