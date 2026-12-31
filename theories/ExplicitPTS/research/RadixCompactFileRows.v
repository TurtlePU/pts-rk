From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations ClosedTarget CompactMachine CompactScope CompactRecords ParallelJudgments RecordRequests RecordDecision RecordContents FileBindings.
From PTSrk.ExplicitPTS.research Require RadixFileDemands RadixCompactRowMeaning RadixCompactRowIssued RadixCompactRowOrder RadixRAMEvents RadixRAMRankPlan RadixRAMRequests RadixRAMCompactItems RadixRAMJobCodes.
Import ListNotations.
Set Implicit Arguments.
Definition numeric xs lib j:=RadixRAMRequests.interpret xs(file_indices xs(CompactScope.entries lib))(RadixRAMRequests.map_job NetAdd.number j).
Definition meaning xs lib j:=RadixCompactRowMeaning.demand xs(file_indices xs(CompactScope.entries lib))(contents_at xs)(numeric xs lib j).
Theorem all_rows xs lib jobs f rr answers:
 framed_region xs->xs=emit 0(library_node lib)[]->scoped_file lib=true->
 map(numeric xs lib)jobs=flat_map(at_node xs(file_indices xs(CompactScope.entries lib)))(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan xs 0 lib))->
 Forall2(fun j a=>RadixCompactRowIssued.matches(RadixOperands.file_operands lib)f rr(meaning xs lib j)a)jobs answers->
 Permutation(rev(RadixCompactRowOrder.file_post lib))(requests lib) /\
 Forall2(RadixFileDemands.issued(RadixOperands.file_operands lib)f rr)(rev(RadixCompactRowOrder.file_post lib))(rev answers).
Proof. intros Frame Expr Scope Jobs Facts;assert(P:placed xs 0(library_node lib))by(rewrite Expr;now exists []).
 destruct(contents_laws xs)as[Raw[Proofs Paths]];pose proof(@RadixCompactRowOrder.file_layout xs(file_indices xs(CompactScope.entries lib))(contents_at xs)Frame Raw Proofs Paths(fun _=>eq_refl)lib 0 P(no_slots xs)(fun _ _=>eq_refl)Scope)as Law;unfold RadixCompactRowOrder.events in Law.
 split;[eapply Permutation_trans;[apply Permutation_sym,Permutation_rev|apply RadixCompactRowOrder.file_order]|].
 apply RadixCompactRowIssued.reverse_issued;eapply(@RadixCompactRowIssued.aligned _ (meaning xs lib));[unfold meaning;rewrite <-map_map,Jobs;exact Law|exact Facts]. Qed.
Print Assumptions all_rows.

Lemma values {A B C:Type}(u:A->C)(v:B->C)x y:Forall2(fun a b=>u a=v b)x y->map u x=map v y.
Proof. induction 1;cbn;congruence. Qed.
Theorem measured_rows xs lib jobs f rr answers:
 framed_region xs->xs=emit 0(library_node lib)[]->scoped_file lib=true->
 Forall2(fun j z=>RadixRAMRequests.map_job NetAdd.number j=RadixRAMCompactItems.job z)jobs(RadixRAMCompactItems.file_items xs 0 lib)->
 Forall2(fun j a=>RadixCompactRowIssued.matches(RadixOperands.file_operands lib)f rr(meaning xs lib j)a)jobs answers->
 Permutation(rev(RadixCompactRowOrder.file_post lib))(requests lib) /\
 Forall2(RadixFileDemands.issued(RadixOperands.file_operands lib)f rr)(rev(RadixCompactRowOrder.file_post lib))(rev answers).
Proof. intros Frame Expr Scope Codes Law;refine(@all_rows xs lib jobs f rr answers Frame Expr Scope _ Law);assert(P:placed xs 0(library_node lib))by(rewrite Expr;now exists []).
 rewrite <-(RadixRAMJobCodes.meanings xs(file_indices xs(CompactScope.entries lib))(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan xs 0 lib))),<-(@RadixRAMCompactItems.file_jobs xs lib 0 P),<-(@values _ _ _ _ _ _ _ Codes),map_map;reflexivity. Qed.
Print Assumptions measured_rows.
