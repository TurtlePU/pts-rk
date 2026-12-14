From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision FileBindings PhysicalHeads RecordContents PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RAMInput RAMParallelFrame Views RAMScope TreeEncoding TreeSpine RAMCode Projection Judgment.
From PTSrk.ExplicitPTS.research Require RadixRAMRequestFlow RadixRAMRequests RadixRAMTreeFacts RadixRAMTreeCosts RadixRAMTreeScalar RadixRAMPreparedFacts RadixRAMTrie RadixBackendScope RadixRAMBuild RadixRAMHeads RadixRAMSourceBank.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Definition accept ws:=aligned(map NetAdd.number ws)&&RAMScope.accepts(records(map NetAdd.number ws)).
Lemma bad ws:RadixBackendScope.accepted true ws=false->accept ws=false.
Proof. intros Bad;destruct(accept ws)eqn:OK;[|reflexivity];unfold accept in OK;apply andb_true_iff in OK as[A H];apply raw_tree_checker in H as(n&G&e&T&R&Typed);assert(P:RadixBackendScope.accepted true ws=true)by(apply RadixBackendScope.tree_scope_exact;split;[exact A|eexists;exact R]);congruence. Qed.
Definition items xs q:=RadixRAMTreeCosts.tree_items xs(TreeEncoding.forward(RAMCode.declarations(local_claim q)))(RAMCode.proof(local_claim q))(RAMCode.target(local_claim q)).
Lemma emit_frame f:framed_region(emit 0(library_node f)[]).
Proof. eapply every_record with(k:=Framing.library);apply framing_exact;exists(0+nodes(library_node f));rewrite <-(proj1(file_form f));apply(emit_parses _ (proj2(file_form f))0[]). Qed.
Theorem claims ws cl rs jobs:let xs:=map I.decoded rs in let f:=RadixRAMPreparedFacts.generated_file cl in let n:=length(TreeEncoding.forward(RAMCode.declarations(local_claim cl))) in
 RadixBackendScope.accepted true ws=true->RAMScope.decode(records(map NetAdd.number ws))=Some cl->xs=emit 0(library_node f)[]->
 (forall D,map(fun j=>RadixRAMRequests.interpret xs D(RadixRAMRequests.map_job NetAdd.number j))jobs=RadixRAMRequestFlow.tree_rows xs D n f)->
 (forall D a,forallb(RadixRAMRequestFlow.test_job xs D a)jobs=TreeSpine.physical xs D a(child xs 0 1)n(child xs 0 2))->
 Forall(RadixRAMTreeCosts.safe xs f)(items xs cl)/\Forall2(RadixRAMTreeFacts.issued xs f)jobs(items xs cl)/\RadixRAMTreeCosts.total(items xs cl)<=9*length rs/\forallb(RadixRAMRequestFlow.test_job xs(RadixRAMTreeFacts.dtab xs f)(contents_at xs))jobs=accept ws.
Proof.
 intros xs f n Scope Decode Em Rows Law;pose proof(proj1(RadixBackendScope.tree_scope_exact ws)Scope)as[Aligned _];destruct cl as[k G e T];
 set(ds:=TreeEncoding.forward(local_decls G));set(c:=local_code e);set(t:=Projection.prefix_tree T);
 assert(P:placed xs 0(library_node f))by(rewrite Em;now exists []);assert(Fr:framed_region xs)by(rewrite Em;apply emit_frame);assert(Sc:scoped_code 0 0(nest ds c)=true)by(eapply(@TreeEncoding.scope_nested (local_decls G) k G eq_refl c);apply scope_local).
 split;[apply RadixRAMTreeCosts.tree_safe;assumption|split;[apply RadixRAMTreeFacts.aligned;[exact P|exact Sc|apply Rows]|split]].
 - pose proof(@RadixRAMTreeCosts.tree_cost xs ds c t)as H;assert(N0:nodes(library_node f)<=length rs)by(pose proof(located_size _ _ _ P)as B0;unfold xs in B0;rewrite length_map in B0;lia);eapply Nat.le_trans;[exact H|apply Nat.mul_le_mono_l;exact N0].
 - rewrite Law;unfold accept;rewrite Aligned;cbn[andb];unfold RAMScope.accepts;rewrite Decode;apply eq_true_iff_eq;rewrite check_tree_spec.
   destruct(contents_laws xs)as[R[E Paths0]];assert(A0:xs=emit 0(scratch(local_claim(sequent G e T)))[])by exact Em;
   rewrite A0 in *;exact(@TreeEncoding.scratch_decision_at (entries f)k G e T _ R E Paths0). Qed.
Print Assumptions claims.
Print Assumptions bad.
