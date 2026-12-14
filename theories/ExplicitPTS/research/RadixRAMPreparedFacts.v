From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RAMParents RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope RAMDeclarations RAMScopeLanes RAMAncestors FileBindings.
From PTSrk.ExplicitPTS.research Require RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
From PTSrk.ExplicitPTS Require Import RAMCode RAMTree RAMFileLayout TreeEncoding TreeSpine RAMScope RAMParents.
From PTSrk.ExplicitPTS.research Require Import RadixRAMSourceBank.
Import RadixRAMTrie RadixRAMTrie.I RadixRAMSourceBank ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Theorem guarded_directory {A:Set} w rs t file p(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->number p=0->
 framed_region(map I.decoded rs)->placed(map I.decoded rs)0(library_node file)->Forall(V.guarded(entries file))(Q.file_facts(map I.decoded rs)0 file)->
 exists c db ps env h n,length h=w/\number h=0/\W.path pos table(start(store t)(word p)o)n n(ready(store t)(word c)(store db)(indices ps)(store env)(word h)o)/\
 length c=w/\number c=entries file/\represents w(meaning(map I.decoded rs)(entries file))db/\
 Forall(fun k=>length k=w)ps/\map number ps=expected_sites(map I.decoded rs)file/\
 (forall k,length k=w->occupied k db<->In k ps)/\n<=(nodes(library_node file)+1)*(334*w+575).
Proof.
 intros M U Size Wp P0 Frame X Scope;destruct(@D.directory unit w rs t file p(var tt)M U Size Wp P0 X)as(env&h&fs&c&i&Trace&Safe&Wh&Nh&Ws&Val&Wc&Count&Cost).
 pose proof(@W.transferred _ _ _ _ dir(fun _:unit=>node(New Open)[o])D.pos pos D.table table(fun _=>eq_refl)dir_rules _ _ _ _ Trace)as G;
 cbn[D.start D.initialized graft place rename sub_graph sub_term map]in G;rewrite !dir_word,!dir_store,dir_facts in G.
 assert(Rowset:Forall(legitimate w(map I.decoded rs)(number c))fs).
 { pose proof(@RadixRAMScopeFacts.file_agreement _ file Frame X)as Good;pose proof Scope as Guard;change(map Q.numeric fs=Q.file_facts(map I.decoded rs)0 file)in Val;change(Forall (RadixRAMScopeFacts.correct(map I.decoded rs))(Q.file_facts(map I.decoded rs)0 file))in Good;pose proof(eq_rect_r (fun qs=>Forall(RadixRAMScopeFacts.correct(map I.decoded rs))qs) Good Val)as Good0;pose proof(eq_rect_r (fun qs=>Forall(V.guarded(entries file))qs) Guard Val)as Guard0;clear Good Guard;rename Good0 into Good;rename Guard0 into Guard.
   rewrite Forall_map in Good,Guard;rewrite !Forall_forall in Good,Guard,Ws|-*;intros f I0;unfold legitimate;rewrite Count;auto. }
 destruct(@assemble A w rs t file c fs M U Size Wc Count X Rowset Empty [](node(New Finish)[store env;word h;o])(@empty_bank w _))as(db&j&Assemble&Out&Dom&Cost2).
 change(map Q.numeric fs=Q.file_facts(map I.decoded rs)0 file)in Val;rewrite app_nil_r in Assemble;set(ps:=rev(map V.address fs));fold ps in Assemble.
 exists c,db,ps,env,h,(i+(1+(j+1)));split;[exact Wh|split;[exact Nh|]];split;[eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Assemble|apply W.one,W.firing;reflexivity]|split;[exact Wc|split;[exact Count|split;[now rewrite <-Count|split]]]].
 - unfold ps;apply Forall_rev;rewrite Forall_map;apply Forall_forall;intros f I0;apply(Forall_forall _ _)with(x:=f)in Ws;[destruct f;cbn[Q.width V.address]in *;tauto|exact I0].
 - split;[unfold ps,expected_sites;now rewrite sites_map,Val|split].
   + intros k W;rewrite Dom by assumption;unfold ps;rewrite <-in_rev;unfold occupied at 1;rewrite empty_read;split;[intros[Yes|[q Bad]];[exact Yes|discriminate]|auto].
   + pose proof(@file_count(map I.decoded rs)0 file)as Lim;rewrite <-Val,length_map in Lim;nia. Qed.

Definition generated_file q:=next_entry empty_lib (TreeSpine.nest(TreeEncoding.forward(RAMCode.declarations(local_claim q)))(RAMCode.proof(local_claim q)))(RAMCode.target(local_claim q)).
Lemma tree_guards xs q:Forall(V.guarded(entries(generated_file q)))(Q.file_facts xs 0(generated_file q)).
Proof. unfold Q.file_facts;pose proof(@RadixRAMScopeFacts.annotate_events(Evt.file_plan xs 0(generated_file q))[][])as E0;rewrite app_nil_r in E0;cbn[Q.annotate]in E0;rewrite app_nil_r in E0;rewrite E0;cbn[snd];destruct q as[n G e target].
 cbn[generated_file entries Evt.file_plan RadixRAMScopeFacts.rows];rewrite !Forall_app;split;[repeat constructor|split;[|repeat constructor]].
 eapply code_guards with(g:=0)(h:=0);[lia|];eapply(TreeEncoding.scope_nested _ _ G eq_refl);apply TreeEncoding.scope_local. Qed.
Lemma extracted_file mode ws rs x nr:S.accepted mode ws=true->I.B.extracted mode(records(map number ws))x nr->map I.decoded rs=emit 0 x[]->
 exists file,x=library_node file/\placed(map I.decoded rs)0(library_node file)/\framed_region(map I.decoded rs)/\Forall(V.guarded(entries file))(Q.file_facts(map I.decoded rs)0 file).
Proof. intros Good Extracted Eq0.
 assert(Choose:exists file,x=library_node file/\Forall(V.guarded(entries file))(Q.file_facts(map I.decoded rs)0 file)).
 { destruct mode.
   - destruct Extracted as[q[_[-> _]]];exists(generated_file q);split;[reflexivity|apply tree_guards].
   - destruct Extracted as[f[Read[-> _]]];exists f;split;[reflexivity|apply scoped_rows];apply S.file_scope_exact in Good as[_[other[[_ Tags]Ok]]].
     assert(CompactRecords.parse(records(map number ws))=Some other)by(unfold CompactRecords.parse;rewrite Tags,(CompactRecords.read_library _ Ok);reflexivity). congruence. }
 destruct Choose as[file[-> Guard]];exists file;split;[reflexivity|split;[rewrite Eq0;now exists []|split;[|exact Guard]]].
 rewrite Eq0;apply every_record with(k:=Framing.library);apply framing_exact;exists(0+nodes(library_node file));rewrite <-(proj1(file_form file));apply(emit_parses _ (proj2(file_form file)) 0 []). Qed.
Print Assumptions extracted_file.
Print Assumptions guarded_directory.
