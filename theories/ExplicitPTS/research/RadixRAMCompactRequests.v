From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations ClosedTarget Paths CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision FileClass FileBindings PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixRAMJobCodes RadixRAMRequestFlow RadixRAMRequests RadixRAMPrepared RadixRAMPreparedFacts RadixRAMRankPlan RadixRAMObligationSites RadixRAMEvents RadixRAMSpine RadixRAMTreeScalar.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition assets {A:Set} raw jobs c src env h hd a(o:term RadixRAMRequests.label A):=
 RadixRAMRequestFlow.output(RadixRAMRequests.store raw)jobs
 (RadixRAMRequestFlow.assets false(RadixRAMRequests.word c)(RadixRAMRequests.store src)(RadixRAMRequests.store env)(RadixRAMRequests.word h)(RadixRAMRequests.store hd)(RadixRAMRequestFlow.mark 0)(RadixRAMRequests.word a))o.
Definition answer {A:Set} w ws(o:term RadixRAMRequests.label A) g:=if S.accepted false ws then
 exists file rs raw hd c src env h a jobs ps,let xs:=map I.decoded rs in
 CompactRecords.parse(records(map number ws))=Some file /\scoped_file file=true /\xs=emit 0(library_node file)[] /\
 RadixRAMTreeScalar.banks w rs raw src hd ps file /\length c=w /\number c=entries file /\length h=w /\number h=0 /\length a<=w /\length rs<=length ws /\
 Forall(RadixRAMRequests.valid_job w)jobs /\
 map(RadixRAMRequests.map_job number)jobs=flat_map(RadixRAMJobCodes.native xs)(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan xs 0 file)) /\
 (forall D,map(fun j=>RadixRAMRequests.interpret xs D(RadixRAMRequests.map_job number j))jobs=
 flat_map(at_node xs D)(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan xs 0 file))) /\
 g=assets raw jobs c src env h hd a o
 else g=RadixRAMRequestFlow.rejecting o.
Theorem compact_bank {A:Set} w ws t(o:term RadixRAMRequests.label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->NetWords.words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path RadixRAMRequests.pos RadixRAMRequests.table(RadixRAMRequestFlow.input false t o)d d g /\answer w ws o g /\d<=2100*(q+1)*(w+1).
Proof. intros q h Q Width Reg Words;destruct(@RadixRAMPrepared.connected_check_banks unit false w ws t(var tt)Q Width Reg Words)as(g&d&Path&Data&Charge).
 pose proof(@W.transferred _ _ _ _ RadixRAMRequestFlow.prep(fun _:unit=>node(RadixRAMRequests.New RadixRAMRequests.Open)[o])RadixRAMPrepared.pos RadixRAMRequests.pos RadixRAMPrepared.table RadixRAMRequests.table(fun _=>eq_refl)RadixRAMRequestFlow.prep_rules _ _ _ _ Path)as G.
 fold(RadixRAMRequestFlow.input false t o)in G;unfold RadixRAMPrepared.outcome in Data;unfold answer;destruct(S.accepted false ws)eqn:Good.
 - destruct Data as(f&rs&nr&raw&hd&c&src&ps&env&z&a&Ex&Em&U&M&Hd&Src&Cw&Cv&K&KV&Dom&Zw&Zn&Wa&->).
   assert(Bound:length rs<=q). { pose proof(f_equal (@length Framing.record)Em)as N;rewrite length_map,emitted_size in N;cbn[length]in N;pose proof(@I.count_rows false _ _ nr Ex);pose proof(I.B.word_bound ws);unfold q;lia. }
   destruct Ex as[file[Parse[Layout ->]]]. pose proof(@RadixRAMRequestFlow.file_layout(map I.decoded rs)f file 0 Layout)as Same;pose proof(@RadixRAMRequestFlow.entry_count f file Layout)as Count.
   rewrite Count in Cv,Src;rewrite !RadixRAMObligationSites.positions,Same in KV;rewrite <-RadixRAMObligationSites.positions in KV;rewrite Layout in Em.
   assert(Scope:scoped_file file=true).
   { apply S.file_scope_exact in Good as[_[other[[_ E]V]]].
     assert(CompactRecords.parse(records(map number ws))=Some other)by(unfold CompactRecords.parse;rewrite E,(CompactRecords.read_library _ V);reflexivity);congruence. }
   assert(X:placed(map I.decoded rs)0(library_node file))by(rewrite Em;now exists []).
   assert(Frame:framed_region(map I.decoded rs)).
   { rewrite Em;apply every_record with(k:=Framing.library);apply framing_exact;exists(0+nodes(library_node file));rewrite <-(proj1(file_form file));apply(emit_parses _ (proj2(file_form file)) 0 []). }
   destruct(@RadixRAMJobCodes.compact_codes A w rs raw file ps (RadixRAMRequests.word c)(RadixRAMRequests.store src)(RadixRAMRequests.store env)(RadixRAMRequests.word z)
   (RadixRAMRequests.store hd)(RadixRAMRequestFlow.mark 0)(RadixRAMRequests.word a)o M U ltac:(lia)X(conj K KV))as(jobs&i&Run&Law&Safe&Cost).
   cbn[RadixRAMPrepared.named RadixRAMPrepared.ready graft place rename sub_graph sub_term map]in G;rewrite !RadixRAMRequestFlow.pr_store,!RadixRAMRequestFlow.pr_word,RadixRAMRequestFlow.pr_marks,RadixRAMRequestFlow.pr_indices in G.
   exists(assets raw jobs c src env z hd a o),(d+i);split;[eapply W.link;[exact G|exact Run]|split].
   + exists file,rs,raw,hd,c,src,env,z,a,jobs,ps;split;[exact Parse|split;[exact Scope|split;[exact Em|split]]].
     * constructor;try assumption;[lia|now split].
     * split;[exact Cw|split;[exact Cv|split;[exact Zw|split;[exact Zn|split;[exact Wa|split;[exact Bound|split;[exact Safe|split;[exact Law|split;[|reflexivity]]]]]]]]].
       intro D;rewrite <-map_map,Law;apply RadixRAMJobCodes.meanings.
   + fold q in Charge;clear -Charge Cost Bound;nia.
 - subst g;cbn[graft place rename sub_graph sub_term map]in G;exists(RadixRAMRequestFlow.rejecting o),(d+1);split;[eapply W.link;[exact G|apply W.one,W.firing;reflexivity]|split;[reflexivity|fold q in Charge;nia]]. Qed.
Print Assumptions compact_bank.
