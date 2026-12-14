From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetWords NetBits Framing RecordCodec CompactRecords RAMLayout RAMPlacement RAMFileLayout RAMCode TreeEncoding RAMScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeHost RadixRAMTreeSocket RadixRAMTreeIngress RadixRAMTreeActions RadixRAMTreeBoolean RadixRAMTreeReady RadixRAMTreeScalar RadixRAMTreeExecution RadixRAMTreeLoop RadixRAMTreeNames RadixRAMPreparedFacts RadixRAMRequestFlow RadixRAMSourceBank RadixOrdinaryJobAccess RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** The parser determines an ordered list of jobs.  A cast compares two
    class identifiers in fixed-width time, while an inline comparison
    is charged to its own target occurrence.  Summing these charges
    bounds the complete queue by the length of the original record bank. *)
Definition budget q w:=(2827+(100*100+3002)*9+4)*(q+1)*(w+1).
Theorem evaluated charge w ws t cl x m rows rr ids db next:
 let q:=length ws in let h:=Nat.log2_up q in let f:=RadixRAMPreparedFacts.generated_file cl in let ts:=RadixOrdinaryJobAccess.ts x f in let k:=RadixOrdinaryJobAccess.width w in let field:=RadixOrdinaryJobAccess.field w in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->NetWords.words t=map NetBits.stream ws++repeat Blank(2^h-q)->
 RadixBackendScope.accepted true ws=true->RAMScope.decode(records(map number ws))=Some cl->
 RadixOperandForest.logical x=library_node f->RadixBackendSyntax.width_ok w(@RadixOperandForest.drawing unit x)->
 RadixInternKeys.valid field m rows->Forall2(RadixInternKeys.has rows)(map(RadixInternKeys.encode field)ts)rr->
 RadixOrdinaryLookup.faithful ts field rows ids->RadixOrdinaryLookup.exact_names ts ids->RadixRAMBuild.registered field(RadixOrdinaryRecords.bank field ts)db->
 length next=field->number next=length(RadixOrdinaryRecords.bank field ts)->
 exists g n, RadixBackendWire.path RadixRAMTreeHost.pos(RadixRAMTreeHost.table charge)(RadixRAMTreeIngress.state t db(RadixOrdinaryJobAccess.aliases w x f)(RadixOrdinaryJobAccess.positions w x f rows))n n g /\n<=budget q w/\
 exists d,RadixBackendWire.path RadixRAMTreeHost.pos(RadixRAMTreeHost.table charge)g d d(RadixRAMTreeSocket.answer(RadixRAMTreeBoolean.accept ws)(var tt))/\d<=2+2*size g.
Proof.
 intros q h f ts k field Qw Wide Rg Cells Scope Decode Logic TreeW Intern Roll Same Named Reg Nx End.
 set(aliases:=RadixOrdinaryJobAccess.aliases w x f);set(positions:=RadixOrdinaryJobAccess.positions w x f rows);set(use:=@RadixRAMTreeLoop.ordinary unit(RadixRAMTreeLoop.store db)(RadixRAMTreeLoop.store aliases)(RadixRAMTreeLoop.store positions)).
 destruct(@RadixRAMTreeReady.tasks unit w ws t use(var tt)Qw Wide Rg Cells)as[g[d[Load[Ready Cost]]]];rewrite Scope in Ready.
 destruct Ready as(cl'&rs&raw&hd&count&src&env&zero&a&jobs&ps&DC&Em&U&M&Heads&Src&Len&Val&Zw&Zn&Aw&Keys&Home&Bound&Sizes&Tests&Layout&->);
 assert(cl'=cl)by congruence;subst cl';set(xs:=map RadixRAMTrie.I.decoded rs)in *;fold f in Em,Src,Len,Val,Keys,Layout.
 destruct(@RadixRAMTreeBoolean.claims ws cl rs jobs Scope Decode Em Layout Tests)as[Safe[Issued[Mass Yes]]].
 assert(Cap:length rs<2^w)by(unfold q in *;lia).
 assert(Inv:RadixRAMTreeScalar.banks w rs raw src hd ps f).
 { constructor;try assumption;try exact Src;change(RAMParents.framed_region xs);rewrite Em;apply RadixRAMTreeBoolean.emit_frame. }
 assert(Rows:2*RadixOrdinaryForest.count x<=2^k).
 { assert(M0:RadixOrdinaryForest.count x<=q)by(unfold RadixOrdinaryForest.count;rewrite Logic;exact(@RadixRAMTreeNames.length_nodes ws cl Decode)). unfold k,RadixOrdinaryJobAccess.width;cbn[Nat.pow];lia. }
 assert(Valid:RadixOrdinaryJobAccess.maintains xs w f x m rows ids db).
 { split;[exact Logic|];split;[rewrite Logic,Em;now exists []|];split;[apply RadixRAMTreeNames.legal|];split;[exact Rows|];eapply(@RadixOrdinaryJobAccess.tables unit w w f x m rows ids db);try eassumption;[apply RadixRAMTreeNames.legal|unfold RadixOrdinaryJobAccess.width;lia]. }
 set(o:=@var RadixRAMTreeHost.label unit tt);set(ret:=node(RadixRAMTreeLoop.New RadixRAMTreeLoop.Keep)[RadixRAMTreeLoop.word count;RadixRAMTreeLoop.store env;RadixRAMTreeLoop.word a;@var RadixRAMTreeLoop.label unit tt]).
 pose proof(@RadixOrdinaryLift.active _ _ unit unit RadixRAMTreeSocket.lp(fun _=>RadixRAMTreeSocket.close o)RadixRAMTreeLoop.pos RadixRAMTreeHost.pos RadixRAMTreeLoop.table(RadixRAMTreeHost.table charge)RadixRAMTreeSocket.loop_pos(RadixRAMTreeSocket.loop_hit charge)_ _ _ _ Load)as Prepare.
 destruct(@RadixRAMTreeActions.execute RadixRAMTreeHost.label RadixRAMTreeHost.pos(RadixRAMTreeHost.table charge)RadixRAMTreeSocket.lp RadixRAMTreeHost.ordinary RadixRAMTreeSocket.loop_pos(RadixRAMTreeSocket.loop_hit charge)(fun _=>eq_refl)(RadixRAMTreeHost.ordinary_hit charge)RadixRAMTreeIngress.cache_mem RadixRAMTreeIngress.cache_ord rs f x w m rows ids db raw src hd ps Em Cap Valid Inv unit(fun _=>RadixRAMTreeSocket.close o) jobs _ Safe Sizes Issued true ret)as[r[Checks Limit]].
 change(forallb(RadixRAMTreeExecution.meaning rs f)jobs=RadixRAMTreeBoolean.accept ws)in Yes;cbn[andb]in Checks;rewrite Yes in Checks.
 exists(RadixRAMTreeSocket.spent(RadixRAMTreeBoolean.accept ws)raw src hd count env a db aliases positions o),(d+(r+2));split.
 - unfold RadixRAMTreeIngress.state;rewrite <-RadixRAMTreeSocket.starts;eapply RadixBackendWire.link;[exact Prepare|];eapply RadixBackendWire.link;[exact Checks|apply RadixRAMTreeSocket.spend].
 - split;[unfold budget;fold q in Cost;unfold q in *;nia|apply RadixRAMTreeSocket.reclaim].
Qed.
Print Assumptions evaluated.
