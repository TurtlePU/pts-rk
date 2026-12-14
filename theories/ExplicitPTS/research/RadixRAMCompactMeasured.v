From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations ClosedTarget Paths CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require RadixRAMCompactItems RadixRAMCompactRequests RadixRAMTreeFacts RadixRAMTreeScalar.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition measured {A:Set} w ws(o:term RadixRAMRequests.label A) g:=if S.accepted false ws then
 exists file rs raw hd c src env h a jobs ps items,let xs:=map I.decoded rs in
 CompactRecords.parse(records(map number ws))=Some file /\scoped_file file=true /\xs=emit 0(library_node file)[] /\RadixRAMTreeScalar.banks w rs raw src hd ps file /\
 length c=w /\number c=entries file /\length h=w /\number h=0 /\length a<=w /\length rs<=length ws /\ Forall(RadixRAMRequests.valid_job w)jobs /\
 Forall2(fun j s=>RadixRAMRequests.map_job number j=RadixRAMCompactItems.job s)jobs items /\
 Forall(RadixRAMCompactItems.safe xs file)items /\RadixRAMCompactItems.total items<=10*length ws /\
 items=RadixRAMCompactItems.file_items xs 0 file /\g=RadixRAMCompactRequests.assets raw jobs c src env h hd a o
 else g=RadixRAMRequestFlow.rejecting o.
Theorem compact_bank {A:Set} w ws t(o:term RadixRAMRequests.label A):let q:=length ws in let h:=Nat.log2_up q in q<2^w->Forall(fun x:list bool=>length x=w)ws->
 regular h t->NetWords.words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path RadixRAMRequests.pos RadixRAMRequests.table(RadixRAMRequestFlow.input false t o)d d g /\measured w ws o g/\d<=2100*(q+1)*(w+1).
Proof. intros q h Q Width Reg Contents;destruct(@RadixRAMCompactRequests.compact_bank A w ws t o Q Width Reg Contents)as[g[d[P[Data Cost]]]];exists g,d;split;[exact P|split;[|exact Cost]].
 unfold RadixRAMCompactRequests.answer in Data;unfold measured;destruct(S.accepted false ws);[|exact Data].
 destruct Data as(file&rs&raw&hd&c&src&env&z&a&jobs&ps&Parse&Scope&Em&B&Cw&Cv&Zw&Zn&Wa&N&Safe&Codes&Law&Out).
 set(xs:=map I.decoded rs)in *;set(items:=RadixRAMCompactItems.file_items xs 0 file).
 assert(X:placed xs 0(library_node file))by(rewrite Em;now exists []).
 assert(M:Forall2(fun j s=>RadixRAMRequests.map_job number j=RadixRAMCompactItems.job s) jobs items)
 by(apply RadixRAMTreeFacts.paired;rewrite Codes;apply eq_sym,RadixRAMCompactItems.file_jobs,X).
 assert(S0:Forall(RadixRAMCompactItems.safe xs file)items)by(apply RadixRAMCompactItems.file_safe;[exact(RadixRAMTreeScalar.framed B)|exact X|exact Scope]).
 assert(Size:RadixRAMCompactItems.total items<=10*length ws).
 { pose proof(f_equal (@length Framing.record)Em)as K;unfold xs in K;rewrite length_map,emitted_size in K;cbn[length]in K;pose proof(@RadixRAMCompactItems.file_cost xs file 0)as T;fold items in T;lia. }
 exists file,rs,raw,hd,c,src,env,z,a,jobs,ps,items;repeat first[assumption|split|reflexivity]. Qed.
Print Assumptions compact_bank.
