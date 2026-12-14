From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetWords NetBits NetFrontRates PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactMachine RadixCompactAccum RadixCompactHandoffRun RadixCompactHandoffHost RadixCompactEntryFields RadixCompactAllocation RadixCompactStores RadixRAMCompactMeasured RadixRAMTreeEntry RadixRAMTreeRecode RadixRAMTreeReclaim RadixRAMTreeRuns RadixMasterSpace RadixMasterErase RadixStoreErase RadixPositiveSpace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition total {S A:Set}(ts:list(term S A)):=fold_right Nat.add 0(map agents ts).
Definition trie_mass t:=agents(@RadixRAMTrie.store unit t).
Definition word_mass x:=agents(@RadixRAMTrie.word unit x).
Lemma word_size {A:Set} x:agents(@RadixRAMTrie.word A x)=word_mass x.
Proof. unfold word_mass;induction x;[reflexivity|change(1+(agents(@RadixRAMTrie.word A x)+0)=1+(agents(@RadixRAMTrie.word unit x)+0));now rewrite IHx]. Qed.
Lemma store_size {A:Set} t:agents(@RadixRAMTrie.store A t)=trie_mass t.
Proof. induction t as[|[[id arg]e]|l L r R];unfold trie_mass in *;cbn[RadixRAMTrie.store RadixRAMTrie.payload agents map fold_right];[reflexivity|rewrite (word_size (A:=A) arg),(word_size (A:=A)e);reflexivity|now rewrite L,R]. Qed.
Lemma mass_store {S A:Set}(i:RadixRAMTrie.label->S)t:agents(rename i(@RadixRAMTrie.store A t))=trie_mass t.
Proof. rewrite count_ports;apply store_size. Qed.
Lemma mass_word {S A:Set}(i:RadixRAMTrie.label->S)x:agents(rename i(@RadixRAMTrie.word A x))=word_mass x.
Proof. rewrite count_ports;apply word_size. Qed.
(** The raw archive, ordinary naming tables, and compact-pool indexes come
    from three independently bounded physical preparations. *)
Definition raw_weight raw src heads env count height last:=trie_mass raw+trie_mass src+trie_mass heads+trie_mass env+word_mass count+word_mass height+word_mass last+1.
Definition ordinary_weight syn aliases sites:=trie_mass syn+trie_mass aliases+trie_mass sites.
Definition pool_weight pool origins slots:=trie_mass pool+trie_mass origins+trie_mass slots.
Section Controller.
Variable b:nat.
Local Abbreviation L:=(RadixCompactMachine.label b).
Local Abbreviation pos:=(@RadixCompactMachine.pos b). Local Abbreviation aux:=(@RadixCompactMachine.aux b).
Local Abbreviation tab:=(@RadixCompactMachine.table b). Local Abbreviation phase:=(@RadixCompactMachine.phase b).
Definition data s:=@RadixCompactMachine.jobs b(RadixCompactHost.native s).
Definition memory {U:Set}t:=rename data(@RadixRAMTrie.store U t).
Definition word {U:Set}w:=rename data(@RadixRAMTrie.word U w).
Definition marker {U:Set}:=rename(fun s=>@RadixCompactMachine.jobs b(RadixCompactHost.tree(RadixRAMTreeLoop.job s)))(@RadixRAMRequestFlow.mark U 0).
Lemma pol_jobs x:pos(@RadixCompactMachine.jobs b x)=RadixCompactHost.pos x. Proof. apply RadixCompactBase.right_pos. Qed.
Lemma aux_jobs x:aux(@RadixCompactMachine.jobs b x)=RadixCompactHost.aux x. Proof. apply RadixCompactBase.right_aux. Qed.
Lemma pol_data x:pos(data x)=RadixRAMTrie.pos x. Proof. unfold data;rewrite pol_jobs;apply RadixCompactHost.native_pos. Qed.
Lemma aux_data x:aux(data x)=RadixRAMTrie.aux x. Proof. unfold data;rewrite aux_jobs;apply RadixCompactHost.native_aux. Qed.
Lemma clean_memory {U:Set}t:RadixPositiveErase.owned pos aux 10(@memory U t)=true.
Proof. apply RadixStoreErase.weaken with(lim:=4);[lia|];eapply(@RadixStoreErase.lift _ _ _ data RadixRAMTrie.pos pos RadixRAMTrie.aux aux 4 _ pol_data aux_data);apply RadixStoreErase.trie. Qed.
Lemma clean_word {U:Set}t:RadixPositiveErase.owned pos aux 10(@word U t)=true.
Proof. apply RadixStoreErase.weaken with(lim:=4);[lia|];eapply(@RadixStoreErase.lift _ _ _ data RadixRAMTrie.pos pos RadixRAMTrie.aux aux 4 _ pol_data aux_data);apply RadixStoreErase.memory_word. Qed.
Lemma clean_mark {U:Set}:RadixPositiveErase.owned pos aux 10(@marker U)=true. Proof. apply RadixStoreErase.weaken with(lim:=4);[lia|];apply RadixStoreErase.leaf;[rewrite pol_jobs,RadixCompactHost.tree_pos|rewrite aux_jobs,RadixCompactHost.tree_aux];reflexivity. Qed.
Lemma phase_pos x:pos(phase x)=RadixCompactHandoffPorts.pos x.
Proof. apply RadixCompactHandoffHost.phase_pos,RadixCompactMachine.polarity. Qed.
Lemma collect x:pos x=true->aux x<=10->tab x(phase(RadixCompactHandoffPorts.gc RadixPositiveErase.Erase))=Some(RadixPositiveErase.template(fun z=>phase(RadixCompactHandoffPorts.gc z))(aux x)).
Proof. apply RadixCompactHandoffHost.collect. Qed.
Lemma restart:tab(phase(RadixCompactHandoffPorts.gc RadixPositiveErase.Done))(phase(RadixCompactHandoffPorts.gc RadixPositiveErase.Pending))=Some(RadixPositiveErase.restart(fun z=>phase(RadixCompactHandoffPorts.gc z))).
Proof. apply RadixCompactHandoffHost.restart. Qed.
Section Terminal.
Context {U:Set}.
Local Abbreviation ctl k:=(@RadixCompactHandoffRun.s L U phase k).
Variables (raw src heads syn aliases sites pool origins slots env:RadixRAMTrie.trie)(count height last:list bool).
(** The jobs and the three Finish fields remain live.  The marker belongs to
    the relocated parser alphabet and the empty word belongs to RAMTrie. *)
Definition residue:list(term L U):=[memory raw;memory src;memory heads;word count;memory pool;memory origins;memory slots;word [];memory env;word height;marker;word last;memory syn;memory aliases;memory sites].
Definition outer past front saved:=ctl RadixCompactHandoffPorts.Finish[past;front;saved].
Definition emitted jobs past front saved:=let ordinary:=ctl RadixCompactHandoffPorts.Ordinary[memory syn;memory aliases;memory sites]in let private_:=ctl RadixCompactHandoffPorts.Private[memory raw;memory src;memory heads;ordinary;word count;memory pool;memory origins;memory slots] in
 let carry:=ctl RadixCompactHandoffPorts.Carry[private_;memory env;word height;marker;word last]in equation(ctl RadixCompactHandoffPorts.Emitted[jobs;word [];carry])(outer past front saved).
Definition prepared jobs past front saved:=equation(node(@RadixCompactMachine.back b(@RadixCompactRelease.C b RadixCompactRelease.Jobs))[jobs])(outer past front saved).
Lemma owned:forallb(RadixPositiveErase.owned pos aux 10)residue=true.
Proof. cbn[residue forallb];repeat rewrite andb_true_iff;repeat first[split|reflexivity|apply clean_memory|apply clean_word|apply clean_mark]. Qed.
Theorem retire jobs past front saved:let n:=5+2*total residue in RadixBackendWire.path pos tab(emitted jobs past front saved)n n(prepared jobs past front saved).
Proof. intro n;exact(@RadixCompactHandoffRun.finish L U phase pos aux tab phase_pos(@RadixCompactMachine.handoff b)collect restart jobs(word[])(memory raw)(memory src)(memory heads)(memory syn)(memory aliases)(memory sites)(word count)(memory pool)(memory origins)(memory slots)(memory env)(word height)marker(word last)past front saved owned). Qed.
Lemma disposal_parts sz_r sz_s sz_hd sz_count sz_p sz_org sz_slots sz_bank sz_env sz_height sz_mark sz_payload sz_syn sz_alias sz_site sz_js sz_past sz_front sz_saved:
 (sz_r+(sz_s+(sz_hd+(sz_count+(sz_p+(sz_org+(sz_slots+(sz_bank+(sz_env+(sz_height+(sz_mark+(sz_payload+(sz_syn+(sz_alias+(sz_site+0)))))))))))))))<=
 (1+(sz_js+(sz_bank+((1+((1+(sz_r+(sz_s+(sz_hd+((1+(sz_syn+(sz_alias+(sz_site+0))))+(sz_count+(sz_p+(sz_org+(sz_slots+0)))))))))+(sz_env+(sz_height+(sz_mark+(sz_payload+0))))))+0))))+(1+(sz_past+(sz_front+(sz_saved+0)))).
Proof. lia. Qed.
Lemma spent_size jobs past front saved:total residue<=size(emitted jobs past front saved).
Proof. unfold emitted,residue,outer,RadixCompactHandoffRun.s,total;cbn[size agents fold_right map];apply disposal_parts. Qed.
Theorem charged (g:graph L U)d v jobs past front saved:NetPortDiscipline.legal aux g->RadixBackendWire.path pos tab g d v(emitted jobs past front saved)->exists z,RadixBackendWire.path pos tab g(d+z)(v+z)(prepared jobs past front saved)/\z<=5+2*(size g+RadixCompactMachine.bound b*v).
Proof. intros Leg Run;exists(5+2*total residue);split;[eapply RadixBackendWire.link;[exact Run|apply retire]|].
 pose proof(@RadixPositiveSpace.wire_size L pos aux tab(RadixCompactMachine.bound b)(@RadixCompactMachine.signature b)U _ _ _ _ Run Leg)as End;apply Nat.add_le_mono_l,Nat.mul_le_mono_l;eapply Nat.le_trans;[apply spent_size|exact End]. Qed.
Lemma exact_weight:total residue=1+raw_weight raw src heads env count height last+ordinary_weight syn aliases sites+pool_weight pool origins slots.
Proof. unfold total,residue,raw_weight,ordinary_weight,pool_weight,memory,word;cbn[map fold_right];rewrite !mass_store,!mass_word;change(agents(@marker U))with 1;change(word_mass [])with 1;lia. Qed.
End Terminal.
End Controller.
Print Assumptions retire.
Print Assumptions charged.

(** Each temporary table present at publication already belonged to one
    of three earlier graphs.  The bounds below exclude the catalog and
    the captured program stored behind the public continuation. *)
Lemma request_store t:agents(@RadixRAMRequests.store unit t)=trie_mass t.
Proof. unfold RadixRAMRequests.store,RadixRAMSpine.store,RadixRAMLocal.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !count_ports;reflexivity. Qed.
Lemma request_word k:agents(@RadixRAMRequests.word unit k)=word_mass k.
Proof. unfold RadixRAMRequests.word,RadixRAMSpine.word;rewrite !count_ports;unfold word_mass;induction k;[reflexivity|change(1+(agents(@RadixRAMBuild.word unit k)+0)=1+(agents(@RadixRAMTrie.word unit k)+0));now rewrite IHk]. Qed.
Lemma raw_weight_bound raw src heads env c h a js:
 raw_weight raw src heads env c h a<=size(RadixRAMCompactRequests.assets raw js c src env h heads a(var tt)).
Proof. unfold raw_weight,RadixRAMCompactRequests.assets,RadixRAMRequestFlow.assets,RadixRAMRequestFlow.output;cbn [size agents fold_right map];rewrite !request_store,!request_word;change(agents(@RadixRAMRequestFlow.mark unit 0))with 1;lia. Qed.
Lemma balanced_area w ws t:let q:=length ws in let h:=Nat.log2_up q in Forall(fun xs:list bool=>length xs=w)ws->NetWords.regular h t->NetWords.words t=map NetBits.stream ws++repeat NetWords.Blank(2^h-q)->
 NetPortDiscipline.legal RadixRAMRequests.aux(@RadixRAMRequestFlow.input unit false t(var tt))/\size(@RadixRAMRequestFlow.input unit false t(var tt))<=50*(q+1)*(w+2).
Proof. intros q h Width Rg Rows;rewrite RadixRAMTreeEntry.raw_input;unfold RadixRAMTreeEntry.entry.
 pose proof(@RadixRAMTreeRecode.skeleton h t Rg)as Mass;rewrite Rows,RadixRAMTreeRecode.heap_app,(@RadixRAMTreeRecode.heap_words w ws Width),RadixRAMTreeRecode.heap_blanks in Mass;pose proof(padded_capacity q)as Cap;fold h in Cap;fold q in Mass.
 split;[split;[exact I|]|].
 - change((term_arity RadixRAMRequests.aux(@RadixRAMTreeEntry.literal unit t)&&true)&&true=true);rewrite !andb_true_r;unfold RadixRAMTreeEntry.literal;apply RadixCompactAllocation.data_shape;intros [];reflexivity.
 - change(1+(agents(@RadixRAMTreeEntry.literal unit t)+0)+11<=50*(q+1)*(w+2));pose proof(@RadixCompactAllocation.data_mass _ unit(fun s=>RadixRAMTreeEntry.mem(RadixRAMTrie.I.hd s))t)as Bound;change(agents(@RadixRAMTreeEntry.literal unit t)<=3*NetWords.agents t+1)in Bound.
 clear -Bound Mass Cap.
 nia. Qed.
Lemma raw_allocated w ws t raw src heads env c h a js d:let q:=length ws in let height:=Nat.log2_up q in
 Forall(fun xs:list bool=>length xs=w)ws->NetWords.regular height t->NetWords.words t=map NetBits.stream ws++repeat NetWords.Blank(2^height-q)->
 RadixBackendWire.path RadixRAMRequests.pos RadixRAMRequests.table(@RadixRAMRequestFlow.input unit false t(var tt))d d(RadixRAMCompactRequests.assets raw js c src env h heads a(var tt))->
 raw_weight raw src heads env c h a<=50*(q+1)*(w+2)+20*d.
Proof. intros q height Width Rg Rows Run;destruct(@balanced_area w ws t Width Rg Rows)as[Legal Mass];pose proof(@RadixPositiveSpace.wire_size _ RadixRAMRequests.pos RadixRAMRequests.aux RadixRAMRequests.table 20 RadixRAMRequests.signature unit _ _ _ _ Run Legal)as V;pose proof(@raw_weight_bound raw src heads env c h a js);lia. Qed.
Lemma room_three {T A:Set}(lhs:term T A)s a b c d e f:
 agents a+agents b+agents c<=size(equation lhs(node s[a;b;c;d;e;f])).
Proof. cbn[size agents fold_right map];lia. Qed.
Lemma ordinary_allocated k x lib t m rows rr db next:
 ordinary_weight db(RadixOrdinaryDirectory.database k x lib)(RadixPositionTable.position_db(S(S k))rows(RadixOrdinaryNames.trees lib x))
 <=size(RadixCompactEntryFields.bank k x lib t m rows rr db next).
Proof. unfold ordinary_weight,RadixCompactEntryFields.bank,RadixOrdinaryRawBackend.result;cbn beta zeta;
 eapply Nat.le_trans;[|apply room_three];unfold RadixOrdinaryRawBackend.left,RadixOrdinaryRawBackend.right,RadixOrdinaryRawRun.raw_db,RadixRAMBuild.store,RadixOrdinaryIndex.db,RadixPositionScan.store;rewrite !count_ports;apply Nat.le_refl. Qed.
Lemma nth_weight {T A:Set}(xs:list(term T A))n(d:A):agents(nth n xs(var d))<=total xs.
Proof. revert n;induction xs as[|x xs IH];intros[|n];cbn[nth total fold_right map agents];[lia|lia|lia|specialize(IH n);unfold total in IH;lia]. Qed.
Lemma child_weight b n (t:term(RadixParkHost.label b)unit):agents(RadixParkSource.child n t)<=agents t.
Proof. destruct t as[u|s xs];[reflexivity|cbn[RadixParkSource.child agents];eapply Nat.le_trans;[apply nth_weight|unfold total;lia]]. Qed.
(** The physical launch already contains the pool, origin and position tries
    inside its parked record.  Selecting children costs no space here. *)
Lemma parked_weight b q lib m rs rr bank:let k:=3+NetBits.width(S b)q in let p:=RadixIndexWiring.arg(RadixParkSource.data b q lib m rs rr bank)11 in
 agents p<=size(RadixMasterSocket.launch b q lib m rs rr bank).
Proof. intros k p;change(agents(rename(fun s=>@RadixParkHost.old b(@RadixFinalPorts.Old b s))(rename(@RadixIndexHost.source b)(RadixMasterSocket.parked b k lib m rs rr bank)))<=size(RadixMasterSocket.launch b q lib m rs rr bank));
 rewrite !count_ports;eapply Nat.le_trans with(m:=agents(RadixMasterSocket.keep b k lib m rs rr bank)).
 - unfold RadixMasterSocket.keep,RadixMasterHeader.kept;cbn[RadixMasterFeed.c agents fold_right map];lia.
 - unfold RadixMasterSocket.launch;cbn zeta;fold k;eapply Nat.le_trans;[|apply RadixMasterErase.launch_parts];apply Nat.le_add_l. Qed.
Theorem pool_allocated b q lib m rs rr bank:let k:=3+NetBits.width(S b)q in let f:=5+NetBits.width(S b)q in
 pool_weight(RadixPoolDirectory.store_for k lib)(RadixPositionTable.origin_db k lib)(RadixPositionTable.position_db f rs(RadixJointBounds.forest lib))<=3*size(RadixMasterSocket.launch b q lib m rs rr bank).
Proof. intros k f;set(st:=RadixParkSource.data b q lib m rs rr bank);set(d:=RadixParkSource.source st);
 set(s:=RadixIndexWiring.arg st 11);assert(Project:agents(RadixParkOpen.pool d)+agents(RadixParkOpen.origin_db d)+agents(RadixParkOpen.position_db d)<=3*agents s).
 { change(agents(RadixParkSource.child 0(RadixParkSource.child 2(RadixParkSource.child 9 s)))+agents(RadixParkSource.child 0 s)+agents(RadixParkSource.child 2 s)<=3*agents s).
   assert(Sum:forall n a b c, a<=n->b<=n->c<=n->a+b+c<=3*n)by(intros;lia);apply Sum;[|apply child_weight|apply child_weight].
   eapply Nat.le_trans;[apply child_weight|];eapply Nat.le_trans;[apply child_weight|apply child_weight]. }
 unfold d,st in Project;rewrite RadixCompactStores.pool,RadixCompactStores.origins,RadixCompactStores.positions in Project;unfold RadixCompactStores.store in Project;rewrite !mass_store in Project.
 eapply Nat.le_trans;[exact Project|apply Nat.mul_le_mono_l];apply parked_weight. Qed.
Print Assumptions raw_allocated.
Print Assumptions ordinary_allocated.
Print Assumptions pool_allocated.
Lemma grouped_rate q w d a o p cap:
 d<=2100*(q+1)*(w+1)->a<=50*(q+1)*(w+2)+20*d->o<=20000*(q+1)*(5+w)->p<=3*cap->
 5+2*(1+a+o+p)<=7+2*((630*100)*(q+1)*(5+w)+3*cap).
Proof. intros D A O P;set(Q:=q+1)in *;assert(F:Q*(w+1)<=Q*(5+w))by(apply Nat.mul_le_mono_l;lia);assert(G:Q*(w+2)<=Q*(5+w))by(apply Nat.mul_le_mono_l;lia).
 replace 20000 with (200*100) in O by reflexivity.
 rewrite <-Nat.mul_assoc in D,A,O;rewrite <-!Nat.mul_assoc;set(K:=Q*(5+w))in *.
 lia. Qed.
Lemma field_rate b ws : Forall(fun xs:list bool=>length xs=NetBits.width(S b)(length ws))ws->
 let q:=length ws in let w:=NetBits.width(S b)q in (q+1)*(5+w)<=(S b+10)*(length(concat ws)+2).
Proof. intros Width q w;pose proof(length_uniform _ ws Width)as Len;fold q w in Len;assert(P:0<w)by(unfold w,NetBits.width;pose proof(exponent_pos q);nia).
 destruct q as[|q];[assert(w=S b)by(unfold w,NetBits.width,exponent;change(S b*1=S b);lia);nia|nia]. Qed.
Definition release_rate b:=7+2*((630*100)*(S b+10)+3*(b+10+(24+S b)*(13*2800+5000*(S b)+4000))).
Lemma serial_rate b ws: Forall(fun xs:list bool=>length xs=NetBits.width(S b)(length ws))ws->
 7+2*((630*100)*(length ws+1)*(5+NetBits.width(S b)(length ws))+3*RadixMasterSpace.raw_cap b(length(concat ws)))<=release_rate b*(length(concat ws)+2).
Proof. intro Width;pose proof(@field_rate b ws Width)as W;set(n:=length(concat ws))in *;set(q:=length ws)in *;set(w:=NetBits.width(S b)q)in *;set(k:=(24+S b)*(13*2800+5000*(S b)+4000)).
 assert(C:RadixMasterSpace.raw_cap b n<=(b+10+k)*(n+2)).
 { unfold RadixMasterSpace.raw_cap;rewrite Nat.mul_assoc;fold k;clearbody k;nia. }
 unfold release_rate;fold k;clearbody k;set(z:=630*100).
 rewrite <-Nat.mul_assoc.
 eapply Nat.le_trans with(m:=7+2*(z*((S b+10)*(n+2))+3*((b+10+k)*(n+2)))).
 - apply Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.add_le_mono;[apply Nat.mul_le_mono_l,W|apply Nat.mul_le_mono_l,C].
 - set(s:=S b+10);set(t:=b+10+k);clearbody s t z;nia. Qed.
Section File.
Variable b:nat.
Local Abbreviation L:=(RadixCompactMachine.label b).
Theorem prepared_retire {U:Set} ws t lib x input_m input_rows input_rr m rows rr db next raw src heads env c h a js d (jobs past front saved:term L U):
 let q:=length ws in let w:=NetBits.width(S b)q in let k:=3+w in let field:=5+w in let ht:=Nat.log2_up q in
 let alias:=RadixOrdinaryDirectory.database k x lib in let site:=RadixPositionTable.position_db field rows(RadixOrdinaryNames.trees lib x)in
 let pool:=RadixPoolDirectory.store_for k lib in let origin:=RadixPositionTable.origin_db k lib in let slot:=RadixPositionTable.position_db field input_rows(RadixJointBounds.forest lib)in
 Forall(fun xs:list bool=>length xs=w)ws->NetWords.regular ht t->NetWords.words t=map NetBits.stream ws++repeat NetWords.Blank(2^ht-q)->
 RadixBackendWire.path RadixRAMRequests.pos RadixRAMRequests.table(@RadixRAMRequestFlow.input unit false t(var tt))d d(RadixRAMCompactRequests.assets raw js c src env h heads a(var tt))->d<=2100*(q+1)*(w+1)->
 size(RadixCompactEntryFields.bank k x lib t m rows rr db next)<=20000*(q+1)*field->
 size(RadixMasterSocket.launch b q lib input_m input_rows input_rr t)<=RadixMasterSpace.raw_cap b(length(concat ws))->
 exists n,RadixBackendWire.path (@RadixCompactMachine.pos b)(@RadixCompactMachine.table b)
 (@emitted b U raw src heads db alias site pool origin slot env c h a jobs past front saved)n n(@prepared b U jobs past front saved) /\
 n<=7+2*((630*100)*(q+1)*field+3*RadixMasterSpace.raw_cap b(length(concat ws))).
Proof.
 intros q w k field ht alias site pool origin slot Width Rg Rows Run Cost O P.
 exists(5+2*total(@residue b U raw src heads db alias site pool origin slot env c h a)).
 split;[apply retire|rewrite exact_weight;eapply grouped_rate;[exact Cost|exact(@raw_allocated w ws t raw src heads env c h a js d Width Rg Rows Run)| |]].
 - eapply Nat.le_trans;[apply(@ordinary_allocated k x lib t m rows rr db next)|exact O].
 - eapply Nat.le_trans;[apply(@pool_allocated b q lib input_m input_rows input_rr t)|apply Nat.mul_le_mono_l,P].
Qed.
End File.
Print Assumptions prepared_retire.
Section Output.
Variable b:nat.
Local Abbreviation L:=(RadixCompactMachine.label b).
Local Abbreviation j:=(@RadixCompactMachine.jobs b).
Definition mw {A:Set} x:=rename RadixCompactHost.native(@RadixRAMTrie.word A x).
Definition mt {A:Set} t:=rename RadixCompactHost.native(@RadixRAMTrie.store A t).
Definition mm {A:Set}:=rename(fun s=>RadixCompactHost.tree(RadixRAMTreeLoop.job s))(@RadixRAMRequestFlow.mark A 0).
Lemma live_word {A U:Set}(sub:A->term L U)x:sub_term sub(rename j(@mw A x))=@word b U x.
Proof. unfold mw,word;rewrite !rename_twice;apply RadixCompactStores.literal_word. Qed.
Lemma live_store {A U:Set}(sub:A->term L U)t:sub_term sub(rename j(@mt A t))=@memory b U t.
Proof. unfold mt,memory;rewrite !rename_twice;apply RadixCompactStores.literal_store. Qed.
Theorem live {A U:Set}(sub:A->term L U)(o:term RadixCompactHost.label A)(jobs:term RadixCompactHost.label A) raw src hd syn alias site pool org slots env c h a past front saved:
 sub_term sub(rename j o)= @outer b U past front saved->
 graft j sub(@RadixCompactAccum.exited RadixCompactHost.label RadixCompactHost.stage A(mt raw)(mt src)(mt hd)
 (node(RadixCompactHost.tree(RadixRAMTreeLoop.New RadixRAMTreeLoop.Ordinary))[mt syn;mt alias;mt site])(mw c)(mt pool)(mt org)(mt slots)(mw [])(mt env)(mw h)mm(mw a)jobs o)=
 @emitted b U raw src hd syn alias site pool org slots env c h a(sub_term sub(rename j jobs))past front saved.
Proof. intros Out;unfold RadixCompactAccum.exited,RadixCompactAccum.priv,RadixCompactAccum.c,emitted,RadixCompactHandoffRun.s;cbn[graft place rename sub_graph sub_term map].
 rewrite !live_store,!live_word.
 f_equal;exact Out. Qed.
End Output.
Print Assumptions live.
