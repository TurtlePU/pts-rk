From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector ClosedTarget CompactMachine CompactScope CompactRecords RAMLayout RAMPlacement RAMFileLayout RAMDeclarations FileBindings RecordRequests RecordContents RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactOrdinaryBorrow RadixCompactCatalogJob RadixCompactSharedSite RadixCompactSharedRead RadixCompactClassify RadixCompactHostWords RadixCompactGuardMeaning RadixCompactAccum RadixRAMCompactMeasured RadixRAMTreeFacts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation H:=RadixCompactHost.label. Local Notation stage:=RadixCompactHost.stage. Local Notation word:=RadixCompactHostWords.word. Local Notation store:=RadixCompactHostWords.store.
Local Notation pos:=RadixCompactHost.pos. Local Notation tab:=RadixCompactHost.table.
Section File.
Variable cap:nat.
Variables(rs:list RadixRAMTrie.I.entry)(lib:library)(x:RadixOperandForest.ast)(w:nat)(m:RadixRAMTrie.trie)(rows:list RadixInternKeys.row)(ids:list(list bool))(syn raw src hd:RadixRAMTrie.trie)(ps:list(list bool)).
Variables(jm:RadixRAMTrie.trie)(rr:list RadixInternKeys.row)(ii:list(list bool))(cword:list bool).
Let xs:=map RadixBackendIndexed.decoded rs. Let k:=S(S(S w)). Let f:=S(S k). Let ts:=RadixJointBounds.forest lib.
Hypotheses(original:xs=emit 0(library_node lib)[])(scoped:scoped_file lib=true)(live:RadixOrdinaryJobAccess.maintains xs w lib x m rows ids syn)(bank:RadixRAMTreeScalar.banks w rs raw src hd ps lib)
 (space:2*RadixArgumentLayout.lib_size lib<=2^k)(valid:RadixInternKeys.valid f jm rr)(names:Forall2(RadixInternKeys.has rr)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ii)(width:length cword=w)(count:number cword=CompactScope.entries lib).
Context {U:Set}.
Let pool:=@store U(RadixPoolDirectory.store_for k lib). Let org:=@store U(RadixPositionTable.origin_db k lib). Let slots:=@store U(RadixPositionTable.position_db f rr ts).
Let ord:=node(RadixCompactHost.tree(RadixRAMTreeLoop.New RadixRAMTreeLoop.Ordinary))[store syn;store(RadixOrdinaryJobAccess.aliases w x lib);store(RadixOrdinaryJobAccess.positions w x lib rows)]:term H U.
Let issued j r:=RadixCompactRowIssued.matches(RadixOperands.file_operands lib)f rr(RadixCompactGuardMeaning.meaning xs lib j)r.
(** A shared use names a declaration and gives the address of its argument
    proof. The first lookup locates the declared product domain. Its source
    descriptor then selects a rank test, a comparison against that closed
    domain, or a beta request carrying the two operand slots and argument class. *)
Theorem execute site id p c:RadixRAMCompactItems.safe xs lib(RadixRAMCompactItems.shared(number site)(number id)(number p)c)->RadixRAMRequests.valid_job w(RadixRAMRequests.shared site id p)->
 RadixCompactAccum.exec stage(fun b=>RadixCompactHost.row(RadixPoolEmit.Applied b))pos(tab cap)word(store raw)(store src)(store hd)ord(word cword)pool org slots f issued ((200*100)*(w+1))(RadixRAMRequests.shared site id p)(RadixRAMCompactItems.shared(number site)(number id)(number p)c).
Proof. cbn[RadixRAMCompactItems.safe];intros[Limit[Good[_ Owner]]]Sizes rest acc o;inversion Sizes as[|? ? Site T];inversion T as[|? ? Id T1];inversion T1 as[|? ? P _];clear Sizes T T1.
 pose proof(RadixRAMTreeScalar.capacity bank)as Cap;destruct(@RadixRAMCompactScalarRun.location w rs p c lib Good Cap P)as[Pw Pv];destruct(@RadixRAMTreeScalar.address w rs site _ Cap Site Owner)as[Sw Sv];
 assert(Iw:length id=w)by(apply(proj2 Id);pose proof(NetALU.word_range cword);rewrite width in *;lia);set(q:=statement_address xs 0(number cword)(number id));
 destruct(@RadixCompactSharedSite.lookup w rs lib cword id original scoped count ltac:(lia)Cap)as[ty[Sroot Fields]];change(placed xs q(raw_node ty))in Sroot;change(RadixCompactSharedSite.body w xs lib q(RadixCompactDomainRun.domain w q ty))in Fields;
 set(office:=@RadixCompactSharedRead.office U);set(frame:=RadixCompactSharedRead.classify ord pool org slots cword acc rest o);
 set(after:=RadixCompactSharedRead.after pool org slots cword acc rest o);set(run:=RadixCompactSharedRead.run raw src hd ord pool org slots cword o);
 destruct(@RadixCompactSharedRead.lookup cap U raw src hd ord pool org slots cword acc rest o w rs site id p ty(RadixRAMTreeScalar.registered bank)(RadixRAMTreeScalar.uniform bank)width Iw Cap ltac:(lia)Sroot)as[i[Start Charge]];change(RadixBackendWire.path pos(tab cap)(run(office RadixCompactListRules.SharedJob[word site;word id;word p;rest])acc)i i(RadixCompactSharedRead.reply raw src hd ord pool org slots cword acc rest o(RadixCompactDomainRun.domain w q ty)p))in Start;
 destruct(RadixCompactDomainRun.domain w q ty)as[d|]eqn:How.
 2:{cbn[RadixCompactSharedSite.body]in Fields;exists(RadixFileDemands.Guarded false),(i+(1+(1+length p)));split.
 - apply RadixCompactGuardMeaning.absent;unfold q in Fields;rewrite count in Fields;exact Fields.
 - split;[eapply RadixBackendWire.link;[exact Start|apply RadixCompactSharedRead.absent]|cbn[RadixRAMCompactItems.weight];nia]. }
 destruct Fields as[t[Pi[Num[Ds[Dw[SiteD[Placed Closed]]]]]]];assert(Pi':is_pi xs(statement_pos(RadixRAMTreeFacts.dtab xs lib)(number id))=true)by(unfold q in Pi;rewrite count in Pi;exact Pi);
 assert(Num':number d=child xs(statement_pos(RadixRAMTreeFacts.dtab xs lib)(number id))0)by(unfold q in Num;rewrite count in Num;exact Num);
 destruct(@RadixCompactClassify.read cap U w rs raw src hd ps lib bank ord pool org slots cword acc rest o c p d Good P)as[g[j[Read[Wide[Law Fee]]]]];change(RadixRAMSource.read_desc(number p)g=source xs(RadixRAMTreeFacts.dtab xs lib)(number p))in Law;
 assert(Prefix:RadixBackendWire.path pos(tab cap)(run(office RadixCompactListRules.SharedJob[word site;word id;word p;rest])acc)(i+(1+j))(i+(1+j))(RadixCompactClassify.seen raw src hd ord pool org slots cword acc rest o g p d))by(eapply RadixBackendWire.link;[exact Start|eapply RadixBackendWire.link;[apply RadixCompactSharedRead.present|exact Read]]);
 unfold RadixCompactClassify.seen in Prefix;destruct(RadixRAMDispatch.simple(RadixRAMSource.shape g))eqn:S0.
 - destruct(@RadixCompactClassify.number_rank cap U w rs raw src hd ps lib bank ord pool org slots cword acc rest o c p d t g Good Placed P Ds Law S0)as[n[Compare K]];
   set(b:=RadixRAMTreeExecution.wants rs lib p(RadixRAMDispatch.single d));exists(RadixFileDemands.Guarded b),((i+(1+j))+(n+2));split.
   + eapply RadixCompactGuardMeaning.shared;[exact Pi'|exact Num'|exact Law|intro B;rewrite B in S0;discriminate].
   + split;[eapply RadixBackendWire.link;[exact Prefix|eapply RadixBackendWire.link;[exact Compare|apply RadixCompactSharedRead.simple]]|cbn[RadixRAMCompactItems.weight];nia].
 - assert(Which:{RadixRAMSource.shape g=RadixRAMSource.Applied}+{RadixRAMSource.shape g<>RadixRAMSource.Applied})by(destruct(RadixRAMSource.shape g);intuition discriminate);destruct Which as[Tag|Other].
   2:{destruct(@RadixCompactOrdinaryBorrow.closed_target cap rs lib x w m rows ids syn raw src hd original Cap live U p c g d t after Good Wide Law S0 Other P Ds Placed Closed)as[n[Cmp K]];
   set(b:=RadixRAMTreeExecution.wants rs lib p(RadixRAMDispatch.single d));exists(RadixFileDemands.Guarded b),((i+(1+j))+(1+(n+1)));split;
   [eapply RadixCompactGuardMeaning.shared;[exact Pi'|exact Num'|exact Law|exact Other]|split;[eapply RadixBackendWire.link;[exact Prefix|eapply RadixBackendWire.link;[apply RadixCompactClassify.pass;exact Other|eapply RadixBackendWire.link;[unfold RadixCompactClassify.field,RadixCompactSharedRead.office;rewrite RadixCompactClassify.label_eq;exact Cmp|apply RadixCompactSharedRead.finish]]]|cbn[RadixRAMCompactItems.weight];nia]]. }
   rewrite Tag in Prefix;
   assert(Fmt:length(RadixRAMSource.first g)=w /\length(RadixRAMSource.second g)=w)by(unfold RadixRAMSource.width in Wide;rewrite Tag in Wide;tauto);
   assert(Src:source xs(RadixRAMTreeFacts.dtab xs lib)(number p)=applied(raw_at(number(RadixRAMSource.first g)))(erased_at(number(RadixRAMSource.second g))))by(rewrite <-Law;unfold RadixRAMSource.read_desc;now rewrite Tag);
   destruct(@RadixCompactCatalogJob.emit_row cap U w rs raw src hd lib jm rr ii ord cword acc rest o original scoped space(proj1(proj2(proj2 live)))valid names c site id p(RadixRAMSource.first g)(RadixRAMSource.second g)d Good Src Pi' Num' SiteD Pw(proj1 Fmt)(proj2 Fmt)Dw)as[r[n[Meaning[Cmp K]]]];
   exists r,((i+(1+j))+n);split;[exact Meaning|split;[eapply RadixBackendWire.link;[exact Prefix|exact Cmp]|cbn[RadixRAMCompactItems.weight];unfold f,k in K;nia]]. Qed.
End File.
Print Assumptions execute.
