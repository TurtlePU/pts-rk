From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixRAMRankAnswer RadixRAMRequests RadixRAMSpine RadixRAMPrepared RadixRAMRankEval RadixRAMRankAccess RadixRAMRankWords RadixRAMHeads RadixRAMSourceBank RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTreeSerial RadixRAMTreeWidth RadixRAMTreeReclaim RadixRAMTreeLoop RadixRAMTreeRuns RadixRAMDispatch RadixRAMBindings RadixRAMTrie RadixPositiveErase RadixPoolMerge RadixOrdinaryRawHost RadixOrdinaryFinalHost RadixOrdinaryHost RadixPoolHost RadixPositionPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Arguments RadixPoolMerge.L {_ _} _.
Local Arguments RadixPoolMerge.R {_ _} _.
Definition a x:=RadixRAMTreeSerial.Core(RadixRAMTreeWidth.Old(RadixOrdinaryRawHost.before(RadixOrdinaryRawHost.to_left(RadixOrdinaryRawHost.M x)))).
Definition b x:=RadixRAMTreeReclaim.trie x.
Definition av x:=match x with RadixRAMTreeSerial.Core(RadixRAMTreeWidth.Old(RadixOrdinaryRawHost.K(RadixPoolMerge.L(RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.K(RadixPoolHost.K(RadixPositionPorts.Mem m)))))))=>Some m|_=>None end.
Definition bv x:=match x with RadixRAMTreeReclaim.Old(RadixPositiveErase.Old(RadixRAMTreeLoop.Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(m))))))))))))))))))))))))))))))))))=>Some m|_=>None end.
Lemma ra x:av(a x)=Some x. Proof. reflexivity. Qed.
Lemma rb x:bv(b x)=Some x. Proof. reflexivity. Qed.
Lemma ia x m:av x=Some m->a m=x.
Proof. unfold av;intro K;repeat match type of K with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;injection K as <-;reflexivity. Qed.
Lemma ib x m:bv x=Some m->b m=x.
Proof. unfold bv;intro K;repeat match type of K with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;injection K as <-;reflexivity. Qed.
Definition lab:=RadixPoolMerge.label RadixRAMTreeSerial.host RadixRAMTreeReclaim.label.
Definition left:=@RadixPoolMerge.L RadixRAMTreeSerial.host RadixRAMTreeReclaim.label. Definition right:=RadixPoolMerge.joinr a bv.
Definition pos:=RadixPoolMerge.pos RadixRAMTreeSerial.positive RadixRAMTreeReclaim.pos. Definition aux:=RadixPoolMerge.aux RadixRAMTreeSerial.arity RadixRAMTreeReclaim.aux.
Definition table c:=RadixPoolMerge.table a b av bv(RadixRAMTreeSerial.rules c)RadixRAMTreeReclaim.table.
Lemma atable c x y:RadixRAMTreeSerial.rules c(a x)(a y)=option_map(place a)(RadixRAMTrie.table x y).
Proof. unfold a;cbn[RadixRAMTreeSerial.rules];rewrite RadixRAMTreeWidth.inherited.
 assert(K:RadixOrdinaryRawHost.table(RadixOrdinaryRawHost.before(RadixOrdinaryRawHost.to_left(RadixOrdinaryRawHost.M x)))(RadixOrdinaryRawHost.before(RadixOrdinaryRawHost.to_left(RadixOrdinaryRawHost.M y)))=option_map(place(fun z=>RadixOrdinaryRawHost.before(RadixOrdinaryRawHost.to_left(RadixOrdinaryRawHost.M z))))(RadixRAMTrie.table x y)).
 { change(match option_map(place RadixOrdinaryRawHost.l)(RadixOrdinaryFinalHost.table(RadixOrdinaryRawHost.to_left(RadixOrdinaryRawHost.M x))(RadixOrdinaryRawHost.to_left(RadixOrdinaryRawHost.M y)))with Some g=>Some(place RadixOrdinaryRawHost.K g)|None=>None end=option_map(place(fun z=>RadixOrdinaryRawHost.before(RadixOrdinaryRawHost.to_left(RadixOrdinaryRawHost.M z))))(RadixRAMTrie.table x y));rewrite RadixOrdinaryRawHost.lrules;cbn[RadixOrdinaryRawHost.common_table];destruct(RadixRAMTrie.table x y);[cbn[option_map];now rewrite !place_twice|reflexivity]. }
 rewrite K;destruct(RadixRAMTrie.table x y);[cbn[option_map];now rewrite !place_twice|reflexivity]. Qed.
Lemma btable x y:RadixRAMTreeReclaim.table(b x)(b y)=option_map(place b)(RadixRAMTrie.table x y).
Proof. unfold b,RadixRAMTreeReclaim.trie;rewrite RadixRAMTreeReclaim.base_rules,RadixRAMTreeLoop.inherited,RadixRAMDispatch.bnd_rules,RadixRAMBindings.tr_rules;destruct(RadixRAMTrie.table x y);[cbn[option_map];now rewrite !place_twice|reflexivity]. Qed.
Lemma left_rules c p n:table c(left p)(left n)=option_map(place left)(RadixRAMTreeSerial.rules c p n). Proof. reflexivity. Qed.
Lemma right_rules c p n:table c(right p)(right n)=option_map(place right)(RadixRAMTreeReclaim.table p n).
Proof. apply(@RadixPoolMerge.right_table _ _ _ a b av bv ra rb ib _ _ RadixRAMTrie.table(atable c)btable). Qed.
Lemma right_pos s:pos(right s)=RadixRAMTreeReclaim.pos s. Proof. apply(@RadixPoolMerge.pol_r _ _ _ a b bv ib RadixRAMTreeSerial.positive RadixRAMTreeReclaim.pos (fun _=>eq_refl)). Qed.
Lemma right_aux s:aux(right s)=RadixRAMTreeReclaim.aux s. Proof. apply(@RadixPoolMerge.aux_r _ _ _ a b bv ib RadixRAMTreeSerial.arity RadixRAMTreeReclaim.aux (fun _=>eq_refl)). Qed.
Theorem signature c:rules_well_formed pos aux(table c)(Nat.max(12+c)20).
Proof. apply(@RadixPoolMerge.bounded _ _ _ a b av bv ia rb ib RadixRAMTreeSerial.positive RadixRAMTreeReclaim.pos RadixRAMTreeSerial.arity RadixRAMTreeReclaim.aux (fun _=>eq_refl)(fun _=>eq_refl));[apply RadixRAMTreeSerial.signature|apply RadixRAMTreeReclaim.signature]. Qed.
Print Assumptions right_rules.
Print Assumptions signature.
