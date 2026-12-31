From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope ParallelJudgments PhysicalHeads FileBindings.
From PTSrk.ExplicitPTS.research Require RadixRAMRequestRows RadixRAMRankPlan RadixRAMSpine RadixRAMPrepared RadixRAMPreparedFacts RadixRAMRankEval RadixRAMRankAccess RadixRAMRankWords RadixRAMHeads RadixRAMSourceBank RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
From PTSrk.ExplicitPTS Require Import RAMParents RAMFileLayout RAMLayout RAMPlacement.
From PTSrk.ExplicitPTS Require Import TreeSpine.
From PTSrk.ExplicitPTS Require Import RecordDecision RecordContents FileBindings RAMAncestors RAMDeclarations HeadInputs.
Inductive guard:Set:=JSort|JInline|JVirtual|JEq|JPaths|JShared.
Inductive job(A:Type):=sort(p:A)|inline(p t:A)|virtual(p l r:A)|equal(p t:A)|paths(p t:A)|shared(owner id arg:A).
Arguments sort {_}. Arguments inline {_}. Arguments virtual {_}. Arguments equal {_}. Arguments paths {_}. Arguments shared {_}.
Definition interpret xs D(q:job nat):demand:=match q with
 |sort p=>sort_test p|inline p t=>type_test p inline_field(single(raw_at t))|virtual p l r=>type_test p inline_field(virtual_product(raw_at l)(raw_at r))
 |equal p t=>equality(erased_at p)(raw_at t)|paths p t=>path_test p t
 |shared _ id arg=>let u:=statement_pos D id in if is_pi xs u then type_test arg(statement_field id)(single(raw_at(child xs u 0)))else impossible end.
Definition map_job {A B:Type}(f:A->B)(q:job A):job B:=match q with sort p=>sort(f p)|inline p t=>inline(f p)(f t)|virtual p l r=>virtual(f p)(f l)(f r)
 |equal p t=>equal(f p)(f t)|paths p t=>paths(f p)(f t)|shared p id a=>shared(f p)(f id)(f a)end.
Definition row_jobs {A:Type} k(owner id:A)(fields:list A):list(job A):=match k,fields with
 |RadixRAMLocal.Lambda,[a;b;c]=>[sort a;inline b c]|RadixRAMLocal.Application,[a;b;c;d;e]=>[virtual a b c;inline d e]
 |RadixRAMLocal.Cast,[a;b;c;d;e;f;g]=>[sort a;inline b c;equal d e;paths f g]|RadixRAMLocal.Declaration,[a;b]=>[inline a b]|RadixRAMLocal.Shared,[a]=>[shared owner id a]|_,_=>[]end.
Definition fields_of {A:Type}(q:job A):list A:=match q with sort p=>[p]|inline p t|equal p t|paths p t=>[p;t]|virtual p l r|shared p l r=>[p;l;r]end.
Definition tag {A:Type}(q:job A):=match q with sort _=>JSort|inline _ _=>JInline|virtual _ _ _=>JVirtual|equal _ _=>JEq|paths _ _=>JPaths|shared _ _ _=>JShared end.
Lemma row_values {A:Type}(f:A->nat) xs D k owner a fs:map(fun j=>interpret xs D(map_job f j))(row_jobs k owner a fs)=RadixRAMLocal.decode xs D k(f a)(map f fs).
Proof. destruct k;destruct fs as[|a0[|a1[|a2[|a3[|a4[|a5[|a6[|a7 more]]]]]]]];try reflexivity;cbn[row_jobs map map_job interpret RadixRAMLocal.decode];destruct(is_pi xs(statement_pos D(f a)));reflexivity. Qed.
Inductive count:Set:=Z0|Z1|Z2|Z3|Z4|Z5|Z6|Z7.
Definition value i:=match i with Z0=>0|Z1=>1|Z2=>2|Z3=>3|Z4=>4|Z5=>5|Z6=>6|Z7=>7 end.
Inductive control:Set:=Loop|Saved|At|Load(i:count)|Packet(i:count)|Finish(k:RadixRAMLocal.kind)|Resume|Job(k:guard)|Nil|Done|Open|FromTree|Unpack|DropTop|TreeRanks|Return|Archive(mode:bool)|Collected.
Inductive label:Set:=Old(s:RadixRAMSpine.label)|New(c:control).
Definition loc s:=Old(RadixRAMSpine.loc s).
Definition blib s:=Old(RadixRAMSpine.Old(RadixRAMPrepared.blib s)).
Definition bnd s:=Old(RadixRAMSpine.Old(RadixRAMPrepared.bnd s)).
Definition row s:=Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.row s))).
Definition word {A:Set} x:=rename Old(@RadixRAMSpine.word A x).
Definition store {A:Set} t:=rename Old(@RadixRAMSpine.store A t).
Definition indices {A:Set} xs:=rename blib(@RadixRAMSourceBank.indices A xs).
Definition fields {A:Set} xs:=rename loc(@RadixRAMLocal.fields A xs).
Definition pos k:=match k with Old s=>RadixRAMSpine.pos s|New(Packet _)|New(Job _)|New Nil|New Done|New(Archive _)|New Collected=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMSpine.aux s|New Loop=>3|New Saved|New At|New TreeRanks|New DropTop=>4|New(Load i)=>S(value i)|New(Packet i)=>value i|New(Finish _)=>6|New Resume|New Done|New Return=>2|New Open|New FromTree=>1|New Unpack=>5|New(Archive true)=>5|New(Archive false)=>7|New Collected=>3
 |New(Job JSort)=>2|New(Job JVirtual)|New(Job JShared)=>4|New(Job _)=>3|New Nil=>0 end.
Definition task(A:Set):Type:=(term label A*term label A)%type.
Definition act {A:Set}(xs:task A):=equation(fst xs)(snd xs).
Definition discard {A:Set} p(z:task A):task A:=(p,node(bnd(RadixRAMBindings.drop RadixRAMChild.Discard))[node(New Resume)[fst z;snd z]]).
Definition walk {A:Set} raw ps acc(o:term label A):=equation ps(node(New Loop)[raw;acc;o]).
Definition finished {A:Set} raw acc(o:term label A):=equation(node(New Done)[raw;acc])o.
Definition inspect {A:Set} m p(o:term label A):=equation(node(loc(RadixRAMLocal.child_l RadixRAMChild.State))[m;p])(node(loc(RadixRAMLocal.New RadixRAMLocal.Inspect))[o]).
Fixpoint queue {A:Set}(jobs:list(job(list bool)))(acc:term label A):term label A:=match jobs with []=>acc|x::xs=>node(New(Job(tag x)))(map (@word A)(fields_of x)++[queue xs acc])end.
Definition fresh_rules x c:option(graph label nat):=let v:=@var label nat in match c,x with
 |Loop,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.New RadixRAMSourceBank.Nil)))))))=>Some(finished(v 0)(v 1)(v 2))
 |Loop,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.New RadixRAMSourceBank.Cons)))))))=>Some(equation(v 0)(node(row Rows.Copy)[node(New Saved)[v 2;v 1;v 3;v 4]]))
 |Saved,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))))))))))))))))))))))=>Some(inspect(v 2)(v 0)(node(New At)[v 1;v 3;v 4;v 5]))
 |At,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New(RadixRAMLocal.Facts k)))))))))))))))))))))))))))=>Some(equation(v 2)(node(New(Load Z0))[node(New(Finish k))[v 0;v 3;v 1;v 4;v 5;v 6]]))
 |Resume,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))))))))))))))))))=>Some(equation(v 0)(v 1))
 |Open,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.Old(R.Data E))))))))))))))))))))))))))))))))))))))=>Some(equation(node(Old(RadixRAMSpine.zlib(RadixRAMBuild.hd E)))[])(v 0))
 |Open,Old(RadixRAMSpine.Old(RadixRAMPrepared.New(RadixRAMPrepared.Ready false)))=>Some(walk(v 0)(v 3)(node(New Nil)[])(node(New Return)[node(New(Archive false))[v 1;v 2;v 4;v 5;v 6;v 7;v 8];v 9]))
 |Open,Old(RadixRAMSpine.Old(RadixRAMPrepared.New(RadixRAMPrepared.Ready true)))=>Some(equation(node(Old(RadixRAMSpine.Old(RadixRAMPrepared.New(RadixRAMPrepared.Ready true))))[v 0;v 1;v 2;v 3;v 4;v 5;v 6;v 7;v 8])(node(Old(RadixRAMSpine.New RadixRAMSpine.Open))[node(New FromTree)[v 9]]))
 |FromTree,Old(RadixRAMSpine.New RadixRAMSpine.Tasks)=>Some(equation(v 4)(node(New Unpack)[v 0;v 1;v 2;v 3;v 5]))
 |Unpack,Old(RadixRAMSpine.New RadixRAMSpine.Bag)=>Some(equation(v 2)(node(New DropTop)[v 6;v 9;node(New(Job JInline))[v 7;v 8;node(New Nil)[]];node(New Return)[node(New(Archive true))[v 0;v 1;v 3;v 4;v 5];v 10]]))
 |DropTop,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.New RadixRAMSourceBank.Cons)))))))=>Some(act(discard(v 0)(v 3,node(New TreeRanks)[v 2;v 1;v 4;v 5])))
 |TreeRanks,Old(RadixRAMSpine.New RadixRAMSpine.Nil)=>Some(walk(v 0)(v 1)(v 2)(v 3))
 |TreeRanks,Old(RadixRAMSpine.New RadixRAMSpine.Cons)=>Some(equation(v 1)(node(New TreeRanks)[v 2;v 3;node(New(Job JSort))[v 0;v 4];v 5]))
 |Return,New Done=>Some(equation(node(New Collected)[v 0;v 1;v 2])(v 3))
 |Load Z0,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsCons))))))))))))))))))))))))))=>Some(equation(v 1)(node(New(Load Z1))[v 0;v 2]))
 |Load Z0,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil))))))))))))))))))))))))))=>Some(equation(node(New(Packet Z0))[])(v 0))
 |Load Z1,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsCons))))))))))))))))))))))))))=>Some(equation(v 1)(node(New(Load Z2))[v 2;v 0;v 3]))
 |Load Z1,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil))))))))))))))))))))))))))=>Some(equation(node(New(Packet Z1))[v 0])(v 1))
 |Load Z2,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsCons))))))))))))))))))))))))))=>Some(equation(v 1)(node(New(Load Z3))[v 2;v 3;v 0;v 4]))
 |Load Z2,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil))))))))))))))))))))))))))=>Some(equation(node(New(Packet Z2))[v 0;v 1])(v 2))
 |Load Z3,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsCons))))))))))))))))))))))))))=>Some(equation(v 1)(node(New(Load Z4))[v 2;v 3;v 4;v 0;v 5]))
 |Load Z3,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil))))))))))))))))))))))))))=>Some(equation(node(New(Packet Z3))[v 0;v 1;v 2])(v 3))
 |Load Z4,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsCons))))))))))))))))))))))))))=>Some(equation(v 1)(node(New(Load Z5))[v 2;v 3;v 4;v 5;v 0;v 6]))
 |Load Z4,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil))))))))))))))))))))))))))=>Some(equation(node(New(Packet Z4))[v 0;v 1;v 2;v 3])(v 4))
 |Load Z5,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsCons))))))))))))))))))))))))))=>Some(equation(v 1)(node(New(Load Z6))[v 2;v 3;v 4;v 5;v 6;v 0;v 7]))
 |Load Z5,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil))))))))))))))))))))))))))=>Some(equation(node(New(Packet Z5))[v 0;v 1;v 2;v 3;v 4])(v 5))
 |Load Z6,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsCons))))))))))))))))))))))))))=>Some(equation(v 1)(node(New(Load Z7))[v 2;v 3;v 4;v 5;v 6;v 7;v 0;v 8]))
 |Load Z6,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil))))))))))))))))))))))))))=>Some(equation(node(New(Packet Z6))[v 0;v 1;v 2;v 3;v 4;v 5])(v 6))
 |Load Z7,Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil))))))))))))))))))))))))))=>Some(equation(node(New(Packet Z7))[v 0;v 1;v 2;v 3;v 4;v 5;v 6])(v 7))
 |Finish RadixRAMLocal.Lambda,New(Packet Z3)=>Some(act(discard (v 4)(discard (v 5)(v 6,node(New Loop)[v 3;node(New(Job JSort))[v 0;node(New(Job JInline))[v 1;v 2;v 7]];v 8]))))
 |Finish RadixRAMLocal.Application,New(Packet Z5)=>Some(act(discard (v 6)(discard (v 7)(v 8,node(New Loop)[v 5;node(New(Job JVirtual))[v 0;v 1;v 2;node(New(Job JInline))[v 3;v 4;v 9]];v 10]))))
 |Finish RadixRAMLocal.Cast,New(Packet Z7)=>Some(act(discard (v 8)(discard (v 9)(v 10,node(New Loop)[v 7;node(New(Job JSort))[v 0;node(New(Job JInline))[v 1;v 2;node(New(Job JEq))[v 3;v 4;node(New(Job JPaths))[v 5;v 6;v 11]]]];v 12]))))
 |Finish RadixRAMLocal.Declaration,New(Packet Z2)=>Some(act(discard (v 3)(discard (v 4)(v 5,node(New Loop)[v 2;node(New(Job JInline))[v 0;v 1;v 6];v 7]))))
 |Finish RadixRAMLocal.Shared,New(Packet Z1)=>Some(act((v 4,node(New Loop)[v 1;node(New(Job JShared))[v 2;v 3;v 0;v 5];v 6])))
 |Finish RadixRAMLocal.Other,New(Packet Z0)=>Some(act(discard (v 1)(discard (v 2)(v 3,node(New Loop)[v 0;v 4;v 5]))))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMSpine.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMSpine.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;try reflexivity;repeat match goal with
 |x:RadixRAMSpine.label|-_=>destruct x;try reflexivity|x:RadixRAMPrepared.label|-_=>destruct x;try reflexivity|x:RadixRAMRankEval.label|-_=>destruct x;try reflexivity|x:RadixRAMRankAccess.label|-_=>destruct x;try reflexivity|x:RadixRAMRankWords.label|-_=>destruct x;try reflexivity|x:RadixRAMHeads.label|-_=>destruct x;try reflexivity|x:RadixRAMSourceBank.label|-_=>destruct x;try reflexivity|x:RadixRAMSource.label|-_=>destruct x;try reflexivity|x:RadixRAMStatements.label|-_=>destruct x;try reflexivity|x:RadixRAMScopeRun.label|-_=>destruct x;try reflexivity|x:RadixRAMEvents.label|-_=>destruct x;try reflexivity|x:RadixRAMProof.label|-_=>destruct x;try reflexivity|x:RadixRAMBindings.label|-_=>destruct x;try reflexivity|x:RadixRAMCast.label|-_=>destruct x;try reflexivity|x:RadixRAMMark.label|-_=>destruct x;try reflexivity|x:RadixRAMBranch.label|-_=>destruct x;try reflexivity|x:RadixRAMContract.label|-_=>destruct x;try reflexivity|x:RadixRAMSubstitute.label|-_=>destruct x;try reflexivity|x:RadixRAMPrefix.label|-_=>destruct x;try reflexivity|x:RadixRAMToken.label|-_=>destruct x;try reflexivity|x:RadixRAMIndex.label|-_=>destruct x;try reflexivity|x:RadixRAMCursor.label|-_=>destruct x;try reflexivity
 |x:RadixRAMArithmetic.label|-_=>destruct x;try reflexivity|x:RadixRAMPaths.label|-_=>destruct x;try reflexivity|x:RadixRAMLiteral.label|-_=>destruct x;try reflexivity|x:RadixRAMLocal.label|-_=>destruct x;try reflexivity|x:RadixRAMChild.label|-_=>destruct x;try reflexivity
 |x:RadixRAMBuild.label|-_=>destruct x;try reflexivity|x:RadixRAMTrie.label|-_=>destruct x;try reflexivity|x:I.label|-_=>destruct x;try reflexivity|x:X.label|-_=>destruct x;try reflexivity|x:B.label|-_=>destruct x;try reflexivity|x:T.label|-_=>destruct x;try reflexivity
 |x:S.label|-_=>destruct x;try reflexivity|x:S.F.label|-_=>destruct x;try reflexivity|x:Bits.label|-_=>destruct x;try reflexivity|x:Rows.label|-_=>destruct x;try reflexivity|x:Rows.local|-_=>destruct x;try reflexivity
 |x:B.control|-_=>destruct x;try reflexivity|x:RadixRAMSpine.control|-_=>destruct x;try reflexivity|x:RadixRAMPrepared.control|-_=>destruct x;try reflexivity|x:RadixRAMRankEval.control|-_=>destruct x;try reflexivity|x:RadixRAMRankAccess.control|-_=>destruct x;try reflexivity|x:RadixRAMRankWords.control|-_=>destruct x;try reflexivity|x:RadixRAMHeads.control|-_=>destruct x;try reflexivity|x:RadixRAMSourceBank.control|-_=>destruct x;try reflexivity|x:RadixRAMSource.control|-_=>destruct x;try reflexivity|x:RadixRAMStatements.control|-_=>destruct x;try reflexivity|x:RadixRAMScopeRun.control|-_=>destruct x;try reflexivity|x:RadixRAMEvents.control|-_=>destruct x;try reflexivity|x:RadixRAMBindings.control|-_=>destruct x;try reflexivity|x:RadixRAMProof.control|-_=>destruct x;try reflexivity|x:RadixRAMLocal.control|-_=>destruct x;try reflexivity|x:RadixRAMTrie.control|-_=>destruct x;try reflexivity|x:RadixRAMArithmetic.control|-_=>destruct x;try reflexivity|x:Bits.op|-_=>destruct x;try reflexivity|x:RadixRAMBranch.control|-_=>destruct x;try reflexivity|x:RadixRAMSubstitute.control|-_=>destruct x;try reflexivity|x:RadixRAMCursor.control|-_=>destruct x;try reflexivity|x:RadixRAMChild.control|-_=>destruct x;try reflexivity|x:RadixRAMBuild.control|-_=>destruct x;try reflexivity|x:RadixRAMLocal.kind|-_=>destruct x;try reflexivity|x:count|-_=>destruct x;try reflexivity|x:guard|-_=>destruct x;try reflexivity|x:control|-_=>destruct x;try reflexivity end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:RadixRAMProof.kind|-_=>destruct k|h:NetWords.head|-_=>destruct h|k:RadixRAMHeads.kind|-_=>destruct k|x:R.symbol|-_=>destruct x;try reflexivity|k:Datatypes.comparison|-_=>destruct k|x:RadixRAMSource.template|-_=>destruct x;try reflexivity|x:ClosedTarget.op|-_=>destruct x;try reflexivity end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMSpine.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMSpine.pos pos RadixRAMSpine.aux aux RadixRAMSpine.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMSpine.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Definition counts:=[Z0;Z1;Z2;Z3;Z4;Z5;Z6;Z7].
Definition guards:=[JSort;JInline;JVirtual;JEq;JPaths;JShared].
Definition controls:=[Loop;Saved;At;Resume;Nil;Done;Open;FromTree;Unpack;DropTop;TreeRanks;Return;Archive true;Archive false;Collected]++map Load counts++map Packet counts++map Finish RadixRAMLocal.kinds++map Job guards.
Definition labels:=map Old RadixRAMSpine.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMSpine.finite_signature|right;apply in_map];destruct c;try destruct i;try destruct k;try destruct mode;cbn;tauto. Qed.
Lemma loc_rules x y:table(loc x)(loc y)=option_map(place loc)(RadixRAMLocal.table x y).
Proof. unfold loc;rewrite inherited,RadixRAMSpine.loc_rules;destruct(RadixRAMLocal.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma bnd_rules x y:table(bnd x)(bnd y)=option_map(place bnd)(RadixRAMBindings.table x y).
Proof. unfold bnd,RadixRAMPrepared.bnd;rewrite inherited,RadixRAMSpine.inherited,RadixRAMPrepared.inherited,RadixRAMRankEval.bnd_rules;destruct(RadixRAMBindings.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Local Ltac word_proof k:=unfold word,RadixRAMSpine.word,RadixRAMLocal.word,RadixRAMChild.word,RadixRAMBindings.word,RadixRAMBuild.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma bnd_word {A D0:Set} k(f:A->term label D0):sub_term f(rename bnd(@RadixRAMBindings.word A k))=word k. Proof. word_proof k. Qed.
Lemma loc_word {A D0:Set} k(f:A->term label D0):sub_term f(rename loc(@RadixRAMLocal.word A k))=word k. Proof. word_proof k. Qed.
Lemma loc_lift {A:Set} k:rename loc(@RadixRAMLocal.word A k)=word k. Proof. word_proof k. Qed.
Lemma bank_lift {A:Set} k:rename blib(@RadixRAMSourceBank.word A k)=word k.
Proof. unfold RadixRAMSourceBank.word,RadixRAMSource.word,RadixRAMStatements.word,RadixRAMScopeRun.word;word_proof k. Qed.
Definition val {A:Set} x:=rename loc(@RadixRAMLocal.val A x).
Lemma loc_value {A D0:Set} x(f:A->term label D0):sub_term f(rename loc(@RadixRAMLocal.val A x))=val x.
Proof. unfold val;destruct x as[[[s a]e]|];[rewrite !RadixRAMLocal.val_view;cbn[rename sub_term map];now rewrite !loc_word,!loc_lift|reflexivity]. Qed.
Lemma loc_store {A D0:Set} t(f:A->term label D0):sub_term f(rename loc(@RadixRAMLocal.store A t))=store t.
Proof. unfold store,RadixRAMSpine.store;rewrite rename_twice;induction t as[|[[s a]e]|l L0 r R'];[reflexivity| |].
 - change(sub_term f(rename loc(node(RadixRAMLocal.tr RadixRAMTrie.Tip)[RadixRAMLocal.val(Some(s,a,e))]))=node(loc(RadixRAMLocal.tr RadixRAMTrie.Tip))[val(Some(s,a,e))]);cbn[rename sub_term map];now rewrite loc_value.
 - change(sub_term f(rename loc(node(RadixRAMLocal.tr RadixRAMTrie.Pair)[RadixRAMLocal.store l;RadixRAMLocal.store r]))=node(loc(RadixRAMLocal.tr RadixRAMTrie.Pair))[rename loc(RadixRAMLocal.store l);rename loc(RadixRAMLocal.store r)]);cbn[rename sub_term map];now rewrite L0,R'. Qed.
Lemma loc_fields {A D0:Set} ls(f:A->term label D0):sub_term f(rename loc(@RadixRAMLocal.fields A ls))=fields ls.
Proof. unfold fields;induction ls;[reflexivity|];cbn[RadixRAMLocal.fields rename sub_term map];now rewrite loc_word,loc_lift,IHls. Qed.
Lemma field_cons {A:Set} x xs:@fields A(x::xs)=node(loc(RadixRAMLocal.New RadixRAMLocal.FieldsCons))[word x;fields xs].
Proof. unfold fields;cbn[RadixRAMLocal.fields rename map];now rewrite loc_lift. Qed.
Lemma site_cons {A:Set} x xs:@indices A(x::xs)=node(blib(RadixRAMSourceBank.New RadixRAMSourceBank.Cons))[word x;indices xs].
Proof. unfold indices;cbn[RadixRAMSourceBank.indices rename map];now rewrite bank_lift. Qed.
Lemma copy {A:Set} p(o:term label A):W.path pos table(equation(word p)(node(row Rows.Copy)[o]))(1+2*length p)(1+2*length p)(equation(node(row Rows.Copied)[word p;word p])o).
Proof. pose proof(@RadixRAMBindings.copy unit p(var tt))as P0;pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>o)RadixRAMBindings.pos pos RadixRAMBindings.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !bnd_word in G. Qed.
Lemma dispose {A:Set} p(z:task A):W.path pos table(act(discard(word p)z))(2+length p)(2+length p)(act z).
Proof. destruct z as[x y];pose proof(@RadixRAMBindings.erase unit p(var tt))as P0;pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>node(New Resume)[x;y])RadixRAMBindings.pos pos RadixRAMBindings.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;rewrite bnd_word in G;replace(2+length p)with((1+length p)+1)by lia;eapply W.link;[exact G|apply W.one,W.firing;reflexivity]. Qed.
Definition next {A:Set} k owner a fs raw sites acc(o:term label A):task A:=let z:task A:=(sites,node(New Loop)[raw;queue(row_jobs k owner a fs)acc;o])in
 match k with RadixRAMLocal.Shared=>z|_=>discard(word owner)(discard(word a)z)end.
Definition start_fields {A:Set} k raw owner arg fs rest acc(o:term label A):=equation(node(loc(RadixRAMLocal.New(RadixRAMLocal.Facts k)))[raw;word arg;fields fs])(node(New At)[word owner;rest;acc;o]).
Lemma collect {A:Set} k raw owner arg fs rest acc(o:term label A):length fs=length(RadixRAMLocal.ops k)->
 W.path pos table(start_fields k raw owner arg fs rest acc o)(length fs+3)(length fs+3)(act(next k owner arg fs raw rest acc o)).
Proof.
 destruct k,fs as[|a[|b[|c[|d[|e[|f[|g[|q fs]]]]]]]];cbn[RadixRAMLocal.ops length];intro Eq0;try discriminate;unfold start_fields;rewrite ?field_cons;repeat rewrite field_cons.
 all:cbn[Nat.add];repeat(eapply W.step with(v:=1);[apply W.firing;reflexivity|]);apply W.idle. Qed.
Definition valid_job w q:=Forall(RadixRAMRequestRows.sized w)(fields_of q).
Lemma checked_jobs w k p a fs:length p=w->length a=w->Forall(RadixRAMRequestRows.sized w)fs->Forall(valid_job w)(row_jobs k p a fs).
Proof. intros P0 A0 F0;assert(Wp:RadixRAMRequestRows.sized w p)by(unfold RadixRAMRequestRows.sized;lia);assert(Wa:RadixRAMRequestRows.sized w a)by(unfold RadixRAMRequestRows.sized;lia).
 destruct k,fs as[|a0[|a1[|a2[|a3[|a4[|a5[|a6[|a7 rest]]]]]]]];try solve[constructor].
 all:rewrite Forall_forall in F0;cbn[row_jobs];repeat match goal with |-Forall _ _=>constructor| |-valid_job _ _=>unfold valid_job;cbn[fields_of]end;first[assumption|apply F0;cbn;tauto]. Qed.
Theorem one_site {A:Set} w rs raw p rest acc(o:term label A):RadixRAMBuild.registered w rs raw->Forall(I.uniform w)rs->length rs<2^w->length p=w->number p<length rs->
 exists jobs n,W.path pos table(walk(store raw)(indices(p::rest))acc o)n n(walk(store raw)(indices rest)(queue jobs acc)o)/\
 (forall D,map(fun j=>interpret(map I.decoded rs)D(map_job number j))jobs=at_node(map I.decoded rs)D(number p))/\Forall(valid_job w)jobs/\n<=315*w+540.
Proof. intros M U Size W0 P0;destruct(nth_error rs(number p))as[[[s a]e]|]eqn:Atp;[|apply nth_error_None in Atp;lia].
 pose proof(proj1(Forall_forall _ _)U _ (nth_error_In _ _ Atp))as[Wa We];cbn in Wa,We.
 set(k:=RadixRAMLocal.classify(S.F.tag_of s));set(ret:=node(New At)[word p;indices rest;acc;o]).
 destruct(@RadixRAMRequestRows.sized_site unit w rs raw p s a e(var tt)M U W0 Atp Size)as(fs&i&Read&Widths&Len&Sem&Cost).
 pose proof(@W.transferred _ _ _ _ loc(fun _:unit=>ret)RadixRAMLocal.pos pos RadixRAMLocal.table table(fun _=>eq_refl)loc_rules _ _ _ _ Read)as G.
 cbn[RadixRAMLocal.state RadixRAMLocal.facts graft place rename sub_graph sub_term map]in G;rewrite !loc_store,!loc_word,loc_fields in G;fold k in G,Len,Sem.
 set(jobs:=row_jobs k p a fs);pose proof(@collect A k(store raw)p a fs(indices rest)acc o Len)as C;fold jobs in C.
 assert(Finish:exists j,W.path pos table(act(next k p a fs(store raw)(indices rest)acc o))j j(walk(store raw)(indices rest)(queue jobs acc)o)/\j<=2*w+4).
 { unfold jobs;destruct k;try solve[exists((2+length p)+(2+length a));split;[eapply W.link;[apply dispose|apply dispose]|lia]];exists 0;split;[constructor|lia]. }
 destruct Finish as[j[Done0 J]];exists jobs,(1+((1+2*length p)+(1+(i+((length fs+3)+j)))));split.
 - unfold walk at 1;rewrite site_cons;eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact G|];eapply W.link;[exact C|exact Done0].
 - split;[intro D0;unfold jobs;rewrite row_values;apply Sem|split;[now apply checked_jobs|assert(length(RadixRAMLocal.ops k)<=7)by(destruct k;cbn;lia);lia]]. Qed.
Lemma append_queue {A:Set} xs ys(acc:term label A):queue(xs++ys)acc=queue xs(queue ys acc).
Proof. induction xs;[reflexivity|cbn[List.app queue];now rewrite IHxs]. Qed.
Theorem all_sites {A:Set} w rs raw ps:RadixRAMBuild.registered w rs raw->Forall(I.uniform w)rs->length rs<2^w->
 Forall(fun k=>length k=w/\number k<length rs)ps->forall acc(o:term label A),exists jobs n,W.path pos table(walk(store raw)(indices ps)acc o)n n(finished(store raw)(queue jobs acc)o)/\
 (forall D,map(fun j=>interpret(map I.decoded rs)D(map_job number j))jobs=flat_map(at_node(map I.decoded rs)D)(rev(map number ps)))/\
 Forall(valid_job w)jobs/\n<=length ps*(315*w+540)+1.
Proof. intros M U Size Keys;induction Keys as[|p ps[Wp P0]Ps IH];intros acc o.
 - exists[],1;split;[apply W.one,W.firing;reflexivity|split;[reflexivity|split;[constructor|cbn;lia]]].
 - destruct(@one_site A w rs raw p ps acc o M U Size Wp P0)as(jobs&i&Step&Law&Widths&Cost).
   destruct(IH(queue jobs acc)o)as(tail&j&Go&TL&WT&Ct);exists(tail++jobs),(i+j);split;[rewrite append_queue;eapply W.link;eassumption|split].
   + intro D0;cbn[map rev];rewrite map_app,TL,Law,flat_map_app;cbn[flat_map];now rewrite app_nil_r.
   + split;[now apply Forall_app|cbn[length];nia]. Qed.
Print Assumptions all_sites.
Print Assumptions one_site.
Print Assumptions signature.
Print Assumptions finite_signature.
