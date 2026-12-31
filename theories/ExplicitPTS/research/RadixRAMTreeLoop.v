From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope ParallelJudgments PhysicalHeads FileBindings.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryJob RadixRAMDispatch RadixRAMRankAnswer RadixRAMRequests RadixRAMRequestRows RadixRAMRankPlan RadixRAMSpine RadixRAMPrepared RadixRAMPreparedFacts RadixRAMRankEval RadixRAMRankAccess RadixRAMRankWords RadixRAMHeads RadixRAMSourceBank RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
From PTSrk.ExplicitPTS Require Import RAMParents RAMFileLayout RAMLayout RAMPlacement.
From PTSrk.ExplicitPTS Require Import TreeSpine.
From PTSrk.ExplicitPTS Require Import RecordDecision RecordContents FileBindings RAMAncestors RAMDeclarations HeadInputs.
Inductive control:Set:=Open|Columns|Loop(b:bool)|More(b:bool)|Case|Path|RunOrdinary(k:RadixRAMSource.descriptor)|Return|Delivered(b:bool)|One(b:bool)|Final(b:bool)|Keep|Ord(k:RadixOrdinaryJob.label)|Ordinary|Stage(k:RadixOrdinaryJob.descriptor)|Gather(b:bool)|Spent(b:bool).
Inductive label:Set:=Old(s:RadixRAMDispatch.label)|New(c:control).
Definition ans s:=Old(RadixRAMDispatch.Old s).
Definition job s:=ans(RadixRAMRankAnswer.Old s).
Definition cast s:=Old(RadixRAMDispatch.bnd(RadixRAMBindings.Old s)).
Definition pos k:=match k with Old s=>RadixRAMDispatch.pos s|New(Ord k)=>RadixOrdinaryJob.pos k|New(Gather _)|New(Spent _)=>true|New(RunOrdinary _)|New(Delivered _)|New(One _)|New(Final _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMDispatch.aux s|New(Ord k)=>RadixOrdinaryJob.aux k|New Ordinary=>3|New(Stage _)=>6|New(Gather _)=>7|New(Spent _)=>9|New Open|New(More _)|New Case=>2|New Columns|New Return|New Path|New(RunOrdinary _)|New(One _)|New(Final _)=>4|New Keep=>4|New(Loop _)=>5|New(Delivered _)=>1 end.
Definition word {A:Set} x:=rename Old(@RadixRAMDispatch.word A x).
Definition store {A:Set} t:=rename Old(@RadixRAMDispatch.store A t).
Definition task(A:Set):Type:=(term label A*term label A)%type.
Definition act {A:Set}(xs:task A):=equation(fst xs)(snd xs).
Definition sort {A:Set} m src hd p(o:term label A):=equation p(node(ans(RadixRAMRankAnswer.elib(RadixRAMRankEval.row Rows.Copy)))[node(ans(RadixRAMRankAnswer.elib(RadixRAMRankEval.New RadixRAMRankEval.Save)))[m;src;hd;node(ans(RadixRAMRankAnswer.New RadixRAMRankAnswer.WantSort))[o]]]).
Definition resolve {A:Set} m src hd p dest(o:term label A):=equation p(node(Old(RadixRAMDispatch.bnd(RadixRAMBindings.row Rows.Copy)))[node(Old(RadixRAMDispatch.New RadixRAMDispatch.Save))[m;src;hd;dest;o]]).
Definition paths {A:Set} m p q(o:term label A):=equation p(node(cast(RadixRAMCast.ptr(RadixRAMPaths.num Bits.Inc)))[node(cast(RadixRAMCast.pc RadixRAMPaths.Begin))[m;node(cast(RadixRAMCast.pc RadixRAMPaths.First))[q;node(cast(RadixRAMCast.New RadixRAMCast.Check))[o]]]]).
Definition send {A:Set} k x y dest m src hd u(o:term label A):task A:=(node(New(RunOrdinary k))[x;y;dest;node(New Return)[m;src;hd;o]],u).
Definition free {A:Set} p(z:task A):=equation p(node(Old(RadixRAMDispatch.bnd(RadixRAMBindings.drop RadixRAMChild.Discard)))[node(Old(RadixRAMDispatch.New RadixRAMDispatch.Resume))[fst z;snd z]]).
Definition loop {A:Set} b q m src hd u(o:term label A):=equation q(node(New(Loop b))[m;src;hd;u;o]).
Definition out {A:Set} b m src hd u(o:term label A):=equation(node(New(One b))[m;src;hd;u])o.
Definition final {A:Set} b m src hd u(o:term label A):=equation(node(New(Final b))[m;src;hd;u])o.
Definition queue {A:Set} js:=rename job(RadixRAMRequests.queue js(@node RadixRAMRequests.label A(RadixRAMRequests.New RadixRAMRequests.Nil)[])).
Definition raw {A:Set}(x:term label A):=node(Old(RadixRAMDispatch.New RadixRAMDispatch.Raw))[x].
Definition product {A:Set}(x y:term label A):=node(Old(RadixRAMDispatch.New RadixRAMDispatch.Virtual))[x;y].
Definition kind k:=match k with RadixRAMSource.Local=>RadixOrdinaryJob.Local|RadixRAMSource.Global=>RadixOrdinaryJob.Global|RadixRAMSource.Product=>RadixOrdinaryJob.Product|RadixRAMSource.Applied=>RadixOrdinaryJob.Applied|_=>RadixOrdinaryJob.Erased end.
Definition ord k:=New(Ord k).
Definition ordinary {A:Set} m ids aux0:=@node label A(New Ordinary)[m;ids;aux0].
Definition invoke {A:Set} k x y t m orig sites(o:term label A):=equation(node(ord(RadixOrdinaryJob.Source k))[x;y])(node(ord RadixOrdinaryJob.Start)[t;m;orig;sites;o]).
Definition fresh_rules x c:option(graph label nat):=let v:=@var label nat in let more b j o:=node(New(More b))[v j;v o]in match c,x with
 |Open,Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New RadixRAMRequests.Collected)))=>Some(equation(v 2)(node(New Columns)[v 0;v 1;v 3;v 4]))
 |Columns,Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New (RadixRAMRequests.Archive true))))=>Some(loop true(v 6)(v 5)(v 1)(v 3)(v 7)(node(New Keep)[v 0;v 2;v 4;v 8]))
 |Loop b,Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New RadixRAMRequests.Nil)))=>Some(final b(v 0)(v 1)(v 2)(v 3)(v 4))
 |Loop b,Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New (RadixRAMRequests.Job RadixRAMRequests.JSort))))=>Some(sort(v 2)(v 3)(v 4)(v 0)(node(New Case)[v 5;more b 1 6]))
 |Loop b,Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New (RadixRAMRequests.Job RadixRAMRequests.JInline))))=>Some(resolve(v 3)(v 4)(v 5)(v 0)(raw(v 1))(node(New Case)[v 6;more b 2 7]))
 |Loop b,Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New (RadixRAMRequests.Job RadixRAMRequests.JVirtual))))=>Some(resolve(v 4)(v 5)(v 6)(v 0)(product(v 1)(v 2))(node(New Case)[v 7;more b 3 8]))
 |Loop b,Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New (RadixRAMRequests.Job RadixRAMRequests.JEq))))=>Some(act(send RadixRAMSource.Erased(v 0)(word [])(raw(v 1))(v 3)(v 4)(v 5)(v 6)(more b 2 7)))
 |Loop b,Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New (RadixRAMRequests.Job RadixRAMRequests.JPaths))))=>Some(paths(v 3)(v 0)(v 1)(node(New Path)[v 4;v 5;v 6;more b 2 7]))
 |Case,Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.New(RadixRAMRankAnswer.Result z)))=>Some(out z(v 0)(v 1)(v 2)(v 3)(v 4))
 |Case,Old(RadixRAMDispatch.New(RadixRAMDispatch.Borrow k))=>Some(free(v 3)(send k(v 4)(v 5)(v 6)(v 0)(v 1)(v 2)(v 7)(v 8)))
 |Path,Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.Old(RadixRAMSpine.Old(RadixRAMPrepared.Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.New(RadixRAMCast.Verdict z))))))))))))))))))=>Some(out z(v 0)(v 1)(v 2)(v 3)(v 4))
 |Return,New(Delivered z)=>Some(out z(v 1)(v 2)(v 3)(v 0)(v 4))
 |More b,New(One z)=>Some(loop(andb b z)(v 4)(v 0)(v 1)(v 2)(v 3)(v 5))
 |Ord n,New(Ord p)=>option_map(place ord)(RadixOrdinaryJob.table p n)
 |Ordinary,New(RunOrdinary k)=>Some(equation(v 2)(node(New(Stage(kind k)))[v 0;v 1;v 4;v 5;v 6;v 3]))
 |Stage k,Old(RadixRAMDispatch.New RadixRAMDispatch.Raw)=>Some(invoke k(v 1)(v 2)(node(ord RadixOrdinaryJob.Raw)[v 0])(v 3)(v 4)(v 5)(v 6))
 |Stage k,Old(RadixRAMDispatch.New RadixRAMDispatch.Virtual)=>Some(invoke k(v 2)(v 3)(node(ord RadixOrdinaryJob.Virtual)[v 0;v 1])(v 4)(v 5)(v 6)(v 7))
 |Return,New(Ord(RadixOrdinaryJob.Answer z))=>Some(out z(v 3)(v 4)(v 5)(ordinary(v 0)(v 1)(v 2))(v 6))
 |Keep,New(Final b)=>Some(equation(node(New(Gather b))[v 0;v 1;v 2;v 4;v 5;v 6;v 7])(v 3))
 |Ordinary,New(Gather b)=>Some(equation(node(New(Spent b))[v 0;v 1;v 2;v 3;v 4;v 5;v 7;v 8;v 9])(v 6))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMDispatch.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMDispatch.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;try reflexivity;repeat match goal with
 |x:RadixRAMDispatch.label|-_=>destruct x;try reflexivity|x:RadixRAMRankAnswer.label|-_=>destruct x;try reflexivity|x:RadixRAMRequests.label|-_=>destruct x;try reflexivity|x:RadixRAMSpine.label|-_=>destruct x;try reflexivity|x:RadixRAMPrepared.label|-_=>destruct x;try reflexivity|x:RadixRAMRankEval.label|-_=>destruct x;try reflexivity|x:RadixRAMRankAccess.label|-_=>destruct x;try reflexivity|x:RadixRAMRankWords.label|-_=>destruct x;try reflexivity|x:RadixRAMHeads.label|-_=>destruct x;try reflexivity|x:RadixRAMSourceBank.label|-_=>destruct x;try reflexivity|x:RadixRAMSource.label|-_=>destruct x;try reflexivity|x:RadixRAMStatements.label|-_=>destruct x;try reflexivity|x:RadixRAMScopeRun.label|-_=>destruct x;try reflexivity|x:RadixRAMEvents.label|-_=>destruct x;try reflexivity|x:RadixRAMProof.label|-_=>destruct x;try reflexivity|x:RadixRAMBindings.label|-_=>destruct x;try reflexivity|x:RadixRAMCast.label|-_=>destruct x;try reflexivity|x:RadixRAMMark.label|-_=>destruct x;try reflexivity|x:RadixRAMBranch.label|-_=>destruct x;try reflexivity|x:RadixRAMContract.label|-_=>destruct x;try reflexivity|x:RadixRAMSubstitute.label|-_=>destruct x;try reflexivity|x:RadixRAMPrefix.label|-_=>destruct x;try reflexivity|x:RadixRAMToken.label|-_=>destruct x;try reflexivity|x:RadixRAMIndex.label|-_=>destruct x;try reflexivity|x:RadixRAMCursor.label|-_=>destruct x;try reflexivity
 |x:RadixRAMArithmetic.label|-_=>destruct x;try reflexivity|x:RadixRAMPaths.label|-_=>destruct x;try reflexivity|x:RadixRAMLiteral.label|-_=>destruct x;try reflexivity|x:RadixRAMLocal.label|-_=>destruct x;try reflexivity|x:RadixRAMChild.label|-_=>destruct x;try reflexivity
 |x:RadixRAMBuild.label|-_=>destruct x;try reflexivity|x:RadixRAMTrie.label|-_=>destruct x;try reflexivity|x:I.label|-_=>destruct x;try reflexivity|x:X.label|-_=>destruct x;try reflexivity|x:B.label|-_=>destruct x;try reflexivity|x:T.label|-_=>destruct x;try reflexivity
 |x:S.label|-_=>destruct x;try reflexivity|x:S.F.label|-_=>destruct x;try reflexivity|x:Bits.label|-_=>destruct x;try reflexivity|x:Rows.label|-_=>destruct x;try reflexivity|x:Rows.local|-_=>destruct x;try reflexivity
 |x:B.control|-_=>destruct x;try reflexivity|x:RadixRAMToken.control|-_=>destruct x;try reflexivity|x:RadixRAMDispatch.control|-_=>destruct x;try reflexivity|x:RadixRAMRankAnswer.control|-_=>destruct x;try reflexivity|x:RadixRAMRequests.control|-_=>destruct x;try reflexivity|x:RadixRAMSpine.control|-_=>destruct x;try reflexivity|x:RadixRAMPrepared.control|-_=>destruct x;try reflexivity|x:RadixRAMRankEval.control|-_=>destruct x;try reflexivity|x:RadixRAMRankAccess.control|-_=>destruct x;try reflexivity|x:RadixRAMRankWords.control|-_=>destruct x;try reflexivity|x:RadixRAMHeads.control|-_=>destruct x;try reflexivity|x:RadixRAMSourceBank.control|-_=>destruct x;try reflexivity|x:RadixRAMSource.control|-_=>destruct x;try reflexivity|x:RadixRAMStatements.control|-_=>destruct x;try reflexivity|x:RadixRAMScopeRun.control|-_=>destruct x;try reflexivity|x:RadixRAMEvents.control|-_=>destruct x;try reflexivity|x:RadixRAMBindings.control|-_=>destruct x;try reflexivity|x:RadixRAMProof.control|-_=>destruct x;try reflexivity|x:RadixRAMLocal.control|-_=>destruct x;try reflexivity|x:RadixRAMTrie.control|-_=>destruct x;try reflexivity|x:RadixRAMArithmetic.control|-_=>destruct x;try reflexivity|x:Bits.op|-_=>destruct x;try reflexivity|x:RadixRAMBranch.control|-_=>destruct x;try reflexivity|x:RadixRAMSubstitute.control|-_=>destruct x;try reflexivity|x:RadixRAMCursor.control|-_=>destruct x;try reflexivity|x:RadixRAMChild.control|-_=>destruct x;try reflexivity|x:RadixRAMBuild.control|-_=>destruct x;try reflexivity|x:RadixRAMLocal.kind|-_=>destruct x;try reflexivity|x:RadixRAMRequests.count|-_=>destruct x;try reflexivity|x:RadixRAMRequests.guard|-_=>destruct x;try reflexivity|x:control|-_=>destruct x;try reflexivity end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:RadixRAMProof.kind|-_=>destruct k|h:NetWords.head|-_=>destruct h|k:RadixRAMHeads.kind|-_=>destruct k|x:R.symbol|-_=>destruct x;try reflexivity|k:Datatypes.comparison|-_=>destruct k|x:RadixRAMSource.template|-_=>destruct x;try reflexivity|x:ClosedTarget.op|-_=>destruct x;try reflexivity |x:RadixRAMCast.control|-_=>destruct x;try reflexivity|x:RadixRAMRequests.guard|-_=>destruct x;try reflexivity|x:RadixOrdinaryJob.label|-_=>destruct x;try reflexivity|x:bool|-_=>destruct x;try reflexivity end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMDispatch.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMDispatch.pos pos RadixRAMDispatch.aux aux RadixRAMDispatch.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMDispatch.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Definition borrowed:=[RadixOrdinaryJob.Local;RadixOrdinaryJob.Global;RadixOrdinaryJob.Product;RadixOrdinaryJob.Applied;RadixOrdinaryJob.Erased].
Definition foreign:= [RadixOrdinaryJob.Raw;RadixOrdinaryJob.Virtual;RadixOrdinaryJob.Start;RadixOrdinaryJob.Run]++map RadixOrdinaryJob.Source borrowed++map RadixOrdinaryJob.ReadTarget borrowed++flat_map(fun b=>map(fun k=>RadixOrdinaryJob.Plan k b)borrowed)[false;true]++map RadixOrdinaryJob.Answer[false;true].
Definition controls:=[Open;Columns;Case;Path;Return;Keep;Ordinary]++map Loop[false;true]++map More[false;true]++map Delivered[false;true]++map One[false;true]++map Final[false;true]++map Gather[false;true]++map Spent[false;true]++map RunOrdinary RadixRAMSource.descriptors++map Stage borrowed++map Ord foreign.
Definition labels:=map Old RadixRAMDispatch.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMDispatch.finite_signature|right;apply in_map];destruct c;try destruct k;try destruct k;try destruct b;try destruct bit;try destruct product0;cbn;tauto. Qed.
Lemma call_rules x y:table(ord x)(ord y)=option_map(place ord)(RadixOrdinaryJob.table x y).
Proof. destruct x,y;reflexivity. Qed.
Definition kind_target {A:Set}(d:RadixRAMDispatch.destination(list bool)):term label A:=match d with RadixRAMDispatch.single t=>raw(word t)|RadixRAMDispatch.product l r=>product(word l)(word r)end.
Definition wire_target {A:Set}(d:RadixRAMDispatch.destination(list bool)):=match d with RadixRAMDispatch.single t=>@node label A(ord RadixOrdinaryJob.Raw)[word t]|RadixRAMDispatch.product l r=>node(ord RadixOrdinaryJob.Virtual)[word l;word r]end.
Lemma issue {A:Set} k x y d m src hd bank origin sites(o:term label A):W.path pos table(act(send k x y(kind_target d)m src hd(ordinary bank origin sites)o)) (1+1)(1+1)
 (invoke(kind k)x y(wire_target d)bank origin sites(node(New Return)[m;src;hd;o])).
Proof. destruct d;eapply W.link;[apply W.one,W.firing;reflexivity|apply W.one,W.firing;reflexivity|apply W.one,W.firing;reflexivity|apply W.one,W.firing;reflexivity]. Qed.
Lemma restore {A:Set} b m src hd bank origin sites(o:term label A):W.path pos table(equation(node(ord(RadixOrdinaryJob.Answer b))[bank;origin;sites])(node(New Return)[m;src;hd;o]))1 1(out b m src hd(ordinary bank origin sites)o).
Proof. apply W.one,W.firing;reflexivity. Qed.
Definition power {A:Set} b m src hd c env a bank orig sites(o:term label A):=equation(node(New(Spent b))[m;src;hd;c;env;a;bank;orig;sites])o.
Lemma finish {A:Set} b m src hd c env a bank orig sites(o:term label A):W.path pos table(final b m src hd(ordinary bank orig sites)(node(New Keep)[c;env;a;o]))(1+1)(1+1)(power b m src hd c env a bank orig sites o).
Proof. eapply W.link;[apply W.one,W.firing;reflexivity|apply W.one,W.firing;reflexivity]. Qed.
Print Assumptions issue.
Print Assumptions finish.
Print Assumptions signature.
Print Assumptions finite_signature.
