From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope ParallelJudgments.
From PTSrk.ExplicitPTS.research Require RadixRAMHeads RadixRAMSourceBank RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module H:=RadixRAMHeads. Module Bank:=RadixRAMSourceBank. Module V:=RadixRAMSource. Module D:=RadixRAMStatements. Module Q:=RadixRAMScopeRun. Module Evt:=RadixRAMEvents. Module P:=RadixRAMProof. Module Bnd:=RadixRAMBindings. Module Al:=RadixRAMArithmetic.
Inductive control:Set:=Absent|Value|Extend(z:bool)|Prepend(b:bool)|Combine|Fail|Left|Inc|Choose|Dispose.
Inductive label:Set:=Old(s:H.label)|New(c:control).
Definition ar s:=Old(H.bnd(Bnd.ar s)).
Definition alu c:=ar(Al.New c).
Definition hop c:=Old(H.hop c).
Definition num c:=Old(H.bnd(Bnd.num c)).
Definition hd a:=Old(H.hd a).
Definition word {A:Set} x:=rename Old(@H.word A x).
Definition pos k:=match k with Old s=>H.pos s|New Absent|New Value=>true|_=>false end.
Definition aux k:=match k with Old s=>H.aux s|New Absent=>0|New Combine|New Left|New Inc|New Dispose=>2|_=>1 end.
Definition rank {A:Set}(r:option(list bool)):term label A:=match r with None=>node(New Absent)[]|Some v=>node(New Value)[word v]end.
Definition widen z x:=map(fun b:bool=>if z:bool then false else b)x++[false].
Lemma wide_length z x:length(widen z x)=S(length x). Proof. unfold widen;rewrite length_app,length_map;cbn[length];lia. Qed.
Lemma wide_value z x:number(widen z x)=if z then 0 else number x.
Proof. unfold widen;induction x as[|b x IH];destruct z;cbn[map List.app number Nat.b2n]in *;lia. Qed.
Definition expand {A:Set} z x(o:term label A):=equation x(node(New(Extend z))[o]).
Definition combine {A:Set} x y(o:term label A):=equation x(node(New Combine)[y;o]).
Definition returned {A:Set} x(o:term label A):=equation x o.
Definition discard {A:Set} d x y:=@equation label A d(node(hop RadixRAMChild.Discard)[node(New Dispose)[x;y]]).
Definition choose {A:Set} k d x y(o:term label A):=if match k with Gt=>true|_=>false end then discard d y(node(hop RadixRAMChild.Discard)[node(New Dispose)[node(New Value)[x];o]])
 else discard d x(node(hop RadixRAMChild.Discard)[node(New Dispose)[node(New Value)[y];o]]).
Definition fresh_rules posi neg:option(graph label nat):=let v:=@var label nat in match neg,posi with
 |Extend z,Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.Old(R.Data E)))))))))))))))))))))))))))))))))=>Some(returned(node(New Value)[node(hd(Digit false))[node(hd E)[]]])(v 0))
 |Extend z,Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.Old(R.Data(Digit b))))))))))))))))))))))))))))))))))=>Some(expand z(v 0)(node(New(Prepend(if z then false else b)))[v 1]))
 |Prepend b,New Value=>Some(returned(node(New Value)[node(hd(Digit b))[v 0]])(v 1))
 |Combine,New Absent=>Some(equation(v 0)(node(New Fail)[v 1]))
 |Combine,New Value=>Some(equation(v 1)(node(New Left)[v 0;v 2]))
 |Fail,New Absent=>Some(returned(node(New Absent)[])(v 0))
 |Fail,New Value|Left,New Absent=>Some(discard(v 0)(node(New Absent)[])(v 1))
 |Left,New Value=>Some(equation(v 1)(node(num Bits.Inc)[node(New Inc)[v 0;v 2]]))
 |Inc,Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true))))))))))))))))))))))))))))))))=>Some(equation(v 0)(node(alu(Al.Calc Al.Minus false Eq))[v 1;node(New Choose)[v 2]]))
 |Choose,Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(Al.New(Al.Returned carry ord)))))))))))))))))))=>Some(choose ord(v 0)(v 1)(v 2)(v 3))
 |Dispose,Old(H.Old(Bank.Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))))))))))))))=>Some(equation(v 0)(v 1))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(H.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(H.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:H.label|-_=>destruct x|x:Bank.label|-_=>destruct x|x:V.label|-_=>destruct x|x:D.label|-_=>destruct x|x:Q.label|-_=>destruct x|x:Evt.label|-_=>destruct x|x:P.label|-_=>destruct x|x:RadixRAMBindings.label|-_=>destruct x|x:RadixRAMCast.label|-_=>destruct x|x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:H.control|-_=>destruct x|x:Bank.control|-_=>destruct x|x:V.control|-_=>destruct x|x:D.control|-_=>destruct x|x:Q.control|-_=>destruct x|x:Evt.control|-_=>destruct x|x:RadixRAMBindings.control|-_=>destruct x|x:P.control|-_=>destruct x|x:RadixRAMLocal.control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMBranch.control|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:P.kind|-_=>destruct k|h:NetWords.head|-_=>destruct h|k:H.kind|-_=>destruct k|x:R.symbol|-_=>destruct x|k:Datatypes.comparison|-_=>destruct k|x:V.template|-_=>destruct x|x:ClosedTarget.op|-_=>destruct x end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(H.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old H.pos pos H.aux aux H.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)H.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Lemma ar_rules x y:table(ar x)(ar y)=option_map(place ar)(Al.table x y).
Proof. unfold ar;rewrite inherited,H.bnd_rules,Bnd.ar_rules;destruct(Al.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Definition bnd s:=Old(H.bnd s).
Lemma bnd_rules x y:table(bnd x)(bnd y)=option_map(place bnd)(Bnd.table x y).
Proof. unfold bnd;rewrite inherited,H.bnd_rules;destruct(Bnd.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Local Ltac word_proof k:=unfold word,H.word,Bank.word,V.word,D.word,Q.word,Bnd.word,Al.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma h_word {A D0:Set} k(f:A->term label D0):sub_term f(rename Old(@H.word A k))=word k. Proof. word_proof k. Qed.
Lemma bnd_word {A D0:Set} k(f:A->term label D0):sub_term f(rename bnd(@Bnd.word A k))=word k. Proof. word_proof k. Qed.
Lemma ar_word {A D0:Set} k(f:A->term label D0):sub_term f(rename ar(@Al.word A k))=word k. Proof. word_proof k. Qed.
Theorem promote {A:Set} z k:forall(o:term label A),W.path pos table(expand z(word k)o)(1+2*length k)(1+2*length k)(returned(rank(Some(widen z k)))o).
Proof. induction k as[|b k IH];intro o;[apply W.one,W.firing;reflexivity|];replace(1+2*length(b::k))with(1+((1+2*length k)+1))by(cbn[length];lia).
 eapply W.link;[apply W.one,W.firing;destruct z;reflexivity|];eapply W.link;[exact(IH(node(New(Prepend(if z then false else b)))[o]))|apply W.one,W.firing;destruct z,b;reflexivity]. Qed.
Lemma erase {A:Set} k x(y:term label A):W.path pos table(discard(word k)x y)(2+length k)(2+length k)(equation x y).
Proof. pose proof(@H.erase unit k(var tt))as P0;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>node(New Dispose)[x;y])H.pos pos H.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as G.
 cbn[graft place rename sub_graph sub_term map]in G;rewrite h_word in G;replace(2+length k)with((1+length k)+1)by lia;eapply W.link;[exact G|apply W.one,W.firing;reflexivity]. Qed.
Lemma inc {A:Set} k(o:term label A):exists n,W.path pos table(equation(word k)(node(num Bits.Inc)[o]))n n(equation(node(num(Bits.Return true))[word(increment k)])o)/\n<=2*length k+1.
Proof. destruct(@Bnd.inc unit k(var tt))as[n[P0 C]];pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>o)Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;rewrite !bnd_word in G;exists n;auto. Qed.
Lemma calc {A:Set} x y(o:term label A):length x=length y->let z:=Al.arithmetic Al.Minus x y false Eq in
 W.path pos table(equation(word x)(node(alu(Al.Calc Al.Minus false Eq))[word y;o]))(3*length x+2)(3*length x+2)(equation(node(alu(Al.Returned(Al.flags z)(Al.ordering z)))[word(Al.digits z);word x;word y])o).
Proof. intros L z;pose proof(@Al.execute unit Al.Minus x y false Eq(var tt)L)as P0;pose proof(@W.transferred _ _ _ _ ar(fun _:unit=>o)Al.pos pos Al.table table(fun _=>eq_refl)ar_rules _ _ _ _ P0)as G;
 cbn[Al.start Al.ret graft place rename sub_graph sub_term map]in G;now rewrite !ar_word in G. Qed.
Lemma select {A:Set} b k(x y z o:term label A):W.path pos table(equation(node(alu(Al.Returned b k))[z;x;y])(node(New Choose)[o]))1 1(choose k z x y o).
Proof. apply W.one,W.firing;destruct k;reflexivity. Qed.
Definition space w(x:option(list bool)):=match x with None=>True|Some v=>length v=w end.
Definition answer x y:=match x,y with Some a,Some b=>Some(Nat.max (S a)b)|_,_=>None end.
Definition numeric:=option_map number.
Theorem product_rank {A:Set} w l r(o:term label A):space w l->space w r->(forall a,l=Some a->S(number a)<2^w)->exists out n,
 W.path pos table(combine(rank l)(rank r)o)n n(returned(rank out)o)/\space w out/\numeric out=answer(numeric l)(numeric r)/\n<=8*w+15.
Proof.
 intros L R0 Bound;destruct l as[x|],r as[y|];cbn[space]in L,R0;cbn[numeric option_map answer].
 2,3:match goal with x:list bool|-_=>exists None,(1+(1+(2+length x)));split;[do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);apply(@erase A x(node(New Absent)[])o)|split;[exact I|split;[reflexivity|lia]]]end.
 2:exists None,(1+1);split;[eapply W.link;[apply W.one,W.firing;reflexivity|apply W.one,W.firing;reflexivity]|split;[exact I|split;[reflexivity|lia]]].
 set(a:=increment x);assert(La:length a=w)by(apply RadixRAMPaths.inc_width;[exact L|apply Bound;reflexivity]);assert(Na:number a=S(number x))by apply increment_value.
 destruct(@inc A x(node(New Inc)[word y;o]))as[i[Pre Ic]];fold a in Pre;pose proof(@calc A a y(node(New Choose)[o])ltac:(lia))as Compare.
 set(z:=Al.arithmetic Al.Minus a y false Eq);cbn zeta in Compare;fold z in Compare;pose proof(@Al.arithmetic_exact Al.Minus a y false Eq ltac:(lia))as[Width[Order _]];fold z in Width,Order.
 assert(Ord:Al.ordering z=(number a?=number y))by(rewrite Order;unfold Al.terminal_order;destruct(number a?=number y);reflexivity).
 rewrite Ord in Compare;set(k:=(number a?=number y));set(win:=match k with Gt=>a|_=>y end);set(loss:=match k with Gt=>y|_=>a end).
 assert(Chosen:W.path pos table(choose k(word(Al.digits z))(word a)(word y)o)((2+length(Al.digits z))+(2+length loss))((2+length(Al.digits z))+(2+length loss))(returned(rank(Some win))o)).
 { unfold win,loss;destruct k. all:eapply W.link;[apply erase|apply erase]. }
 exists(Some win),(1+(1+(i+(1+((3*length a+2)+(1+((2+length(Al.digits z))+(2+length loss))))))));split.
 - do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[exact Pre|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Compare|];eapply W.link;[apply select|exact Chosen].
 - unfold win,loss,k;cbn[space numeric answer option_map];destruct(Nat.compare_spec(number a)(number y)). all:split;[assumption|split;[f_equal;lia|lia]]. Qed.
Definition controls:=[Absent;Value;Extend false;Extend true;Prepend false;Prepend true;Combine;Fail;Left;Inc;Choose;Dispose].
Definition labels:=map Old H.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,H.finite_signature|right;apply in_map];destruct c;try destruct z;try destruct b;cbn;tauto. Qed.
Print Assumptions promote.
Print Assumptions wide_value.
Print Assumptions product_rank.
Print Assumptions signature.
Print Assumptions finite_signature.
