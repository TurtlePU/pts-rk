From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative Intervals Streaming PairSchedule NetALU.
From PTSrk.ExplicitPTS.research Require RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** The second header is consumed here. Its only later use is to choose
    one of five comparison operations. Keep that choice across normalization,
    retaining the first header for reconstruction. *)
Definition relation s t:=RadixRAMToken.quality(RadixRAMToken.class_of s)(RadixRAMToken.class_of t).
Definition modes:=[RadixRAMToken.Digits;RadixRAMToken.ZeroL;RadixRAMToken.ZeroR;
                    RadixRAMToken.Constant false;RadixRAMToken.Constant true].
Lemma all_modes m:In m modes.
Proof. destruct m as[| | |[]];cbn;tauto. Qed.
Inductive control:Set:=Take|Select(s:R.small)|Start(s:R.small)(m:RadixRAMToken.relation)|Test(m:RadixRAMToken.relation)|Keep(s:R.small)|Restore(s:R.small)|Done(b:bool).
Inductive label:Set:=Old(s:RadixRAMToken.label)|New(c:control).
Definition cgate s:=Old(RadixRAMToken.cur(RadixRAMCursor.New s)).
Definition drop s:=Old(RadixRAMToken.drop s).
Definition tk s:=Old(RadixRAMToken.New s).
Definition num s:=Old(RadixRAMToken.num s).
Definition row s:=Old(RadixRAMToken.row s).
Definition pos k:=match k with Old s=>RadixRAMToken.pos s|New(Done _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMToken.aux s|New(Select _)=>5|New(Start _ _)=>7|New(Test _)=>4|New(Keep _)=>6|_=>3 end.
Definition word {A:Set} k:=rename Old(@RadixRAMToken.word A k).
Fixpoint entries {A:Set}(xs:list I.entry):term label A:=match xs with []=>node(cgate RadixRAMCursor.ListEnd)[]|((s,a),d)::ys=>node(cgate(RadixRAMCursor.ListCons s))[word a;word d;entries ys]end.
Definition run {A:Set} x y j(o:term label A):=equation x(node(New Take)[y;j;o]).
Definition done {A:Set} b x y j(o:term label A):=equation(node(New(Done b))[x;y;j])o.
Definition normalize {A:Set} m s a d j(o:term label A):=equation a(node(row Rows.Copy)[node(tk(RadixRAMToken.Clone m s))[d;j;o]]).
Definition digits {A:Set} x y(o:term label A):=equation x(node(num(Bits.EQ true))[y;node(tk RadixRAMToken.DropValue)[o]]).
Definition zero {A:Set}:term label A:=word [].
Definition check {A:Set} k x y(o:term label A):=match k with RadixRAMToken.Digits=>digits x y o
 |RadixRAMToken.ZeroL=>equation y(node(drop RadixRAMChild.Discard)[node(tk RadixRAMToken.UseZero)[x;o]])
 |RadixRAMToken.ZeroR=>equation x(node(drop RadixRAMChild.Discard)[node(tk RadixRAMToken.UseZero)[y;o]])
 |RadixRAMToken.Constant b=>equation x(node(drop RadixRAMChild.Discard)[node(tk(RadixRAMToken.DropRight b))[y;o]])end.
Definition select_mode k m:=match k with RadixRAMIndex.Number=>m|_=>RadixRAMToken.Constant false end.
Definition policy k s t:=select_mode k (relation s t).
Definition keep {A:Set} s b a d j l r(o:term label A):=if b:bool then run l r j(node(New(Restore s))[a;d;o])else done false(node(cgate(RadixRAMCursor.ListCons s))[a;d;l])r j o.
Definition fresh_rules p c:=let v:=@var label nat in match c,p with
 |Take,Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New RadixRAMCursor.ListEnd)))=>
  Some(done true(node(cgate RadixRAMCursor.ListEnd)[])(v 0)(v 1)(v 2))
 |Take,Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New(RadixRAMCursor.ListCons s))))=>
  Some(equation(v 3)(node(New(Select s))[v 0;v 1;v 2;v 4;v 5]))
 |Select s,Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New RadixRAMCursor.ListEnd)))=>
  Some(done false(node(cgate(RadixRAMCursor.ListCons s))[v 0;v 1;v 2])(node(cgate RadixRAMCursor.ListEnd)[])(v 3)(v 4))
 |Select s,Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New(RadixRAMCursor.ListCons t))))=>
  Some(equation(v 1)(node(drop RadixRAMChild.Discard)[node(New(Start s (relation s t)))[v 3;v 4;v 6;v 0;v 5;v 2;v 7]]))
 |Start s m,Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))=>
  Some(normalize RadixRAMIndex.Lift s(v 0)(v 1)(v 2)(node(New(Test m))[v 3;v 4;v 5;v 6]))
 |Test m,Old(RadixRAMToken.New(RadixRAMToken.Normalized k s))=>
  Some(check(select_mode k m)(v 0)(v 4)(node(New(Keep s))[v 1;v 2;v 3;v 5;v 6;v 7]))
 |Keep s,Old(RadixRAMToken.New(RadixRAMToken.Answer b))=>Some(keep s b(v 0)(v 1)(v 2)(v 3)(v 4)(v 5))
 |Restore s,New(Done b)=>Some(done b(node(cgate(RadixRAMCursor.ListCons s))[v 3;v 4;v 0])(v 1)(v 2)(v 5))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMToken.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMToken.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with |x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x|x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMToken.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity.
 all:try solve[destruct(select_mode k m)eqn:K;unfold tested,fresh_rules,check;rewrite K;reflexivity].
 all:repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMToken.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMToken.pos pos RadixRAMToken.aux aux RadixRAMToken.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMToken.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMToken.word A k))=word k.
Proof. unfold word,RadixRAMToken.word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma erase {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(drop RadixRAMChild.Discard)[o]))(1+length bs)(1+length bs)(equation(node(drop RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMToken.erase unit bs(var tt))as P;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMToken.pos pos RadixRAMToken.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma compare_value {A:Set} mode a b(o:term label A):exists d,W.path pos table(check mode(word a)(word b)o)d d(equation(node(tk(RadixRAMToken.Answer(RadixRAMToken.compare mode(number a)(number b))))[])o)/\d<=4*(length a+length b)+8.
Proof. destruct(@RadixRAMToken.check_relation unit mode a b(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMToken.pos pos RadixRAMToken.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 destruct mode;cbn[RadixRAMToken.check RadixRAMToken.digits RadixRAMToken.answer graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma normalize_cell {A:Set} m w s a d j(o:term label A):length a=w->length d=w->length j=w->
 exists k v n,W.path pos table(normalize m s(word a)(word d)(word j)o)n n(equation(node(tk(RadixRAMToken.Normalized k s))[word v;word a;word d;word j])o)/\
 length v=w/\RadixRAMToken.normalized w s k v m a d j/\n<=11*w+15.
Proof. intros La Ld Lj;destruct(@RadixRAMToken.normalize_cell unit m w s a d j(var tt) La Ld Lj)as[k[v[n[P[L[Law C]]]]]];exists k,v,n;split;[|auto].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMToken.pos pos RadixRAMToken.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[RadixRAMToken.normalize RadixRAMToken.emitted graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Definition same_token p q:=if token_eq p q then true else false.
Lemma same_spec p q:same_token p q=true<->p=q. Proof. unfold same_token;destruct(token_eq p q);intuition congruence. Qed.
Definition payload(r:I.entry):=fst(RadixRAMCursor.observe r).
Fixpoint strip ts (ys:list I.entry):bool*list I.entry:=match ts with []=>(true,ys)|u::us=>match ys with []=>(false,[])|y::ys=>
 if same_token u(payload y)then strip us ys else(false,ys)end end.
Lemma strip_size ts:forall ys,length(snd(strip ts ys))<=length ys.
Proof. induction ts;intros[|y ys];cbn[strip snd length];try lia;destruct(same_token a(payload y));[specialize(IHts ys)|cbn];lia. Qed.
Lemma strip_append ts:forall ss ys,strip(ts++ss)ys=let '(ok,z):=strip ts ys in if ok then strip ss z else(false,z).
Proof. induction ts;intros ss ys;[reflexivity|destruct ys as[|y ys];cbn[List.app strip];[reflexivity|destruct(same_token a(payload y));auto]]. Qed.
Lemma strip_success ts:forall ys z,strip ts ys=(true,z)->map payload ys=ts++map payload z.
Proof. induction ts;intros ys z N;[now injection N as <-|destruct ys;try discriminate;cbn[strip]in N;destruct(same_token a(payload e))eqn:C;try discriminate;apply same_spec in C;cbn[map List.app];rewrite(IHts _ _ N),C;reflexivity]. Qed.
Lemma strip_complete ts:forall ys zs,map payload ys=ts++zs->exists z,strip ts ys=(true,z)/\map payload z=zs.
Proof. induction ts;intros ys zs H;[exists ys;auto|destruct ys as[|y ys];try discriminate;injection H as A B;cbn[strip];rewrite (proj2(same_spec _ _)(eq_sym A));now apply IHts]. Qed.
Lemma test_hit {A:Set} k s t(v a d j b l r o:term label A):W.path pos table(equation(node(tk(RadixRAMToken.Normalized k s))[v;a;d;j])(node(New(Test (relation s t)))[b;l;r;o]))1 1
 (check(policy k s t)v b(node(New(Keep s))[a;d;j;l;r;o])).
Proof. apply W.one,W.firing;change(Some(sub_graph(load(node(tk(RadixRAMToken.Normalized k s))[v;a;d;j])[v;a;d;j;b;l;r;o])
 (check(policy k s t)(var 0)(var 4)(node(New(Keep s))[var 1;var 2;var 3;var 5;var 6;var 7])))=Some(check(policy k s t)v b(node(New(Keep s))[a;d;j;l;r;o])));destruct(policy k s t);reflexivity. Qed.
Lemma kept {A:Set} s eq(a d j l r o:term label A):W.path pos table(equation(node(tk(RadixRAMToken.Answer eq))[])(node(New(Keep s))[a;d;j;l;r;o]))1 1(keep s eq a d j l r o).
Proof. apply W.one,W.firing;destruct eq;reflexivity. Qed.
Lemma too_large w n s a:2^w<=n->length a=w->index_token n<>RadixRAMCursor.content s a.
Proof. intros B W;rewrite RadixRAMToken.classified;destruct(RadixRAMToken.class_of s);try discriminate;intro E;injection E as N;pose proof(word_range a);subst;lia. Qed.
Lemma choice w k v s a d j t b:RadixRAMToken.normalized w s k v RadixRAMIndex.Lift a d j->length b=w->
 RadixRAMToken.compare(policy k s t)(number v)(number b)=same_token(Streaming.lifted(number j)(RadixRAMCursor.content s a,number d))(RadixRAMCursor.content t b).
Proof. intros Law B;apply Bool.eq_true_iff_eq;rewrite same_spec;destruct k;cbn[RadixRAMToken.normalized RadixRAMToken.meaning]in Law.
 - injection Law as E;change (Streaming.lifted(number j)(RadixRAMCursor.content s a,number d)=RadixRAMCursor.content s v)in E;rewrite E;unfold policy,select_mode,relation;rewrite RadixRAMToken.compare_exact,!RadixRAMToken.classified;tauto.
 - discriminate Law.
 - destruct Law as[n[E Bound]];injection E as H;change(Streaming.lifted(number j)(RadixRAMCursor.content s a,number d)=index_token n)in H;rewrite H;cbn[policy select_mode RadixRAMToken.compare];pose proof(@too_large w n t b Bound B);intuition congruence.
Qed.
Lemma step {A:Set} w s t a b d h xs ys j(o:term label A):length a=w->length d=w->length b=w->length h=w->length j=w->
 let bit:=same_token(Streaming.lifted(number j)(RadixRAMCursor.content s a,number d))(RadixRAMCursor.content t b)in exists n,
 W.path pos table(run(entries((s,a,d)::xs))(entries((t,b,h)::ys))(word j)o)n n(keep s bit(word a)(word d)(word j)(entries xs)(entries ys)o)/\n<=20*w+31.
Proof. intros A1 D B H J bit;destruct(@normalize_cell A RadixRAMIndex.Lift w s a d j(node(New(Test (relation s t)))[word b;entries xs;entries ys;o]) A1 D J)as[k[v[f[P[L[Law C]]]]]].
 destruct(@compare_value A(policy k s t)v b(node(New(Keep s))[word a;word d;word j;entries xs;entries ys;o]))as[g[Q K]];rewrite(@choice w k v s a d j t b Law B)in Q;fold bit in Q.
 exists(1+(1+((1+length h)+(1+(f+(1+(g+1)))))));split;[|lia].
 do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|].
 eapply W.link;[apply (@test_hit A k s t)|];eapply W.link;[exact Q|apply kept]. Qed.
Definition shifted j(xs:list I.entry):=map(fun r=>Streaming.lifted(number j)(RadixRAMCursor.observe r))xs.
Theorem prefix {A:Set} w xs:Forall(I.uniform w)xs->forall ys j(o:term label A),Forall(I.uniform w)ys->length j=w->
 let '(ok,z):=strip(shifted j xs)ys in exists n,W.path pos table(run(entries xs)(entries ys)(word j)o)n n(done ok(entries xs)(entries z)(word j)o)/\
 n<=(length ys-length z+1)*(20*w+34).
Proof.
 induction 1 as[|[[s a]d]xs [A1 D]U IH];intros ys j o Y J.
 - exists 1;split;[apply W.one,W.firing;reflexivity|rewrite Nat.sub_diag;lia].
 - destruct ys as[|[[t b]h]ys];[exists 2;split;[eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]|cbn[length];lia]|].
   inversion Y as[|v l V All];subst v l;destruct V as[B H];cbn[fst snd]in A1,D,B,H.
   destruct(@step A w s t a b d h xs ys j o A1 D B H J)as[n[P C]].
   change(shifted j((s,a,d)::xs))with(Streaming.lifted(number j)(RadixRAMCursor.content s a,number d)::shifted j xs).
   cbn[strip payload RadixRAMCursor.observe fst];destruct(same_token _ _)eqn:E;try rewrite E in P;cbn[keep]in P.
   + specialize(IH ys j(node(New(Restore s))[word a;word d;o])All J);pose proof(strip_size(shifted j xs)ys)as Len.
     destruct(strip(shifted j xs)ys)as[ok z];cbn[snd]in Len;destruct IH as[f[G K]];exists(n+(f+1));split;
     [eapply W.link;[exact P|];eapply W.link;[exact G|apply W.one,W.firing;reflexivity]|].
     cbn[length];replace(S(length ys)-length z+1)with(S(length ys-length z+1))by lia;cbn[Nat.mul];lia.
   + exists n;split;[exact P|cbn[length];nia].
Qed.
Definition controls:=[Take;Done false;Done true]++(map Test modes++
 flat_map(fun s=>[Select s;Keep s;Restore s]++map(Start s)modes)R.smalls).
Definition labels:=map Old RadixRAMToken.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof.
 unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMToken.finite_signature|right;apply in_map].
 unfold controls;apply in_or_app;destruct c as[|s|s m|m|s|s|b];try solve[left;try destruct b;cbn;tauto].
 all:right;apply in_or_app;try solve[left;apply in_map,all_modes].
 all:right;apply in_flat_map;exists s;split;[apply R.all_small|apply in_or_app;first[left;cbn;tauto|right;apply in_map,all_modes]].
Qed.
Print Assumptions prefix.
Print Assumptions strip_success.
Print Assumptions signature.
Print Assumptions finite_signature.
