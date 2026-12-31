From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative Intervals Streaming.
From PTSrk.ExplicitPTS.research Require RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive mode:Set:=Body|Lift.
Inductive condition:Set:=Number|Hole|Overflow.
Inductive control:Set:=Compared(m:mode)|Pick(m:mode)(cmp:comparison)|Pred|Sum|Clean(carry:bool)|Out(k:condition).
Inductive label:Set:=Old(s:RadixRAMCursor.label)|New(c:control).
Definition alu s:=Old(RadixRAMCursor.Old s).
Definition cell s:=alu(RadixRAMArithmetic.New s).
Definition cgate s:=Old(RadixRAMCursor.child_l s).
Definition num s:=Old(RadixRAMCursor.num s).
Definition pos k:=match k with Old s=>RadixRAMCursor.pos s|New(Out _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMCursor.aux s|New(Compared _)|New Sum=>2|New(Pick _ _)|New(Clean _)=>4|_=>3 end.
Definition word {A:Set} k:=rename Old(@RadixRAMCursor.word A k).
Definition result {A:Set} k v d j(o:term label A):=equation(node(New(Out k))[v;d;j])o.
Definition start {A:Set} m x d j(o:term label A):=equation x(node(cell(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[d;node(New(Compared m))[j;o]]).
Definition decide {A:Set} m cmp x d j(o:term label A):=match m,cmp with
 |Body,Eq=>result Hole x d j o
 |Body,Gt=>equation x(node(num Bits.Dec)[node(New Pred)[d;j;o]])
 |Lift,Eq|Lift,Gt=>equation x(node(cell(RadixRAMArithmetic.Calc RadixRAMArithmetic.Plus false Eq))[j;node(New Sum)[d;o]])
 |_,_=>result Number x d j o end.
Definition carry_result b:=if b:bool then Overflow else Number.
Definition fresh_rules p c:=let v:=@var label nat in match c,p with
 |Compared m,Old(RadixRAMCursor.Old(RadixRAMArithmetic.New(RadixRAMArithmetic.Returned _ cmp)))=>
   Some(equation(v 0)(node(cgate RadixRAMChild.Discard)[node(New(Pick m cmp))[v 1;v 2;v 3;v 4]]))
 |Pick m cmp,Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))=>
   Some(decide m cmp(v 0)(v 1)(v 2)(v 3))
 |Pred,Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true))))))))))))))))=>
   Some(result Number(v 0)(v 1)(v 2)(v 3))
 |Sum,Old(RadixRAMCursor.Old(RadixRAMArithmetic.New(RadixRAMArithmetic.Returned b _)))=>
   Some(equation(v 1)(node(cgate RadixRAMChild.Discard)[node(New(Clean b))[v 0;v 3;v 2;v 4]]))
 |Clean b,Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))=>
   Some(result(carry_result b)(v 0)(v 1)(v 2)(v 3))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMCursor.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMCursor.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with |x:RadixRAMCursor.label|-_=>destruct x|x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x|x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x
 |x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x|x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x
 |x:Bits.label|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:Bits.op|-_=>destruct x end;try reflexivity.
 all:repeat match goal with b:bool|-_=>destruct b|m:mode|-_=>destruct m|k:comparison|-_=>destruct k end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMCursor.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMCursor.pos pos RadixRAMCursor.aux aux RadixRAMCursor.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMCursor.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMCursor.word A k))=word k.
Proof. unfold word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma erase {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(cgate RadixRAMChild.Discard)[o]))(1+length bs)(1+length bs)(equation(node(cgate RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMCursor.erase unit bs(var tt))as P;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMCursor.pos pos RadixRAMCursor.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma alu_rules x y:table(alu x)(alu y)=option_map(place alu)(RadixRAMArithmetic.table x y).
Proof. unfold alu;rewrite inherited,RadixRAMCursor.inherited;destruct(RadixRAMArithmetic.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma alu_word {A D:Set} k(f:A->term label D):sub_term f(rename alu(@RadixRAMArithmetic.word A k))=word k.
Proof. unfold word,RadixRAMCursor.word,RadixRAMArithmetic.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma calc {A:Set} op x y(o:term label A):length x=length y->let z:=RadixRAMArithmetic.arithmetic op x y false Eq in
 W.path pos table(equation(word x)(node(cell(RadixRAMArithmetic.Calc op false Eq))[word y;o]))(3*length x+2)(3*length x+2)
 (equation(node(cell(RadixRAMArithmetic.Returned(RadixRAMArithmetic.flags z)(RadixRAMArithmetic.ordering z)))[word(RadixRAMArithmetic.digits z);word x;word y])o).
Proof. intros L z;pose proof(@RadixRAMArithmetic.execute unit op x y false Eq(var tt)L)as P.
 pose proof(@W.transferred _ _ _ _ alu(fun _:unit=>o)RadixRAMArithmetic.pos pos RadixRAMArithmetic.table table(fun _=>eq_refl)alu_rules _ _ _ _ P)as Run.
 cbn[RadixRAMArithmetic.start RadixRAMArithmetic.ret graft place rename sub_graph sub_term map]in Run;now rewrite !alu_word in Run. Qed.
Definition esc s:=alu(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.core(RadixRAMChild.Old(RadixRAMBuild.esc s))))).
Lemma scope_rules x y:table(esc x)(esc y)=option_map(place esc)(S.table x y).
Proof. unfold esc;rewrite alu_rules,RadixRAMArithmetic.inherited,RadixRAMPaths.inherited,RadixRAMLiteral.child_rules,RadixRAMChild.inherited,RadixRAMBuild.scope_rules;
 destruct(S.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma scope_word {A D:Set} k(f:A->term label D):sub_term f(rename esc(@S.bitword A k))=word k.
Proof. unfold word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word,S.bitword;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma dec {A:Set} x(o:term label A):exists d,W.path pos table(equation(word x)(node(num Bits.Dec)[o]))d d(equation(node(num(Bits.Return true))[word(Bits.decrement x)])o)/\d<=2*length x+1.
Proof. destruct(@S.decrement_word unit x(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ esc(fun _:unit=>o)S.pos pos S.table table(fun _=>eq_refl)scope_rules _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !scope_word in Run. Qed.
Lemma pick {A:Set} m cmp(x d j o:term label A):W.path pos table(equation(node(cgate RadixRAMChild.Gone)[])(node(New(Pick m cmp))[x;d;j;o]))1 1(decide m cmp x d j o).
Proof. apply W.one,W.firing;destruct m,cmp;reflexivity. Qed.
Definition expected m x d j:=match m with Body=>match x?=d with Eq=>None|Lt=>Some x|Gt=>Some(pred x)end
 |Lift=>Some(if x<?d then x else x+j)end.
Definition describes (w:nat)(k:condition)(v:list bool)(expected:option nat):=match k with Hole=>expected=None|Number=>expected=Some(number v)
 |Overflow=>exists x,expected=Some x/\2^w<=x end.
Theorem normalize {A:Set} m w x d j(o:term label A):length x=w->length d=w->length j=w->
 exists k v n,W.path pos table(start m(word x)(word d)(word j)o)n n(result k(word v)(word d)(word j)o)/\
 length v=w/\describes w k v(expected m(number x)(number d)(number j))/\n<=9*w+12.
Proof.
 intros X D J;set(z:=RadixRAMArithmetic.arithmetic RadixRAMArithmetic.Minus x d false Eq).
 destruct(@RadixRAMArithmetic.arithmetic_exact RadixRAMArithmetic.Minus x d false Eq ltac:(lia))as[Z[C _]];fold z in Z,C.
 assert(Ord:RadixRAMArithmetic.ordering z=(number x?=number d))by(rewrite C;unfold RadixRAMArithmetic.terminal_order;destruct(number x?=number d);reflexivity).
 set(k:=number x?=number d);pose proof(@calc A RadixRAMArithmetic.Minus x d(node(New(Compared m))[word j;o])ltac:(lia))as P;cbv zeta in P;fold z in P;rewrite Ord in P;fold k in P.
 assert(B:W.path pos table(start m(word x)(word d)(word j)o)((3*length x+2)+(1+((1+length(RadixRAMArithmetic.digits z))+1)))
   ((3*length x+2)+(1+((1+length(RadixRAMArithmetic.digits z))+1)))(decide m k(word x)(word d)(word j)o)).
 { eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply pick]. }
 assert(F:forall m k, m=Lift->k=Eq\/k=Gt->forall(rest:term label A),exists b v n,W.path pos table(decide m k(word x)(word d)(word j)rest)n n(result b(word v)(word d)(word j)rest) /\
    length v=w/\describes w b v(Some(number x+number j))/\n<=4*w+6).
 { intros mm kk Mm Hk rest;subst mm;destruct Hk as [A1|A1];subst kk;set(s:=RadixRAMArithmetic.arithmetic RadixRAMArithmetic.Plus x j false Eq);
   destruct(@RadixRAMArithmetic.arithmetic_exact RadixRAMArithmetic.Plus x j false Eq ltac:(lia))as[Len[_ SumEq]];fold s in Len,SumEq;
   exists(carry_result(RadixRAMArithmetic.flags s)),(RadixRAMArithmetic.digits s),((3*length x+2)+(1+((1+length x)+1)));split.
   all:try solve[eapply W.link;[apply calc;lia|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]].
   all:split;[lia|split;[|lia]];unfold RadixRAMArithmetic.numerical in SumEq;rewrite X in SumEq;destruct(RadixRAMArithmetic.flags s);cbn[describes carry_result Nat.b2n]in *;[exists(number x+number j);split;[reflexivity|lia]|f_equal;lia]. }
 unfold expected;unfold k in B;destruct m;destruct(Nat.compare_spec(number x)(number d))as[He|Hl|Hg];cbn[decide]in B.
 - exists Hole,x,((3*length x+2)+(1+((1+length(RadixRAMArithmetic.digits z))+1)));split;[exact B|split;[exact X|split;[reflexivity|lia]]].
 - exists Number,x,((3*length x+2)+(1+((1+length(RadixRAMArithmetic.digits z))+1)));split;[exact B|split;[exact X|split;[reflexivity|lia]]].
 - destruct(@dec A x(node(New Pred)[word d;word j;o]))as[n[Pr Cost]];exists Number,(Bits.decrement x),(((3*length x+2)+(1+((1+length(RadixRAMArithmetic.digits z))+1)))+(n+1)).
   split;[eapply W.link;[exact B|];eapply W.link;[exact Pr|apply W.one,W.firing;reflexivity]|rewrite Bits.dec_length;cbn[describes];rewrite Bits.dec_value by lia;split;[exact X|split;[reflexivity|lia]]].
 - destruct(F Lift Eq eq_refl (or_introl eq_refl)o)as[b[v[n[Run[Len[Law Cost]]]]]];exists b,v,(((3*length x+2)+(1+((1+length(RadixRAMArithmetic.digits z))+1)))+n);split;[eapply W.link;eassumption|rewrite(proj2(Nat.ltb_ge (number x)(number d))ltac:(lia));split;[exact Len|split;[exact Law|lia]]].
 - exists Number,x,((3*length x+2)+(1+((1+length(RadixRAMArithmetic.digits z))+1)));split;[exact B|rewrite(proj2(Nat.ltb_lt _ _) Hl);split;[exact X|split;[reflexivity|lia]]].
 - destruct(F Lift Gt eq_refl (or_intror eq_refl)o)as[b[v[n[Run[Len[Law Cost]]]]]];exists b,v,(((3*length x+2)+(1+((1+length(RadixRAMArithmetic.digits z))+1)))+n);split;[eapply W.link;eassumption|rewrite(proj2(Nat.ltb_ge (number x)(number d))ltac:(lia));split;[exact Len|split;[exact Law|lia]]].
Qed.

Definition controls:=[Pred;Sum;Clean false;Clean true;Out Number;Out Hole;Out Overflow]++flat_map(fun m=>[Compared m;Pick m Eq;Pick m Lt;Pick m Gt])[Body;Lift].
Definition labels:=map Old RadixRAMCursor.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMCursor.finite_signature|right;apply in_map];
 destruct c;try destruct m;try destruct cmp;try destruct k;try destruct carry;cbn;tauto. Qed.
Print Assumptions normalize.
Print Assumptions finite_signature.
Print Assumptions signature.
