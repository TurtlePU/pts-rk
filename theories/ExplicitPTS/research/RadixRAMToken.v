From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative Intervals Streaming.
From PTSrk.ExplicitPTS.research Require RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive token_class:Set:=Rank|Global|Index|Pi|Lam|Ap|ZeroRank.
Definition class_of s:=match S.F.tag_of s with rSort _=>Rank|rGlobal _=>Global|rVar _=>Index
 |rPi=>Pi|rLam=>Lam|rApp=>Ap|_=>ZeroRank end.
Definition field k n:=match k with Rank=>rank_token n|Global=>global_token n|Index=>index_token n|Pi=>binary_token ClosedTarget.prod_tag
 |Lam=>binary_token ClosedTarget.lam_tag|Ap=>binary_token ClosedTarget.app_tag|ZeroRank=>rank_token 0 end.
Lemma classified s a:RadixRAMCursor.content s a=field(class_of s)(number a).
Proof. unfold RadixRAMCursor.content,S.scope_tag,class_of;cbn[fst snd];destruct(S.F.tag_of s);cbn[load_arg];try destruct(number a=?0);reflexivity. Qed.
Inductive relation:Set:=Digits|ZeroL|ZeroR|Constant(b:bool).
Definition quality p q:=match p,q with Rank,Rank|Index,Index|Global,Global=>Digits|Rank,ZeroRank=>ZeroL|ZeroRank,Rank=>ZeroR
 |Pi,Pi|Lam,Lam|Ap,Ap|ZeroRank,ZeroRank=>Constant true|_,_=>Constant false end.
Definition compare r p q:=match r with Digits=>p=?q|ZeroL=>p=?0|ZeroR=>q=?0|Constant b=>b end.
Lemma compare_exact u v x y:compare(quality u v)x y=true<->field u x=field v y.
Proof. destruct u,v;cbn[quality compare field];try rewrite Nat.eqb_eq;split;congruence. Qed.
Definition meaning m shift (c:Streaming.cell):=match m with RadixRAMIndex.Body=>match Streaming.instruction c with inl t=>Some t|inr _=>None end
 |RadixRAMIndex.Lift=>Some(Streaming.lifted shift c)end.
Definition normalized w s k v m a d j:=match k with
 |RadixRAMIndex.Number=>meaning m(number j)(RadixRAMCursor.content s a,number d)=Some(RadixRAMCursor.content s v)
 |RadixRAMIndex.Hole=>meaning m(number j)(RadixRAMCursor.content s a,number d)=None
 |RadixRAMIndex.Overflow=>exists i,meaning m(number j)(RadixRAMCursor.content s a,number d)=Some(index_token i)/\2^w<=i end.
Inductive control:Set:=Clone(m:RadixRAMIndex.mode)(s:R.small)|Save(s:R.small)|Normalized(k:RadixRAMIndex.condition)(s:R.small)
 |DropRight(b:bool)|UseZero|DropValue|Post(b:bool)|Answer(b:bool).
Inductive label:Set:=Old(s:RadixRAMIndex.label)|New(c:control).
Definition cur s:=Old(RadixRAMIndex.Old s).
Definition row s:=cur(RadixRAMCursor.row s).
Definition num s:=cur(RadixRAMCursor.num s).
Definition drop s:=cur(RadixRAMCursor.child_l s).
Definition pos k:=match k with Old s=>RadixRAMIndex.pos s|New(Normalized _ _)|New(Answer _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMIndex.aux s|New(Normalized _ _)=>4|New(Clone _ _)=>3|New(Save _)|New(DropRight _)|New UseZero=>2
 |New(Post _)|New DropValue=>1|New(Answer _)=>0 end.
Definition word {A:Set} k:=rename Old(@RadixRAMIndex.word A k).
Definition emitted {A:Set} k s v raw d j(o:term label A):=equation(node(New(Normalized k s))[v;raw;d;j])o.
Definition normalize {A:Set} m s x d j(o:term label A):=equation x(node(row Rows.Copy)[node(New(Clone m s))[d;j;o]]).
Definition arithmetic {A:Set} m x d j(o:term label A):=equation x(node(Old(RadixRAMIndex.cell(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq)))[d;node(Old(RadixRAMIndex.New(RadixRAMIndex.Compared m)))[j;o]]).
Definition cloned {A:Set} m s x keep d j(o:term label A):=match class_of s with Index=>arithmetic m x d j(node(New(Save s))[keep;o])
 |_=>emitted RadixRAMIndex.Number s x keep d j o end.
Definition answer {A:Set} b(o:term label A):=equation(node(New(Answer b))[])o.
Definition digits {A:Set} x y(o:term label A):=equation x(node(num(Bits.EQ true))[y;node(New DropValue)[o]]).
Definition check {A:Set} k x y(o:term label A):=match k with Digits=>digits x y o|ZeroL=>equation y(node(drop RadixRAMChild.Discard)[node(New UseZero)[x;o]])
 |ZeroR=>equation x(node(drop RadixRAMChild.Discard)[node(New UseZero)[y;o]])|Constant b=>equation x(node(drop RadixRAMChild.Discard)[node(New(DropRight b))[y;o]])end.
Definition fresh_rules p c:=let v:=@var label nat in match c,p with
 |Clone m s,Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))=>Some(cloned m s(v 0)(v 1)(v 2)(v 3)(v 4))
 |Save s,Old(RadixRAMIndex.New(RadixRAMIndex.Out k))=>Some(emitted k s(v 0)(v 3)(v 1)(v 2)(v 4))
 |DropRight b,Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))=>Some(equation(v 0)(node(drop RadixRAMChild.Discard)[node(New(Post b))[v 1]]))
 |UseZero,Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))=>Some(digits(v 0)(word [])(v 1))
 |DropValue,Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return b)))))))))))))))))=>Some(equation(v 0)(node(drop RadixRAMChild.Discard)[node(New(Post b))[v 1]]))
 |Post b,Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))=>Some(answer b(v 0))|_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMIndex.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMIndex.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with |x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x|x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x|x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x
 |x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x|x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x
 |x:Bits.label|-_=>destruct x|x:RadixRAMIndex.control|-_=>destruct x|x:Rows.local|-_=>destruct x|x:Rows.label|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:Bits.op|-_=>destruct x end;try reflexivity.
 all:try solve[destruct(class_of s)eqn:K;unfold tested,fresh_rules,cloned;now rewrite K]. all:repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMIndex.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMIndex.pos pos RadixRAMIndex.aux aux RadixRAMIndex.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMIndex.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMIndex.word A k))=word k.
Proof. unfold word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma cur_rules x y:table(cur x)(cur y)=option_map(place cur)(RadixRAMCursor.table x y).
Proof. unfold cur;rewrite inherited,RadixRAMIndex.inherited;destruct(RadixRAMCursor.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma cur_word {A D:Set} k(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.word A k))=word k.
Proof. unfold word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma erase {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(drop RadixRAMChild.Discard)[o]))(1+length bs)(1+length bs)(equation(node(drop RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMIndex.erase unit bs(var tt))as P;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMIndex.pos pos RadixRAMIndex.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)
 (equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@RadixRAMCursor.copy unit k(var tt))as P;pose proof(@W.transferred _ _ _ _ cur(fun _:unit=>o)RadixRAMCursor.pos pos RadixRAMCursor.table table(fun _=>eq_refl)cur_rules _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !cur_word in Run. Qed.
Definition lit s:=cur(RadixRAMCursor.paths(RadixRAMPaths.Old s)).
Lemma lit_rules x y:table(lit x)(lit y)=option_map(place lit)(RadixRAMLiteral.table x y).
Proof. unfold lit;rewrite cur_rules,RadixRAMCursor.path_rules,RadixRAMPaths.inherited;destruct(RadixRAMLiteral.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma lit_word {A D:Set} k(f:A->term label D):sub_term f(rename lit(@RadixRAMLiteral.word A k))=word k.
Proof. unfold word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma equal_words {A:Set} p q(o:term label A):exists d,W.path pos table(equation(word p)(node(num(Bits.EQ true))[word q;o]))d d
 (equation(node(num(Bits.Return(number p=?number q)))[word p])o)/\d<=3*length p+length q+2.
Proof. destruct(@RadixRAMLiteral.equal_words unit p q(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ lit(fun _:unit=>o)RadixRAMLiteral.pos pos RadixRAMLiteral.table table(fun _=>eq_refl)lit_rules _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !lit_word in Run. Qed.
Lemma variable {A:Set} m w x d j(o:term label A):length x=w->length d=w->length j=w->
 exists k v n,W.path pos table(arithmetic m(word x)(word d)(word j)o)n n(equation(node(Old(RadixRAMIndex.New(RadixRAMIndex.Out k)))[word v;word d;word j])o)/\
 length v=w/\RadixRAMIndex.describes w k v(RadixRAMIndex.expected m(number x)(number d)(number j))/\n<=9*w+12.
Proof. intros X D J;destruct(@RadixRAMIndex.normalize unit m w x d j(var tt) X D J)as[k[v[n[P[L[Law C]]]]]];exists k,v,n;split;[|auto].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMIndex.pos pos RadixRAMIndex.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[RadixRAMIndex.start RadixRAMIndex.result graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma index_meaning m s a d j:class_of s=Index->meaning m(number j)(RadixRAMCursor.content s a,number d)=
 option_map index_token(RadixRAMIndex.expected m(number a)(number d)(number j)).
Proof. intros K;rewrite classified,K;destruct m;cbn[meaning field Streaming.instruction Streaming.lifted RadixRAMIndex.expected];destruct(number a?=number d);reflexivity. Qed.
Lemma ordinary_meaning m s a d j:class_of s<>Index->meaning m(number j)(RadixRAMCursor.content s a,number d)=Some(RadixRAMCursor.content s a).
Proof. rewrite classified;destruct(class_of s),m;intros;try congruence;reflexivity. Qed.
Lemma clone_hit {A:Set} m s(x keep d j o:term label A):W.path pos table(equation(node(row Rows.Copied)[x;keep])(node(New(Clone m s))[d;j;o]))1 1(cloned m s x keep d j o).
Proof. apply W.one,W.firing;change(Some(sub_graph(load(node(row Rows.Copied)[x;keep])[x;keep;d;j;o])(cloned m s(var 0)(var 1)(var 2)(var 3)(var 4)))=Some(cloned m s x keep d j o));unfold cloned;destruct(class_of s);reflexivity. Qed.
Theorem normalize_cell {A:Set} m w s a d j(o:term label A):length a=w->length d=w->length j=w->
 exists k v n,W.path pos table(normalize m s(word a)(word d)(word j)o)n n(emitted k s(word v)(word a)(word d)(word j)o)/\
 length v=w/\normalized w s k v m a d j/\n<=11*w+15.
Proof.
 intros La Ld Lj;destruct(@variable A m w a d j(node(New(Save s))[word a;o]) La Ld Lj)as[k[v[n[P[Lv[Read C]]]]]].
 pose proof(@clone_hit A m s(word a)(word a)(word d)(word j)o)as Cl;unfold cloned in Cl;destruct(class_of s)eqn:Kind.
 all:try solve[exists RadixRAMIndex.Number,a,((1+2*length a)+1);split;[eapply W.link;[apply copy|exact Cl]|split;[exact La|split;[apply ordinary_meaning;congruence|lia]]]].
 exists k,v,((1+2*length a)+(1+(n+1)));split;[eapply W.link;[apply copy|];eapply W.link;[exact Cl|];eapply W.link;[exact P|apply W.one,W.firing;reflexivity]|].
 split;[exact Lv|split;[|lia]];destruct k;cbn[normalized RadixRAMIndex.describes]in Read|-*;rewrite(index_meaning _ _ _ _ _ Kind);
 [rewrite Read,classified,Kind;reflexivity|now rewrite Read|destruct Read as[i[E K]];exists i;now rewrite E].
Qed.
Lemma numeric {A:Set} p q(o:term label A):exists d,W.path pos table(digits(word p)(word q)o)d d(answer(number p=?number q)o)/\d<=4*length p+length q+5.
Proof. destruct(@equal_words A p q(node(New DropValue)[o]))as[d[P C]];exists(d+(1+((1+length p)+1)));split;[|lia].
 eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]. Qed.
Lemma check_relation {A:Set} r p q(o:term label A):exists d,W.path pos table(check r(word p)(word q)o)d d(answer(compare r(number p)(number q))o)/\d<=4*(length p+length q)+8.
Proof.
 destruct r as[| | |b];cbn[compare check].
 - destruct(@numeric A p q o)as[d[P C]];exists d;split;[exact P|lia].
 - destruct(@numeric A p [] o)as[d[P C]];exists((1+length q)+(1+d));split;[|cbn[length]in C;lia].
   eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|exact P].
 - destruct(@numeric A q [] o)as[d[P C]];exists((1+length p)+(1+d));split;[|cbn[length]in C;lia].
   eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|exact P].
 - exists((1+length p)+(1+((1+length q)+1)));split;[|lia];eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|];
   eapply W.link;[apply erase|apply W.one,W.firing;reflexivity].
Qed.
Theorem equal_cells {A:Set} s t p q(o:term label A):exists b d,W.path pos table(check(quality(class_of s)(class_of t))(word p)(word q)o)d d(answer b o)/\
 (b=true<->RadixRAMCursor.content s p=RadixRAMCursor.content t q)/\d<=4*(length p+length q)+8.
Proof. destruct(@check_relation A(quality(class_of s)(class_of t)) p q o)as[d[P C]];eexists;exists d;split;[exact P|split;[rewrite !classified;apply compare_exact|exact C]]. Qed.
Definition controls:=[DropRight false;DropRight true;UseZero;DropValue;Post false;Post true;Answer false;Answer true]++
 flat_map(fun s=>[Clone RadixRAMIndex.Body s;Clone RadixRAMIndex.Lift s;Save s;Normalized RadixRAMIndex.Number s;Normalized RadixRAMIndex.Hole s;Normalized RadixRAMIndex.Overflow s])R.smalls.
Definition labels:=map Old RadixRAMIndex.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMIndex.finite_signature|right;apply in_map];unfold controls;
 apply in_or_app;destruct c;try solve[left;try destruct b;cbn;tauto]. all:right;apply in_flat_map;exists s;split;[apply R.all_small|try destruct k;try destruct m;cbn;tauto]. Qed.
Print Assumptions normalize_cell.
Print Assumptions equal_cells.
Print Assumptions finite_signature.
Print Assumptions signature.
