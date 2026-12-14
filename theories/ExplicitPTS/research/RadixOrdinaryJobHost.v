From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetALU RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryDecide RadixOrdinaryStage RadixOrdinaryExpr RadixOrdinaryPoint RadixOrdinaryMaterial RadixOrdinaryJob RadixOrdinaryPointRun RadixRAMTrie RadixRAMArithmetic.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive ctl:Set:=Take|Ptr|Dup(carry:bool)|Emit(a b:bool)|Twin|Open|Root|Head|Left|L|Right|R|First|Last(good:bool).
Inductive label:Set:=K(s:RadixOrdinaryDecide.label)|C(c:ctl).
Definition Ord j:=K(RadixOrdinaryDecide.ord j).
Definition office p:=K(RadixOrdinaryDecide.office p).
Definition native_mem s:=K(RadixOrdinaryDecide.mem s).
Definition hd h:=K(RadixOrdinaryDecide.hd h).
Definition ap s:=K(RadixOrdinaryDecide.ar s).
Definition c {U:Set} k(xs:list(term label U)):=node(C k)xs.
Definition prev {U:Set} k(xs:list(term label U)):=node(K(RadixOrdinaryDecide.C k))xs.
Definition pos k:=match k with K s=>RadixOrdinaryDecide.pos s|C Twin=>true|_=>false end.
Definition aux k:=match k with K s=>RadixOrdinaryDecide.aux s|C(Dup _)|C(Emit _ _)=>1|C Twin=>2|C Take|C Left=>5|C(Last _)=>4
 |C Ptr|C Open|C Root|C L|C Right|C First=>6|C Head|C R=>7 end.
Definition v:=@var label nat.
Definition digit {U:Set} b x:=@node label U(hd(Digit b))[x].
Definition nilw {U:Set}:=@node label U(hd E)[].
Definition read {U:Set} m p(o:term label U):=equation m(node(native_mem(RadixRAMTrie.New RadixRAMTrie.Read))[p;o]).
Definition cmp {U:Set} x y(o:term label U):=equation x(node(ap(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[y;o]).
Definition final {U:Set} yes(synth t z o:term label U):=(node(K(RadixOrdinaryDecide.ct(RadixRAMContract.New(RadixRAMContract.Checked yes))))[synth],prev RadixOrdinaryDecide.Final[t;z;o]).
Fixpoint releases {U:Set}(xs:list(term label U))(a b:term label U):term label U*term label U:=match xs with []=>(a,b)|x::ys=>let '(l,r):=releases ys a b in(x,prev RadixOrdinaryDecide.Clear[l;r])end.
Definition clear {U:Set} xs(a b:term label U):=let '(l,r):=releases xs a b in equation l r.
Definition quit {U:Set} xs yes synth t z(o:term label U):=let '(a,b):=final yes synth t z o in clear xs a b.
Definition starter:=equation(v 0)(c Take[v 1;v 2;v 3;v 4;v 5]).
Definition pi s:=match s with RadixRAMTrie.R.Small true true false true false false false=>true|_=>false end.
Inductive event:Set:=D(h:NetWords.head)|Ar(b:bool)(ord:comparison)|Reply|Value(s:RadixRAMTrie.R.small)|Pair|Leaf.
Definition pe e:=match e with RadixOrdinaryPoint.D h=>D h|RadixOrdinaryPoint.Ar b k=>Ar b k|RadixOrdinaryPoint.Reply=>Reply|RadixOrdinaryPoint.Value s=>Value s end.
Definition misc s:=match s with RadixOrdinaryDecide.K(RadixOrdinaryStage.E(RadixOrdinaryExpr.C RadixOrdinaryExpr.Both))=>Some Pair
 |RadixOrdinaryDecide.K(RadixOrdinaryStage.E(RadixOrdinaryExpr.K(RadixOrdinaryPoint.K(RadixOrdinaryReduce.K(RadixOrdinaryMaterial.C(RadixOrdinaryMaterial.Recipe RadixOrdinaryMaterial.Leaf))))))=>Some Leaf|_=>None end.
Definition point_label s:=match s with RadixOrdinaryDecide.K(RadixOrdinaryStage.E(RadixOrdinaryExpr.K(RadixOrdinaryPoint.K r)))=>Some r|_=>None end.
Definition detect s:=match misc s with Some e=>Some e|None=>match point_label s with Some r=>option_map pe(RadixOrdinaryPoint.detect r)|_=>None end end.
Definition agent e:=match e with D h=>hd h|Ar b k=>ap(RadixRAMArithmetic.Returned b k)|Reply=>native_mem(RadixRAMTrie.New RadixRAMTrie.Reply)|Value s=>native_mem(RadixRAMTrie.New(RadixRAMTrie.Value s))|Pair=>K(RadixOrdinaryDecide.nm RadixOrdinaryExpr.Both)|Leaf=>K(RadixOrdinaryDecide.recp RadixOrdinaryMaterial.Leaf)end.
Definition own p n:=match p,n with Twin,Emit a b=>Some(equation(c Twin[digit a(v 0);digit b(v 1)])(v 2))
 |Twin,Open=>Some(read(v 4)(v 0)(c Root[v 1;v 2;v 3;v 5;v 6;v 7]))|_,_=>None end.
Definition fresh e n:=match e,n with
 |Pair,Take=>Some(equation(v 2)(c Ptr[v 0;v 1;v 3;v 4;v 5;v 6]))
 |Leaf,Ptr=>Some(equation(v 0)(c(Dup true)[c Open[v 1;v 2;v 3;v 4;v 5;v 6]]))
 |D E,Dup _=>Some(equation(c Twin[nilw;nilw])(v 0))|D(Digit a),Dup b=>Some(equation(v 0)(c(Dup(a&&b))[c(Emit a(xorb a b))[v 1]]))
 |Reply,Root=>Some(equation(v 1)(c Head[v 0;v 2;v 3;v 4;v 5;v 6;v 7]))
 |Value s,Head=>Some(if pi s then clear[v 0;v 1](v 7)(node(native_mem(RadixRAMTrie.New RadixRAMTrie.Read))[v 3;c Left[v 4;v 5;v 2;v 6;v 8]])else quit[v 0;v 1;v 3;v 4;v 5]false(v 2)(v 6)(v 7)(v 8))
 |Reply,Left=>Some(equation(v 1)(c L[v 0;v 2;v 3;v 4;v 5;v 6]))
 |Value _,L=>Some(read(v 2)(v 1)(c Right[v 0;v 3;v 4;v 5;v 6;v 7]))
 |Reply,Right=>Some(equation(v 1)(c R[v 0;v 2;v 3;v 4;v 5;v 6;v 7]))
 |Value _,R=>Some(clear[v 1](v 3)(node(ap(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[v 4;c First[v 0;v 5;v 6;v 7;v 2;v 8]]))
 |Ar _ k,First=>Some(clear[v 0;v 1;v 2](v 3)(node(ap(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[v 4;c(Last(RadixOrdinaryDecide.wheneq k))[v 5;v 6;v 7;v 8]]))
 |Ar _ k,Last b=>Some(quit[v 0;v 1;v 2](b&&RadixOrdinaryDecide.wheneq k)(v 3)(v 4)(v 5)(v 6))
 |_,_=>None end.
Definition extra p n:=match p,n with RadixOrdinaryDecide.C RadixOrdinaryDecide.PiTask,RadixOrdinaryDecide.C RadixOrdinaryDecide.CheckPi=>Some starter|_,_=>None end.
Definition table p n:=match p,n with K x,K y=>match RadixOrdinaryDecide.table x y with Some g=>Some(place K g)|None=>extra x y end
 |K x,C n=>match detect x with Some e=>fresh e n|_=>None end|C p,C n=>own p n|_,_=>None end.
Lemma older p n g:RadixOrdinaryDecide.table p n=Some g->table(K p)(K n)=Some(place K g). Proof. intro H;unfold table;now rewrite H. Qed.
Lemma job_hit p n g:RadixOrdinaryJob.table p n=Some g->table(Ord p)(Ord n)=Some(place Ord g).
Proof. intro H;pose proof(@RadixOrdinaryStage.job_hit _ _ _ H)as S;pose proof(@RadixOrdinaryDecide.older _ _ _ S)as F;pose proof(@older _ _ _ F)as G;now rewrite !place_twice in G. Qed.
Lemma misc_exact s e:misc s=Some e->agent e=K s.
Proof. unfold misc;intro E;repeat match type of E with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;injection E as <-;reflexivity. Qed.
Lemma point_exact s r:point_label s=Some r->office(RadixOrdinaryPoint.K r)=K s.
Proof. unfold point_label;intro E;repeat match type of E with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;injection E as <-;reflexivity. Qed.
Lemma pe_good e:agent(pe e)=office(RadixOrdinaryPoint.agent e). Proof. destruct e;reflexivity. Qed.
Lemma known s e:detect s=Some e->agent e=K s.
Proof. unfold detect;destruct(misc s)as[u|]eqn:M;[intros H;injection H as <-;apply misc_exact,M|];destruct(point_label s)as[r|]eqn:P;try discriminate;destruct(RadixOrdinaryPoint.detect r)as[u|]eqn:S;try discriminate;intros H;injection H as <-;rewrite pe_good,(RadixOrdinaryPoint.exact_event _ S);apply point_exact,P. Qed.
Definition test p n z:=match z with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?32)|None=>true end.
Lemma own_ok p n:test(C p)(C n)(own p n)=true. Proof. destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma prior_ok e n:test(agent e)(C n)(fresh e n)=true. Proof. destruct e,n;try reflexivity;try destruct h;try (cbn[fresh]; destruct(pi s));try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:comparison|-_=>destruct k end;reflexivity. Qed.
Lemma tested p n z g:test p n z=true->z=Some g->pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=32.
Proof. intros H ->;unfold test in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Lemma extra_ok p n g:extra p n=Some g->pos(K p)=true /\pos(K n)=false /\Permutation.Permutation(free_names g)(seq 0(aux(K p)+aux(K n))) /\bound_linear g /\graph_arity aux g=true /\size g<=32.
Proof. unfold extra;intro H;repeat match type of H with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;injection H as <-;apply(@tested (K(RadixOrdinaryDecide.C RadixOrdinaryDecide.PiTask)) (K(RadixOrdinaryDecide.C RadixOrdinaryDecide.CheckPi)) (Some starter) _ eq_refl eq_refl). Qed.
Theorem signature:rules_well_formed pos aux table 32.
Proof. intros[p|p][n|n]g Eq;try discriminate.
 - change(match RadixOrdinaryDecide.table p n with Some z=>Some(place K z)|None=>extra p n end=Some g)in Eq;destruct(RadixOrdinaryDecide.table p n)as[z|]eqn:S;[injection Eq as <-;exact(@embedded _ _ K _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)RadixOrdinaryDecide.signature S)|exact(extra_ok _ _ Eq)].
 - change(match detect p with Some e=>fresh e n|_=>None end=Some g)in Eq;destruct(detect p)as[e|]eqn:S;try discriminate;rewrite <-(known _ S);apply(@tested _ _ _ _ (prior_ok e n)Eq).
 - apply(@tested _ _ _ _ (own_ok p n)Eq). Qed.
Print Assumptions signature.
Definition view_ord s:=match s with K(RadixOrdinaryDecide.K(RadixOrdinaryStage.J j))=>Some j|_=>None end.
Definition view_mem s:=match s with K u=>match point_label u with Some r=>match RadixOrdinaryPoint.afrom r with Some a=>RadixOrdinaryPoint.mfrom a|None=>None end|None=>None end|_=>None end.
Lemma ord_ref j:view_ord(Ord j)=Some j. Proof. reflexivity. Qed.
Lemma ord_inv s j:view_ord s=Some j->Ord j=s.
Proof. unfold view_ord;intro Eq;repeat match type of Eq with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;injection Eq as <-;reflexivity. Qed.
Lemma mem_ref m:view_mem(native_mem m)=Some m. Proof. reflexivity. Qed.
Lemma mem_inv s m:view_mem s=Some m->native_mem m=s.
Proof. destruct s as[u|c];[|discriminate];unfold view_mem;destruct(point_label u)as[r|]eqn:R;try discriminate;destruct(RadixOrdinaryPoint.afrom r)as[a|]eqn:A;try discriminate;intro M;rewrite <-(point_exact _ R).
 change(office(RadixOrdinaryPoint.tr m)=office(RadixOrdinaryPoint.K r));now rewrite(RadixOrdinaryPoint.mexact _ M),(RadixOrdinaryPoint.aexact _ A). Qed.
Lemma mem_pos m:pos(native_mem m)=RadixRAMTrie.pos m. Proof. reflexivity. Qed.
Lemma mem_aux m:aux(native_mem m)=RadixRAMTrie.aux m. Proof. reflexivity. Qed.
Lemma ord_pos j:pos(Ord j)=RadixOrdinaryJob.pos j. Proof. reflexivity. Qed.
Lemma ord_aux j:aux(Ord j)=RadixOrdinaryJob.aux j. Proof. reflexivity. Qed.
Definition strata s:=K(RadixOrdinaryDecide.K(RadixOrdinaryStage.E s)).
Lemma expr_exact p n:table(strata p)(strata n)=option_map(place strata)(RadixOrdinaryExpr.table p n).
Proof. change(match match RadixOrdinaryStage.table(RadixOrdinaryStage.E p)(RadixOrdinaryStage.E n)with Some h=>Some(place RadixOrdinaryDecide.K h)|None=>None end with Some g=>Some(place K g)|None=>None end=option_map(place strata)(RadixOrdinaryExpr.table p n));rewrite RadixOrdinaryStage.older;destruct(RadixOrdinaryExpr.table p n);[cbn[option_map];now rewrite !place_twice|reflexivity]. Qed.
Lemma mem_table p n:table(native_mem p)(native_mem n)=option_map(place native_mem)(RadixRAMTrie.table p n).
Proof. change(table(strata(RadixOrdinaryExpr.K(RadixOrdinaryPoint.tr p)))(strata(RadixOrdinaryExpr.K(RadixOrdinaryPoint.tr n)))=option_map(place native_mem)(RadixRAMTrie.table p n));rewrite expr_exact,RadixOrdinaryExpr.older,RadixOrdinaryPointRun.trrules;destruct(RadixRAMTrie.table p n);[cbn[option_map];now rewrite !place_twice|reflexivity]. Qed.
Print Assumptions mem_table.
