From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector NetALU PRAMNames RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryReduce RadixOrdinaryMaterial RadixRAMContract RadixRAMCursor RadixRAMArithmetic RadixRAMTrie RadixRAMBuild RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive ctl:Set:=Pad|Push(b:bool)|Widened|Lookup|OnAlias|Alias|OnToken|Token|Measure(closed:bool)|Drop|Found(closed:bool).
Inductive label:Set:=K(s:RadixOrdinaryReduce.label)|C(c:ctl).
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition ar s:=K(RadixOrdinaryReduce.native(RadixRAMContract.cur(RadixRAMCursor.Old s))).
Definition tr s:=ar(RadixRAMArithmetic.emb(RadixRAMBuild.Old s)).
Definition hd h:=tr(RadixRAMTrie.hd h).
Definition digit {U:Set} b x:=@node label U(hd(Digit b))[x].
Definition nilw {U:Set}:=@node label U(hd E)[].
Definition pos k:=match k with K s=>RadixOrdinaryReduce.pos s|C Widened|C(Found _)=>true|_=>false end.
Definition aux k:=match k with K s=>RadixOrdinaryReduce.aux s|C Pad|C(Push _)|C Widened=>1|C OnAlias|C Drop=>2|C Lookup|C Alias|C OnToken=>3|C Token|C(Measure _)=>4|C(Found _)=>5 end.
Definition v:=@var label nat.
Definition afrom s:=match s with RadixOrdinaryReduce.K(RadixOrdinaryMaterial.K(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old a)))))))=>Some a|_=>None end.
Definition mfrom a:=match a with RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old m)))))=>Some m|_=>None end.
Inductive event:Set:=D(h:NetWords.head)|Reply|Value(s:RadixRAMTrie.R.small)|Ar(c:bool)(cmp:comparison).
Definition mtag m:=match m with RadixRAMTrie.New RadixRAMTrie.Reply=>Some Reply|RadixRAMTrie.New(RadixRAMTrie.Value s)=>Some(Value s)|RadixRAMTrie.Old x=>option_map D(RadixBackendStream.head_at x)|_=>None end.
Definition atag a:=match a with RadixRAMArithmetic.New(RadixRAMArithmetic.Returned b k)=>Some(Ar b k)|_=>match mfrom a with Some m=>mtag m|_=>None end end.
Definition detect s:=match afrom s with Some a=>atag a|_=>None end.
Definition agent e:=match e with D h=>hd h|Reply=>tr(RadixRAMTrie.New RadixRAMTrie.Reply)|Value s=>tr(RadixRAMTrie.New(RadixRAMTrie.Value s))|Ar b k=>ar(RadixRAMArithmetic.New(RadixRAMArithmetic.Returned b k))end.
Definition low s:=match s with RadixRAMTrie.R.Small b _ _ _ _ _ _=>b end.
Definition back {U:Set} t(o:term label U):=equation(c Widened[t])o.
Definition read {U:Set} t p(o:term label U):=equation t(node(tr(RadixRAMTrie.New RadixRAMTrie.Read))[p;o]).
Definition returned {U:Set} t z(o:term label U):=equation(node(tr(RadixRAMTrie.New RadixRAMTrie.Reply))[t;z])o.
Definition fetch {U:Set} p t db(o:term label U):=equation p(c Pad[c Lookup[t;db;o]]).
Definition calc {U:Set} op x y(o:term label U):=equation x(node(ar(RadixRAMArithmetic.New(RadixRAMArithmetic.Calc op false Eq)))[y;o]).
Definition finish {U:Set} b t db p name size(o:term label U):=equation(c(Found b)[t;db;p;name;size])o.
Definition fresh e n:option(graph label nat):=match e,n with
 |D E,Pad=>Some(back(digit false(digit false(digit false nilw)))(v 0))
 |D(Digit b),Pad=>Some(equation(v 0)(c Pad[c(Push b)[v 1]]))
 |D E,Drop=>Some(equation(v 0)(v 1))|D(Digit _),Drop=>Some(equation(v 0)(c Drop[v 1;v 2]))
 |Reply,OnAlias=>Some(equation(v 1)(c Alias[v 0;v 2;v 3]))
 |Value _,Alias=>Some(read(v 3)(v 0)(c OnToken[v 2;v 1;v 4]))
 |Reply,OnToken=>Some(equation(v 1)(c Token[v 2;v 0;v 3;v 4]))
 |Value s,Token=>Some(calc RadixRAMArithmetic.Minus(v 1)(v 4)(c(Measure(low s))[v 0;v 2;v 3;v 5]))
 |Ar _ _,Measure b=>Some(equation(v 1)(c Drop[c(Found b)[v 4;v 5;v 2;v 3;v 0];v 6]))
 |_,_=>None end.
Definition own p n:option(graph label nat):=match p,n with Widened,Push b=>Some(back(digit b(v 0))(v 1))|Widened,Lookup=>Some(read(v 1)(v 0)(c OnAlias[v 2;v 3]))|_,_=>None end.
Definition table p n:=match p,n with K x,K y=>option_map(place K)(RadixOrdinaryReduce.table x y)|K x,C n=>match detect x with Some e=>fresh e n|_=>None end|C p,C n=>own p n|_,_=>None end.
Lemma older p n:table(K p)(K n)=option_map(place K)(RadixOrdinaryReduce.table p n). Proof. reflexivity. Qed.
Lemma aexact p x:afrom p=Some x->ar x=K p.
Proof. unfold afrom;intro E;repeat match type of E with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;injection E as <-;reflexivity. Qed.
Lemma mexact a x:mfrom a=Some x->tr x=ar a.
Proof. unfold mfrom;intro E;repeat match type of E with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;injection E as <-;reflexivity. Qed.
Lemma mknown m e:mtag m=Some e->agent e=tr m.
Proof. destruct m as[x|c];[unfold mtag;destruct(RadixBackendStream.head_at x)as[h|]eqn:H;try discriminate;intros E;injection E as <-;apply RadixBackendStream.known_data in H;now subst|destruct c;try discriminate;intros E;now injection E as <-]. Qed.
Lemma exact_event p e:detect p=Some e->agent e=K p.
Proof. unfold detect;destruct(afrom p)as[a|]eqn:A;try discriminate;rewrite <-(aexact _ A);destruct a as[x|c];[change(match mfrom(RadixRAMArithmetic.Old x)with Some m=>mtag m|_=>None end=Some e->agent e=ar(RadixRAMArithmetic.Old x))|destruct c;try discriminate;intros E;now injection E as <-].
 destruct(mfrom(RadixRAMArithmetic.Old x))as[m|]eqn:M;try discriminate;rewrite <-(mexact _ M);apply mknown. Qed.
Definition test p n z:=match z with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?20)|None=>true end.
Lemma new_ok p n:test(C p)(C n)(own p n)=true. Proof. destruct p,n;try destruct b;reflexivity. Qed.
Lemma old_ok e n:test(agent e)(C n)(fresh e n)=true. Proof. destruct e,n;try reflexivity;try destruct h;try destruct s;try reflexivity;repeat match goal with b:bool|-_=>destruct b;try reflexivity end. Qed.
Lemma tested p n z g:test p n z=true->z=Some g->pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=20.
Proof. intros H ->;unfold test in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros[p|p][n|n]g E;try discriminate.
 - rewrite older in E;destruct(RadixOrdinaryReduce.table p n)as[z|]eqn:S;try discriminate;injection E as <-;exact(@embedded _ _ K _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)RadixOrdinaryReduce.signature S).
 - change(match detect p with Some e=>fresh e n|_=>None end=Some g)in E;destruct(detect p)as[e|]eqn:S;try discriminate;rewrite <-(exact_event _ S);apply(@tested _ _ _ _ (old_ok e n)E).
 - apply(@tested _ _ _ _ (new_ok p n)E). Qed.
Print Assumptions signature.
