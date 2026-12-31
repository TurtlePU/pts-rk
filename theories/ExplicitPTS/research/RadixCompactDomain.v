From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixRAMStatements RadixPoolRawHost RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive ctl:Set:=Take|Dup(carry:bool)|Emit(a b:bool)|Twin|Open|Root|Head|Clear|Valid|Invalid.
Inductive label:Set:=K(s:RadixRAMStatements.label)|C(c:ctl).
Definition c {U:Set} k(xs:list(term label U)):=node(C k)xs.
Definition mem s:=K(RadixPoolRawHost.raw s).
Definition hd h:=mem(RadixRAMTrie.hd h).
Definition pos k:=match k with K s=>RadixRAMStatements.pos s|C Twin|C Valid|C Invalid=>true|_=>false end.
Definition aux k:=match k with K s=>RadixRAMStatements.aux s|C Take|C(Dup _)|C(Emit _ _)=>1|C Clear|C Twin|C Invalid=>2|C Root|C Open|C Valid=>3|C Head=>4 end.
Definition v:=@var label nat.
Definition digit {U:Set} b x:=@node label U(hd(Digit b))[x].
Definition nilw {U:Set}:=@node label U(hd E)[].
Definition read {U:Set} t p(o:term label U):=equation t(node(mem(RadixRAMTrie.New RadixRAMTrie.Read))[p;o]).
Definition select {U:Set} m n id(o:term label U):=equation n(node(K(RadixRAMStatements.alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus true Eq)))[id;node(K(RadixRAMStatements.New RadixRAMStatements.Select))[m;c Take[o]]]).
Fixpoint releases {U:Set} (xs:list(term label U))(a b:term label U):term label U*term label U:=match xs with []=>(a,b)|x::ys=>let '(l,r):=releases ys a b in(x,c Clear[l;r])end.
Definition clear {U:Set} xs(a b:term label U):=let '(l,r):=releases xs a b in equation l r.
Definition pi s:=match RadixBackendScope.F.tag_of s with rPi=>true|_=>false end.
Inductive event:Set:=D(h:NetWords.head)|Found|Missing|Reply|Value(s:RadixRAMTrie.R.small).
Definition name e:=match e with D h=>hd h|Found=>K(RadixRAMStatements.New RadixRAMStatements.Found)|Missing=>K(RadixRAMStatements.New RadixRAMStatements.Missing)|Reply=>mem(RadixRAMTrie.New RadixRAMTrie.Reply)|Value s=>mem(RadixRAMTrie.New(RadixRAMTrie.Value s))end.
Definition data s:=match s with RadixRAMTrie.New RadixRAMTrie.Reply=>Some Reply|RadixRAMTrie.New(RadixRAMTrie.Value s)=>Some(Value s)|RadixRAMTrie.Old a=>option_map D(RadixBackendStream.head_at a)|_=>None end.
Definition detect s:=match s with RadixRAMStatements.New RadixRAMStatements.Found=>Some Found|RadixRAMStatements.New RadixRAMStatements.Missing=>Some Missing|_=>match RadixPoolRawHost.rh s with None=>None|Some x=>data x end end.
Definition own p n:=match p,n with Twin,Emit a b=>Some(equation(c Twin[digit a(v 0);digit b(v 1)])(v 2))
 |Twin,Open=>Some(read(v 2)(v 0)(c Root[v 1;v 3;v 4]))|_,_=>None end.
Definition previous e n:=match e,n with
 |Found,Take=>Some(clear[v 2](v 3)(c(Dup true)[c Open[v 0;v 1;v 4]]))
 |Missing,Take=>Some(clear[v 2](c Invalid[v 0;v 1])(v 3))
 |D E,Dup _=>Some(equation(c Twin[nilw;nilw])(v 0))|D(Digit a),Dup b=>Some(equation(v 0)(c(Dup(a&&b))[c(Emit a(xorb a b))[v 1]]))
 |D E,Clear=>Some(equation(v 0)(v 1))|D(Digit _),Clear=>Some(equation(v 0)(c Clear[v 1;v 2]))
 |Reply,Root=>Some(equation(v 1)(c Head[v 0;v 2;v 3;v 4]))
 |Value s,Head=>Some(if pi s then clear[v 0;v 1](c Valid[v 2;v 4;v 3])(v 5)else clear[v 0;v 1;v 3](c Invalid[v 2;v 4])(v 5))
 |_,_=>None end.
Definition table p n:=match p,n with K x,K y=>option_map(place K)(RadixRAMStatements.table x y)|K x,C n=>match detect x with Some e=>previous e n|_=>None end|C p,C n=>own p n|_,_=>None end.
Lemma native p n:table(K p)(K n)=option_map(place K)(RadixRAMStatements.table p n). Proof. reflexivity. Qed.
Lemma mem_table p n:table(mem p)(mem n)=option_map(place mem)(RadixRAMTrie.table p n).
Proof. unfold mem;rewrite native,RadixPoolRawHost.raw_rules;destruct(RadixRAMTrie.table p n);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma data_ok x e:data x=Some e->name e=mem x.
Proof. destruct x as[x|c];[unfold data;destruct(RadixBackendStream.head_at x)as[h|]eqn:H;try discriminate;intros E;injection E as <-;pose proof(RadixBackendStream.known_data _ H);subst x;reflexivity|destruct c;try discriminate;intros H;injection H as <-;reflexivity]. Qed.
Lemma detect_ok s e:detect s=Some e->name e=K s.
Proof. destruct s as[s|c];[unfold detect;destruct(RadixPoolRawHost.rh(RadixRAMStatements.Old s))as[m|]eqn:M;try discriminate;intro E;rewrite(data_ok _ E);unfold mem;now rewrite(RadixPoolRawHost.raw_inv _ M)|destruct c;try discriminate;intros H;injection H as <-;reflexivity]. Qed.
Definition test p n z:=match z with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?20)|None=>true end.
Lemma own_ok p n:test(C p)(C n)(own p n)=true. Proof. destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma old_ok e n:test(name e)(C n)(previous e n)=true. Proof. destruct e,n;try reflexivity;try destruct h;cbn [previous];try destruct(pi s);try reflexivity;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma tested p n z g:test p n z=true->z=Some g->pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=20.
Proof. intros H ->;unfold test in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros[p|p][n|n]g Eq;try discriminate.
 - change(option_map(place K)(RadixRAMStatements.table p n)=Some g)in Eq;destruct(RadixRAMStatements.table p n)as[z|]eqn:S;try discriminate;injection Eq as <-;exact(@embedded _ _ K _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMStatements.signature S).
 - change(match detect p with Some e=>previous e n|_=>None end=Some g)in Eq;destruct(detect p)as[e|]eqn:S;try discriminate;rewrite <-(detect_ok _ S);apply(@tested _ _ _ _ (old_ok e n)Eq).
 - apply(@tested _ _ _ _ (own_ok p n)Eq). Qed.
Print Assumptions signature.
