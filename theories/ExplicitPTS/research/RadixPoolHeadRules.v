From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixPoolRawHost RadixPoolHost RadixPoolQuery RadixPoolSteps RadixRAMStatements RadixPositionPorts RadixRAMTrie RadixRAMChild.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive kind:Set:=Pi|App|Use|Other.
Definition classify s:=match RadixBackendScope.F.tag_of s with rPi=>Pi|eApp=>App|eUse _=>Use|_=>Other end.
Inductive ctrl:Set:=After|Addr|Got|Row|Record(k:kind)|Outer|Target|Dom|Inner|Branch|Fun|Split|InlineArg|Prior|Cited|Body|Cargo|Dispatch|Keep|Start|Save.
Inductive label:Set:=K(s:RadixPoolRawHost.base)|C(c:ctrl).
Definition left s:=K(RadixPoolRawHost.left s). Definition right s:=K(RadixPoolRawHost.right s).
Definition cmd {U:Set} k(xs:list(term label U)):=node(C k)xs.
Definition l {U:Set} k(xs:list(term label U)):=node(left(RadixPoolHost.C k))xs.
Definition raw {U:Set} s(xs:list(term label U)):=node(right s)xs.
Definition hop {U:Set} s(xs:list(term label U)):=raw(RadixRAMStatements.hop s)xs.
Definition mm {U:Set} s(xs:list(term label U)):=node(left(RadixPoolRawHost.pl(RadixRAMTrie.New s)))xs.
Definition copy {U:Set} k xs:=raw(RadixRAMStatements.row(RadixBackendIndexed.Rows.Copy))[cmd k xs]:term label U.
Definition cstate {U:Set} (m p:term label U):=hop RadixRAMChild.State[m;p].
Definition go {U:Set} (o:term label U):=hop(RadixRAMChild.Do RadixRAMChild.Successor)[o].
Definition jump {U:Set} (o:term label U):=hop(RadixRAMChild.Do RadixRAMChild.ExclusiveEnd)[o].
Definition discard {U:Set}(x y:term label U):=hop RadixRAMChild.Discard[cmd After[x;y]].
Definition inspect {U:Set} (m p o:term label U):=equation p(copy Addr[m;o]).
Definition choose {U:Set} (m n id o:term label U):=equation n(raw(RadixRAMStatements.alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus true Eq))[id;raw(RadixRAMStatements.New RadixRAMStatements.Select)[m;o]]).
Inductive event:Set:=Finished|Copied|Inspected(s:RadixBackendRelocate.R.small)|Replied|State|Gone|Item(k:kind)|Kit|Request.
Definition label_of e:=match e with Finished=>right(RadixRAMStatements.New RadixRAMStatements.Found)|Copied=>right(RadixRAMStatements.row RadixBackendIndexed.Rows.Copied)|Inspected s=>left(RadixPoolRawHost.pl(RadixRAMTrie.New(RadixRAMTrie.Value s)))
 |Replied=>left(RadixPoolRawHost.pl(RadixRAMTrie.New RadixRAMTrie.Reply))|State=>right(RadixRAMStatements.hop RadixRAMChild.State)|Gone=>right(RadixRAMStatements.hop RadixRAMChild.Gone)
 |Item k=>C(Record k)|Kit=>C Cargo|Request=>right(RadixRAMStatements.Old(RadixRAMScopeRun.New(RadixRAMScopeRun.FPlain RadixRAMProof.Use)))end.
Definition pos s:=match s with K b=>RadixPoolRawHost.sign b|C(Record _)|C Cargo=>true|_=>false end.
Definition aux s:=match s with K b=>RadixPoolRawHost.degree b|C(Record _)|C Body|C Cited|C InlineArg|C Split|C Cargo=>4|C Dispatch=>5|C Start=>6|C Save=>2
 |C After|C Addr|C Got|C Outer=>2|_=>3 end.
Definition v:=@var label nat.
Definition rules e k:option(graph label nat):=match e,k with
 |Request,Start=>Some(choose(v 3)(v 4)(v 1)(cmd Outer[v 0;cmd Cargo[v 5;v 6;v 7;cmd Save[v 2;v 8]]]))
 |Gone,After=>Some(equation(v 0)(v 1))
 |Copied,Addr=>Some(equation(v 2)(mm RadixRAMTrie.Read[v 0;cmd Got[v 1;v 3]]))
 |Replied,Got=>Some(equation(v 1)(cmd Row[v 0;v 2;v 3]))
 |Inspected s,Row=>Some(equation(cmd(Record(classify s))[v 2;v 3;v 0;v 1])(v 4))
 |Finished,Outer=>Some(equation(v 2)(discard(v 3)(copy Addr[v 0;cmd Target[v 1;v 4;v 5]])))
 |Item Pi,Target=>Some(equation(v 2)(discard(v 3)(discard(cstate(v 0)(v 1))(go(cmd Dom[v 4;v 5;v 6])))))
 |State,Dom=>Some(equation(cstate(v 0)(v 3))(go(cmd Inner[v 2;v 1;v 4])))
 |State,Inner=>Some(inspect(v 0)(v 1)(cmd Branch[v 2;v 3;v 4]))
 |Item App,Branch=>Some(equation(v 2)(discard(v 3)(discard(cstate(v 0)(v 1))(go(jump(cmd Fun[v 4;v 5;v 6]))))))
 |State,Fun=>Some(equation(v 1)(copy Split[v 0;v 2;v 3;v 4]))
 |Copied,Split=>Some(equation(cstate(v 2)(v 0))(jump(jump(cmd InlineArg[v 1;v 3;v 4;v 5]))))
 |State,InlineArg=>Some(equation(v 5)(cmd Dispatch[v 0;v 3;v 2;v 4;v 1]))
 |Item Use,Branch=>Some(equation(v 3)(discard(v 4)(raw(RadixRAMStatements.alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus true Eq))[v 2;raw(RadixRAMStatements.New RadixRAMStatements.Select)[v 0;cmd Prior[v 1;v 5;v 6]]])))
 |Finished,Prior=>Some(equation(v 2)(discard(v 3)(copy Addr[v 0;cmd Cited[v 1;v 4;v 5;v 6]])))
 |Item Pi,Cited=>Some(equation(v 2)(discard(v 3)(discard(cstate(v 0)(v 1))(go(jump(cmd Body[v 4;v 5;v 6;v 7]))))))
 |State,Body=>Some(equation(cstate(v 0)(v 3))(go(cmd InlineArg[v 1;v 2;v 4;v 5])))
 |Kit,Dispatch=>Some(equation(v 0)(mm RadixRAMTrie.Read[v 6;l RadixPoolHost.ReadBody[v 7;v 8;v 1;v 2;cmd Keep[v 4;v 5;v 3]]]))
 |_,_=>None end.
Local Arguments RadixPoolMerge.L {_ _} _.
Local Arguments RadixPoolMerge.R {_ _} _.
Definition observe k:=match k with
 |C(Record k)=>Some(Item k)|C Cargo=>Some Kit
 |K(RadixPoolMerge.R(RadixRAMStatements.Old(RadixRAMScopeRun.New(RadixRAMScopeRun.FPlain RadixRAMProof.Use))))=>Some Request
 |K(RadixPoolMerge.R(RadixRAMStatements.New RadixRAMStatements.Found))=>Some Finished
 |K(RadixPoolMerge.R(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.State))))))))))))))))))))=>Some State
 |K(RadixPoolMerge.R(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))))))))))))))))))))=>Some Gone
 |K(RadixPoolMerge.L(RadixPoolHost.K(RadixPositionPorts.Mem t)))=>match t with RadixRAMTrie.New RadixRAMTrie.Reply=>Some Replied
 |RadixRAMTrie.New(RadixRAMTrie.Value s)=>Some(Inspected s)|RadixRAMTrie.Old(RadixRAMTrie.I.Old(RadixRAMTrie.I.X.Old(RadixRAMTrie.I.B.Old(RadixRAMTrie.I.T.Old(RadixRAMTrie.I.S.Old(RadixRAMTrie.I.S.F.Old(RadixRAMTrie.I.Bits.Old(RadixRAMTrie.Rows.New RadixRAMTrie.Rows.Copied))))))))=>Some Copied|_=>None end|_=>None end.
Definition table p n:=match n with K b=>match p with K a=>option_map(place K)(RadixPoolRawHost.rules a b)|_=>None end
 |C c=>match observe p with Some e=>rules e c|_=>None end end.
Lemma inherited p n:table(K p)(K n)=option_map(place K)(RadixPoolRawHost.rules p n). Proof. reflexivity. Qed.
Lemma raw_table p n:table(right p)(right n)=option_map(place right)(RadixRAMStatements.table p n).
Proof. unfold right;rewrite inherited,RadixPoolRawHost.right_table;destruct(RadixRAMStatements.table p n);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma pool_table p n:table(left p)(left n)=option_map(place left)(RadixPoolHost.table p n).
Proof. unfold left;rewrite inherited,RadixPoolRawHost.left_table;destruct(RadixPoolHost.table p n);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma read_event k e:observe k=Some e->label_of e=k.
Proof. unfold observe;intro E;repeat match type of E with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate end;injection E as <-;reflexivity. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some g=>pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_ok e n:checked(label_of e)(C n)(rules e n)=true. Proof. destruct e,n;try destruct k;try destruct k0;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g G;destruct n as[n|n].
 - destruct p as[p|p];try discriminate;rewrite inherited in G;destruct(RadixPoolRawHost.rules p n)as[z|]eqn:Z;try discriminate;injection G as <-;exact(@embedded _ _ K RadixPoolRawHost.sign pos RadixPoolRawHost.degree aux RadixPoolRawHost.rules 20 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixPoolRawHost.signature Z).
 - change(match observe p with Some e=>rules e n|_=>None end=Some g)in G;destruct(observe p)as[e|]eqn:E;try discriminate;rewrite <-(read_event _ E);pose proof(local_ok e n)as H;unfold checked in H;rewrite G,!andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[A B]F]W]D]M];repeat split;auto using conservation,internal_ok.
Qed.
Print Assumptions signature.
