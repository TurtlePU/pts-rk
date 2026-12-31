From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector NetALU PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative ClosedTarget Streaming CompactRecords Framing RAMPlacement.
From PTSrk.ExplicitPTS.research Require RadixRAMContract RadixRAMCursor RadixRAMBuild RadixBackendIndexed RadixBackendRelocate RadixOrdinaryRecords RadixOrdinaryLift.
Import ListNotations RAMPortGraph.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive form:Set:=Leaf|Product|Sentinel.
Inductive ctrl:Set:=Recipe(k:form)|Make|One|Two|Template(first:bool)|Frame(raw low:bool)|Five|Wrap|Blank|BlankBack|Zeroes|Marker.
Inductive label:Set:=K(s:RadixRAMContract.label)|C(c:ctrl).
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition k {U:Set} s(xs:list(term label U)):=node(K s)xs.
Definition hnd h:=K(RadixRAMContract.src(RadixRAMBuild.hd h)).
Definition digit {U:Set} b x:=@node label U(hnd(Digit b))[x].
Definition nilw {U:Set}:=@node label U(hnd E)[].
Definition cur s:=K(RadixRAMContract.cg s).
Definition cell {U:Set} s a d t:=@node label U(cur(RadixRAMCursor.ListCons s))[a;d;t].
Definition pos s:=match s with K y=>RadixRAMContract.pos y|C(Recipe _)|C Five|C Zeroes=>true|_=>false end.
Definition aux s:=match s with K y=>RadixRAMContract.aux y|C(Recipe Product)|C Make|C One|C Zeroes|C Marker=>2
 |C Five=>5|C Two|C Wrap=>3|_=>1 end.
Definition rel t:=RadixBackendRelocate.tag_id t.
Definition v:=@var label nat.
Definition collected {U:Set} t es o:=equation(@node label U(cur RadixRAMCursor.Collected)[t;es])o.
Definition drain {U:Set} t work o:=equation work(@node label U(cur RadixRAMCursor.Next)[t;node(cur RadixRAMCursor.Drain)[o]]).
Definition task {U:Set} p d tl:=@node label U(cur RadixRAMCursor.Task)[p;d;tl].
Definition todo {U:Set}:=@node label U(cur RadixRAMCursor.Empty)[].
Definition word {U:Set} bs:=rename K(@RadixRAMContract.word U bs).
Definition store {U:Set} t:=rename K(@RadixRAMContract.store U t).
Definition cells {U:Set} es:=rename K(@RadixRAMContract.entries U es).
Definition make {U:Set} t e(o:term label U):=equation e(c Make[t;o]).
Definition leafg {U:Set} p:=@c U(Recipe Leaf)[word p].
Definition productg {U:Set} p q:=@c U(Recipe Product)[word p;word q].
Definition marker {U:Set} p:=@c U(Recipe Sentinel)[word p].
Definition done_ {U:Set} t es(o:term label U):=collected(store t)(cells es)o.
Definition from_mem s:=match s with
 |RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old y)))))=>RadixRAMArithmetic.which y|_=>None end.
Inductive event:Set:=D(h:NetWords.head)|Z|Rows.
Definition observe s:=match s with
 |RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New RadixRAMCursor.Collected)))))=>Some Rows
 |RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.New RadixRAMBuild.Zeroed)))))))))))=>Some Z
 |_=>option_map D(from_mem s)end.
Definition raw e:=match e with D h=>hnd h|Z=>K(RadixRAMContract.base RadixRAMBuild.Zeroed)|Rows=>cur RadixRAMCursor.Collected end.
Definition local p n:option(graph label nat):=match p,n with
 |Recipe Leaf,Make=>Some(equation(v 0)(k(RadixRAMContract.base RadixRAMBuild.Zero)[c One[v 1;v 2]]))
 |Recipe Product,Make=>Some(equation(v 0)(c(Template true)[c Two[v 2;v 1;v 3]]))
 |Recipe Sentinel,Make=>Some(equation(v 0)(c Blank[c Marker[v 1;v 2]]))
 |Five,Frame b first=>Some(equation(c Five[digit b(v 0);digit false(v 1);digit first(v 2);digit false(v 3);digit false(v 4)])(v 5))
 |Five,Two=>Some(drain(v 5)(task(v 0)(v 1)(task(v 6)(v 2)todo))(c Wrap[v 3;v 4;v 7]))
 |Zeroes,BlankBack=>Some(equation(c Zeroes[digit false(v 0);digit false(v 1)])(v 2))
 |Zeroes,Marker=>Some(collected(v 2)(cell(rel(rGlobal 0))(v 0)(v 1)(node(cur RadixRAMCursor.ListEnd)[]))(v 3))
 |_,_=>None end.
Definition old e n:option(graph label nat):=match e,n with
 |Z,One=>Some(drain(v 2)(task(v 0)(v 1)todo)(v 3))
 |Rows,Wrap=>Some(collected(v 0)(cell(rel rPi)(v 2)(v 3)(v 1))(v 4))
 |D E,Template _=>Some(equation(c Five[nilw;nilw;nilw;nilw;nilw])(v 0))
 |D(Digit b),Template f=>Some(equation(v 0)(c(Template false)[c(Frame b f)[v 1]]))
 |D E,Blank=>Some(equation(c Zeroes[nilw;nilw])(v 0))
 |D(Digit _),Blank=>Some(equation(v 0)(c Blank[c BlankBack[v 1]]))
 |_,_=>None end.
Definition table p n:=match p,n with K x,K y=>option_map(place K)(RadixRAMContract.table x y)|K x,C n=>match observe x with Some e=>old e n|_=>None end|C p,C n=>local p n|_,_=>None end.
Lemma native p n:table(K p)(K n)=option_map(place K)(RadixRAMContract.table p n). Proof. reflexivity. Qed.
Lemma seen e:observe(match raw e with K x=>x|_=>RadixRAMContract.New RadixRAMContract.Erase end)=Some e. Proof. destruct e;[destruct h| |];reflexivity. Qed.
Lemma exact_event x e:observe x=Some e->raw e=K x.
Proof. unfold observe;intro Eq;repeat match type of Eq with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;
 try solve[injection Eq as <-;reflexivity];match type of Eq with option_map D(from_mem ?s)=Some e=>destruct(from_mem s)as[h|]eqn:H;[|discriminate];injection Eq as <-;unfold from_mem in H;
 repeat match type of H with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;apply RadixRAMArithmetic.known in H;rewrite H;reflexivity end. Qed.
Definition test p n z:=match z with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?20)|None=>true end.
Lemma own_ok p n:test(C p)(C n)(local p n)=true. Proof. destruct p,n;try destruct k0;try destruct k;try destruct raw0;try destruct low;reflexivity. Qed.
Lemma prior_ok e n:test(raw e)(C n)(old e n)=true. Proof. destruct e,n;try destruct h;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma tested p n z g:test p n z=true->z=Some g->pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=20.
Proof. intro H;intros ->;unfold test in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros[p|p][n|n]g E;try discriminate.
 - rewrite native in E;destruct(RadixRAMContract.table p n)as[z|]eqn:S;try discriminate;injection E as <-;exact(@embedded _ _ K _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMContract.signature S).
 - change(match observe p with Some e=>old e n|_=>None end=Some g)in E;destruct(observe p)as[e|]eqn:S;try discriminate;rewrite <-(exact_event _ S);apply(@tested _ _ _ _ (prior_ok e n)E).
 - apply(@tested _ _ _ _ (own_ok p n)E). Qed.
Print Assumptions signature.
