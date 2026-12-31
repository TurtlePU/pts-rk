From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector PRAMNames Framing RAMPlacement Intervals Streaming CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryMaterial RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMCursor RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive ctrl:Set:=Arg|Target|Beta|Shift|Prefix|DonePrefix.
Inductive label:Set:=K(s:RadixOrdinaryMaterial.label)|C(c:ctrl).
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition mat s:=K(RadixOrdinaryMaterial.C s).
Definition native x:=K(RadixOrdinaryMaterial.K x).
Definition sub s:=native(RadixRAMContract.Old(RadixRAMSubstitute.New s)).
Definition pre s:=native(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.New s))).
Definition rows:=native(RadixRAMContract.cg RadixRAMCursor.Collected).
Definition nilb {U:Set}:=@node label U(native(RadixRAMContract.cg RadixRAMCursor.ListEnd))[].
Definition pos k:=match k with K s=>RadixOrdinaryMaterial.pos s|_=>false end.
Definition aux k:=match k with K s=>RadixOrdinaryMaterial.aux s|C Arg|C Target|C Beta=>4|C Shift|C Prefix=>3|C DonePrefix=>2 end.
Definition make {U:Set} t r(o:term label U):=equation r(node(mat RadixOrdinaryMaterial.Make)[t;o]).
Definition leafbeta {U:Set} t x y z j(o:term label U):=make t x(c Arg[y;z;j;o]).
Definition shift {U:Set} t x y j(o:term label U):=make t x(c Shift[y;j;o]).
Definition cleanup {U:Set} t(o:term label U):=node(native(RadixRAMContract.New RadixRAMContract.Finish))[t;o].
Definition beta_run {U:Set} t a b d z(o:term label U):=equation a(node(sub RadixRAMSubstitute.Take)[b;d;z;node(sub RadixRAMSubstitute.Expect)[cleanup t o]]).
Definition prefix_run {U:Set} a b j(o:term label U):=equation a(node(pre RadixRAMPrefix.Take)[b;j;o]).
Definition verdict {U:Set} yes t(o:term label U):=equation(node(native(RadixRAMContract.New(RadixRAMContract.Checked yes)))[t])o.
Definition word {U:Set} bs:=rename K(@RadixOrdinaryMaterial.word U bs).
Definition store {U:Set} t:=rename K(@RadixOrdinaryMaterial.store U t).
Definition cells {U:Set} xs:=rename K(@RadixOrdinaryMaterial.cells U xs).
Definition v:=@var label nat.
Inductive tag:Set:=Read|Stripped(b:bool).
Definition detect s:=match s with RadixOrdinaryMaterial.K(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.New(RadixRAMPrefix.Done b))))=>Some(Stripped b)
 |RadixOrdinaryMaterial.K(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.New RadixRAMCursor.Collected))))))=>Some Read|_=>None end.
Definition agent e:=match e with Read=>rows|Stripped b=>pre(RadixRAMPrefix.Done b)end.
Definition fresh e n:option(graph label nat):=match e,n with
 |Read,Arg=>Some(make(v 0)(v 2)(c Target[v 1;v 3;v 4;v 5]))
 |Read,Target=>Some(make(v 0)(v 3)(c Beta[v 2;v 1;v 4;v 5]))
 |Read,Beta=>Some(beta_run(v 0)(v 2)(v 3)(v 1)(v 4)(v 5))
 |Read,Shift=>Some(make(v 0)(v 2)(c Prefix[v 1;v 3;v 4]))
 |Read,Prefix=>Some(prefix_run(v 2)(v 1)(v 3)(c DonePrefix[v 0;v 4]))
 |Stripped b,DonePrefix=>Some(equation(node(sub(RadixRAMSubstitute.Done b))[v 0;nilb;v 1;v 2])(node(sub RadixRAMSubstitute.Expect)[cleanup(v 3)(v 4)]))
 |_,_=>None end.
Definition table p n:=match p,n with K x,K y=>option_map(place K)(RadixOrdinaryMaterial.table x y)|K x,C n=>match detect x with Some e=>fresh e n|_=>None end|_,_=>None end.
Lemma older p n:table(K p)(K n)=option_map(place K)(RadixOrdinaryMaterial.table p n). Proof. reflexivity. Qed.
Lemma contract p n:table(native p)(native n)=option_map(place native)(RadixRAMContract.table p n).
Proof. unfold native;rewrite older,RadixOrdinaryMaterial.native;destruct(RadixRAMContract.table p n);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma exact_event x e:detect x=Some e->agent e=K x.
Proof. unfold detect;intro E;repeat match type of E with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;injection E as <-;reflexivity. Qed.
Definition test p n z:=match z with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?20)|None=>true end.
Lemma fresh_ok e n:test(agent e)(C n)(fresh e n)=true. Proof. destruct e,n;try destruct b;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros[p|p][n|n]g E;try discriminate.
 - rewrite older in E;destruct(RadixOrdinaryMaterial.table p n)as[z|]eqn:S;try discriminate;injection E as <-;exact(@embedded _ _ K _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)RadixOrdinaryMaterial.signature S).
 - change(match detect p with Some e=>fresh e n|_=>None end=Some g)in E;destruct(detect p)as[e|]eqn:S;try discriminate;rewrite <-(exact_event _ S);pose proof(fresh_ok e n)as H;unfold test in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Print Assumptions signature.
