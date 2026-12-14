From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector PRAMNames RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixPoolEmitFlow RadixPoolEmit RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Pad|Push(b:bool)|Widened|Left|Right|Argument.
Inductive label:Set:=K(s:RadixPoolEmit.label)|C(c:cmd).
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition k {U:Set} s(xs:list(term label U)):=node(K s)xs.
Definition wlabel h:=K(RadixPoolEmit.wi h).
Definition digit {U:Set} b x:=@node label U(wlabel(Digit b))[x].
Definition nilw {U:Set}:=@node label U(wlabel E)[].
Definition v:=@var label nat.
Definition word {U:Set} bs:=rename K(@RadixPoolEmit.word U bs).
Definition store {U:Set} t:=rename K(@RadixPoolEmit.store U t).
Definition pos k:=match k with K s=>RadixPoolEmit.pos s|C Widened=>true|_=>false end.
Definition aux k:=match k with K s=>RadixPoolEmit.aux s|C Left|C Right|C Argument=>7|_=>1 end.
Definition wh s:=match s with RadixPoolEmit.K(RadixPoolHost.K(RadixPositionPorts.Mem(RadixRAMTrie.Old a)))=>RadixBackendStream.head_at a|_=>None end.
Definition back {U:Set} x(o:term label U):=equation(c Widened[x])o.
Definition start {U:Set} p q r pool orig db acc(o:term label U):=equation p(c Pad[c Left[q;r;pool;orig;db;acc;o]]).
Definition lookup {U:Set} p q r pool orig db acc(o:term label U):=equation pool(k(RadixPoolEmit.K(RadixPoolHost.K(RadixPositionPorts.Mem(RadixRAMTrie.New RadixRAMTrie.Read))))[p;k(RadixPoolEmit.K(RadixPoolHost.C RadixPoolHost.ReadBody))[q;r;orig;db;k(RadixPoolEmit.C RadixPoolEmit.Save)[acc;o]]]).
Definition previous h n:option(graph label nat):=match h,n with E,Pad=>Some(back(digit false(digit false(digit false nilw)))(v 0))|Digit b,Pad=>Some(equation(v 0)(c Pad[c(Push b)[v 1]]))|_,_=>None end.
Definition own p n:option(graph label nat):=match p,n with Widened,Push b=>Some(back(digit b(v 0))(v 1))
 |Widened,Left=>Some(equation(v 1)(c Pad[c Right[v 0;v 2;v 3;v 4;v 5;v 6;v 7]]))
 |Widened,Right=>Some(equation(v 2)(c Pad[c Argument[v 1;v 0;v 3;v 4;v 5;v 6;v 7]]))
 |Widened,Argument=>Some(lookup(v 1)(v 2)(v 0)(v 3)(v 4)(v 5)(v 6)(v 7))|_,_=>None end.
Definition table p n:=match p,n with K x,K y=>option_map(place K)(RadixPoolEmit.table x y)|K x,C n=>match wh x with Some h=>previous h n|_=>None end|C p,C n=>own p n|_,_=>None end.
Lemma native p n:table(K p)(K n)=option_map(place K)(RadixPoolEmit.table p n). Proof. reflexivity. Qed.
Lemma known x h:wh x=Some h->wlabel h=K x.
Proof. unfold wh;intro E;repeat match type of E with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;apply RadixBackendStream.known_data in E;subst;reflexivity. Qed.
Definition test p n z:=match z with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?12)|None=>true end.
Lemma previous_ok h n:test(wlabel h)(C n)(previous h n)=true. Proof. destruct h,n;try destruct b;reflexivity. Qed.
Lemma own_ok p n:test(C p)(C n)(own p n)=true. Proof. destruct p,n;try destruct b;reflexivity. Qed.
Lemma checked p n z g:test p n z=true->z=Some g->pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Proof. intros H ->;unfold test in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|p][n|n]g E;try discriminate.
 - rewrite native in E;destruct(RadixPoolEmit.table p n)as[z|]eqn:S;try discriminate;injection E as <-;exact(@embedded _ _ K _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)RadixPoolEmit.signature S).
 - change(match wh p with Some h=>previous h n|_=>None end=Some g)in E;destruct(wh p)as[h|]eqn:S;try discriminate;rewrite <-(known _ S);apply(@checked _ _ _ _ (previous_ok h n)E).
 - apply(@checked _ _ _ _ (own_ok p n)E). Qed.
Lemma grow {U:Set} bs:forall o:term label U,RadixBackendWire.path pos table(equation(word bs)(c Pad[o]))(1+2*length bs)(1+2*length bs)(back(word(bs++[false;false;false]))o).
Proof. induction bs as[|a bs IH];intro o.
 - apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
 - replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn[length];lia);eapply RadixBackendWire.link with(h:=equation(word bs)(c Pad[c(Push a)[o]]));[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[apply IH|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]. Qed.
Lemma number_pad w n:n<2^w->digits w n++[false;false;false]=digits(S(S(S w)))n.
Proof. intro Fit;apply RadixRAMTrie.digits_unique;[rewrite length_app,!digits_length;cbn;lia|];rewrite NetALU.number_app,!digits_number;cbn[number Nat.b2n];cbn[Nat.pow]in *;lia. Qed.
Theorem three {U:Set} w p q r t a d s(o:term label U):p<2^w->q<2^w->r<2^w->
 let k:=S(S(S w))in exists n,RadixBackendWire.path pos table(start(word(digits w p))(word(digits w q))(word(digits w r))t a d s o)n n(lookup(word(digits k p))(word(digits k q))(word(digits k r))t a d s o) /\ n=6*w+6.
Proof. intros P Q R k;eexists;split.
 - unfold start;do 3(eapply RadixBackendWire.link;[apply grow|];eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|]);rewrite (@number_pad w p P),(@number_pad w q Q),(@number_pad w r R);constructor.
 - rewrite !digits_length;lia. Qed.
Print Assumptions three.
