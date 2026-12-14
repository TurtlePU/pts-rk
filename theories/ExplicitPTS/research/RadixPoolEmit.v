From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixPoolQuery RadixPoolHost RadixPoolSteps RadixPositionTable RadixPositionScan RadixBackendStream RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive item:Set:=Nil|Guard(b:bool)|Applied(closed:bool).
Inductive control:Set:=Save|Drop|Complete.
Inductive label:Set:=K(s:RadixPoolHost.label)|I(i:item)|C(c:control).
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition item_node {U:Set} s(xs:list(term label U)):=node(I s)xs.
Definition pos k:=match k with K s=>RadixPoolHost.pos s|I _|C Complete=>true|_=>false end.
Definition aux k:=match k with K s=>RadixPoolHost.aux s|I Nil=>0|I(Guard _)=>1|I(Applied _)|C Complete=>4|C Save|C Drop=>2 end.
Definition v:=@var label nat.
Definition drop {U:Set}(p o:term label U):=c Drop[p;o].
Definition word {U:Set} bs:=rename K(@RadixPoolQuery.key U bs).
Definition store {U:Set} t:=rename K(@RadixPoolSteps.mstore U t).
Definition wi h:=K(RadixPoolHost.K(RadixPositionPorts.Mem(RadixRAMTrie.hd h))).
Definition signal s:=match s with RadixPoolHost.C(RadixPoolHost.Evidence b)=>Some(inl b)|RadixPoolHost.K(RadixPositionPorts.Mem(RadixRAMTrie.Old x))=>option_map (fun h=>inr h)(RadixBackendStream.head_at x)|_=>None end.
Definition emitted {U:Set} pool origin slots acc(o:term label U):=equation(c Complete[pool;origin;slots;acc])o.
Definition out {U:Set} pool origin slots b d e acc(o:term label U):=emitted(store pool)(store origin)(store slots)(item_node(Applied(RadixPositionTable.closed0 e))[word b;word d;word(RadixPositionTable.name e);acc])o.
Definition fresh s n:=match s,n with inl z,Save=>Some(equation(v 4)(drop(v 6)(drop(v 7)(drop(v 9)(drop(c Complete[v 0;v 1;v 2;item_node(Applied z)[v 3;v 5;v 8;v 10]])(v 11))))))
 |inr E,Drop=>Some(equation(v 0)(v 1))|inr(Digit _),Drop=>Some(equation(v 0)(drop(v 1)(v 2)))|_,_=>None end.
Definition table p n:=match p,n with K x,K y=>option_map(place K)(RadixPoolHost.table x y)|K x,C n=>match signal x with Some s=>fresh s n|None=>None end|_,_=>None end.
Lemma native p n:table(K p)(K n)=option_map(place K)(RadixPoolHost.table p n). Proof. reflexivity. Qed.
Definition sym s:=match s with inl z=>K(RadixPoolHost.C(RadixPoolHost.Evidence z))|inr h=>wi h end.
Lemma signal_exact x s:signal x=Some s->sym s=K x.
Proof. unfold signal;destruct x as[[x|[x|x]|x]|x|x];try discriminate;[destruct(RadixBackendStream.head_at x)as[h|]eqn:H;try discriminate;intros E;injection E as <-;pose proof(RadixBackendStream.known_data _ H);subst x;reflexivity|destruct x;try discriminate;intros E;now injection E as <-]. Qed.
Definition tested p n:=match fresh p n with Some g=>pos(sym p)&&negb(pos(C n))&&conserved(free_names g)(seq 0(aux(sym p)+aux(C n)))&&bound_ok g&&graph_arity aux g&&(size g<=?12)|None=>true end.
Lemma legal s n:tested s n=true. Proof. destruct s as[b|h],n;try destruct h;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|p|p][n|n|n]g E;try discriminate.
 - rewrite native in E;destruct(RadixPoolHost.table p n)as[z|]eqn:S;try discriminate;injection E as <-;eapply embedded;[exact(fun _=>eq_refl)|exact(fun _=>eq_refl)|apply RadixPoolHost.signature|exact S].
 - change(match signal p with Some s=>fresh s n|_=>None end=Some g)in E;destruct(signal p)as[s|]eqn:F;try discriminate;rewrite <-(signal_exact _ F);pose proof(legal s n)as H;unfold tested in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Lemma erase {U:Set} bs(a b:term label U):RadixBackendWire.path pos table(equation(word bs)(c Drop[a;b]))(1+length bs)(1+length bs)(equation a b).
Proof. induction bs;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|apply IHbs]]. Qed.
Definition pending {U:Set} pool origin slots b d e acc(o:term label U):=equation(node(K(RadixPoolHost.C(RadixPoolHost.Evidence(RadixPositionTable.closed0 e))))[store pool;store origin;store slots;word b;word b;word d;word d;word(RadixPositionTable.start e);word(RadixPositionTable.name e);word(RadixPositionTable.finish e)])(c Save[acc;o]).
Theorem emit {U:Set} pool origin slots b d e acc(o:term label U):exists n,
 RadixBackendWire.path pos table(pending pool origin slots b d e acc o)n n(out pool origin slots b d e acc o) /\ n=5+length b+length d+length(RadixPositionTable.start e)+length(RadixPositionTable.finish e).
Proof. eexists;split;[eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|];do 3(eapply RadixBackendWire.link;[apply erase|]);apply erase|lia]. Qed.
Print Assumptions emit.
