From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixScatterNextDistribute RadixScatterNextRawInstruction RadixScatterNextParallel RadixPorts RadixDriveRules RadixLevelHost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module D:=RadixScatterNextDistribute. Module I:=RadixScatterNextRawInstruction.
Module A:=D.S.A. Module R:=D.S.R. Module B:=D.B. Module L:=D.L.
Inductive cmd:Set:=Begin|Spawn|Leaf1|Leaf2|Leaf3|Clear|Collect|Split|Drop|Wrap|Close|Compiled.
Inductive symbol:Set:=Old(a:D.symbol)|Ctl(c:cmd).
Definition sort s:=Old(D.sort s).
Definition native s:=Old(D.Old(L.native s)).
Definition drive c:=native(RadixLevelHost.Drive c).
Definition atlas s:=Old(D.Old(L.Old(B.shared(D.S.atlas s)))).
Definition render s:=Old(D.Old(L.Old(B.render s))).
Definition pack s:=Old(D.Old(L.Old(B.Ctl s))).
Definition positive s:=match s with Old a=>D.positive a|Ctl Compiled=>true|_=>false end.
Definition arity s:=match s with Old a=>D.arity a|Ctl Begin|Ctl Leaf1|Ctl Collect=>1
 |Ctl Leaf2|Ctl Split|Ctl Close|Ctl Compiled=>2|Ctl Spawn|Ctl Leaf3|Ctl Wrap|Ctl Clear=>3
 |Ctl Drop=>4 end.
Definition c {X:Set}s(ws:list(term symbol X)):=node(Ctl s)ws.
Definition z {X:Set}:term symbol X:=node(sort RadixPorts.EndKey)[].
Definition pair {X:Set}(l r:term symbol X):=node(sort RadixPorts.Single)[l;r].
Definition cons_ {X:Set}(l r:term symbol X):=node(sort RadixPorts.Branch)[l;r].
Definition word {X:Set} bs:=rename sort(@RadixPorts.bits X bs).
Definition gauge {X:Set} n:term symbol X:=word(repeat true n).
Definition v:=@var symbol nat.
Definition lifted k:term symbol(option nat):=var(Some k).
Inductive input:Set:=Plan|Single|Branch|End|Bit(b:bool)|More|Stop.
Definition tag k:=match k with Plan=>Old(D.Ctl D.Plan)|Single=>sort RadixPorts.Single|Branch=>sort RadixPorts.Branch
 |End=>sort RadixPorts.EndKey|Bit b=>sort(RadixPorts.Digit b)|More=>drive RadixDriveRules.More|Stop=>drive RadixDriveRules.Stop end.
Definition special x:=match x with Old(D.Ctl D.Plan)=>Some Plan
 |Old(D.Old(L.Old(B.Old(D.T.Old(D.S.Core(D.K.Core(RadixLevelHost.Drive RadixDriveRules.More)))))))=>Some More
 |Old(D.Old(L.Old(B.Old(D.T.Old(D.S.Core(D.K.Core(RadixLevelHost.Drive RadixDriveRules.Stop)))))))=>Some Stop
 | _=>None end.
Definition decode x:=match special x with Some k=>Some k|None=>match x with Old a=>match D.data a with Some(D.C.Sort RadixPorts.Single)=>Some Single|Some(D.C.Sort RadixPorts.Branch)=>Some Branch|Some(D.C.Sort RadixPorts.EndKey)=>Some End|Some(D.C.Sort(RadixPorts.Digit b))=>Some(Bit b)|_=>None end|_=>None end end.
Definition seed {X:Set}(at_ mask cap ww o:term symbol X):graph symbol X:=
 equation cap(node(atlas(A.Old(A.E.Cmd(A.E.Seed true true))))[
   node(atlas(A.Cmd A.Begin))[at_;mask;node(render(R.Cmd R.Start))[node(pack B.Start)[ww;node(drive RadixDriveRules.Stop)[];o]]]]).
Definition extra k op:option(graph symbol nat):=match k,op with
 (* The mask is spent. Discard it once and pass the intact package
    to Close. Each Split can proceed as soon as its job returns More. *)
 |Plan,Begin=>Some(equation(v 1)(c Clear[v 2;v 0;v 3]))
 |Bit _,Clear=>Some(equation(v 0)(c Clear[v 1;v 2;v 3]))
 |End,Clear=>Some(equation(v 0)(c Spawn[v 1;z;v 2]))
 |Branch,Spawn=>Some(fresh(beside(equation(lifted 0)(c Leaf1[var None]))
     (equation(lifted 1)(c Spawn[lifted 2;cons_(var None)(lifted 3);lifted 4]))))
 |End,Spawn=>Some(equation(v 1)(c Collect[c Close[v 0;v 2]]))
 |Single,Leaf1=>Some(equation(v 0)(c Leaf2[v 1;v 2]))
 |Single,Leaf2=>Some(equation(v 1)(c Leaf3[v 0;v 2;v 3]))
 |Single,Leaf3=>Some(seed(v 2)(v 3)(v 0)(v 1)(v 4))
 |End,Collect=>Some(equation(node(drive RadixDriveRules.Stop)[])(v 0))
 |Branch,Collect=>Some(equation(v 0)(c Split[v 1;v 2]))
 |More,Split=>Some(equation(v 2)(c Drop[v 0;v 1;v 3;v 4]))
 |Stop,Drop=>Some(equation(v 2)(c Collect[c Wrap[v 0;v 1;v 3]]))
 |More,Wrap=>Some(equation(node(drive RadixDriveRules.More)[v 3;v 4;node(drive RadixDriveRules.More)[v 0;v 1;v 2]])(v 5))
 |Stop,Wrap=>Some(equation(node(drive RadixDriveRules.More)[v 0;v 1;node(drive RadixDriveRules.Stop)[]])(v 2))
 |More,Close=>Some(equation(c Compiled[node(drive RadixDriveRules.More)[v 0;v 1;v 2];v 3])(v 4))
 |Stop,Close=>Some(equation(c Compiled[node(drive RadixDriveRules.Stop)[];v 0])(v 1))
 |_,_=>None end.
Definition table x y:=match y with Old b=>match x with Old a=>option_map(place Old)(D.table a b)|_=>None end|Ctl c=>match decode x with Some k=>extra k c|None=>None end end.
Lemma special_from x k:special x=Some k->x=tag k.
Proof. unfold special;repeat match goal with |-context[match ?s with _=>_ end]=>destruct s end;try discriminate;intros E;inversion E;reflexivity. Qed.
Lemma decoded x k:decode x=Some k->x=tag k.
Proof. unfold decode;destruct(special x)as[i|]eqn:E;[intro U;inversion U;subst;apply special_from,E|];destruct x as[a|c];try discriminate;destruct(D.data a)as[[s|j]|]eqn:T;try discriminate;apply D.data_rep in T;subst;destruct s;try discriminate;intros U;inversion U;reflexivity. Qed.
Definition checked a s:=match extra a s with None=>true|Some g=>positive(tag a) && negb(positive(Ctl s)) && conserved(free_names g)(seq 0(arity(tag a)+arity(Ctl s))) && bound_ok g && graph_arity arity g && (size g<=?24)end.
Lemma extra_rules a s:checked a s=true. Proof. destruct a,s;try destruct b;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 24.
Proof. intros x y g T0;destruct y as[b|c0].
 - destruct x as[a|a];try discriminate;assert(F:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old D.positive positive D.arity arity D.table 16 a b g (fun _=>eq_refl)(fun _=>eq_refl)D.signature);exact T0).
   change(option_map(place Old)(D.table a b)=Some g)in T0;destruct(D.table a b)as[r|]eqn:E;try discriminate;inversion T0;subst;unfold intact in F;rewrite regraph_size;destruct(@D.signature _ _ _ E)as(_&_&_&_&_&Size);intuition lia.
 - change(match decode x with Some a=>extra a c0|None=>None end=Some g)in T0;destruct(decode x)as[k|]eqn:E;try discriminate;apply decoded in E;subst;pose proof(extra_rules k c0)as F;unfold checked in F;rewrite T0,!andb_true_iff,negb_true_iff,Nat.leb_le in F;destruct F as[[[[[Pol N] Fr] Bd] Ar] Size];repeat split;auto using conservation,internal_ok. Qed.
Print Assumptions signature.
