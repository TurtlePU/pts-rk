From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixScatterNextDistribute RadixScatterNextClock RadixScatterNextRawInstruction RadixScatterNextParallel RadixPorts RadixDriveRules RadixLevelHost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module D:=RadixScatterNextDistribute. Module H:=RadixScatterNextClock. Module I:=RadixScatterNextRawInstruction.
Module A:=D.S.A. Module R:=D.S.R. Module B:=D.B. Module L:=D.L.
Inductive cmd:Set:=Begin|BeginJobs|Spawn|Leaf1|Leaf2|Leaf3|Unpack|Extract|EndClock|Clear|Collect|Split|Drop|Wrap|Close|Compiled.
Inductive symbol:Set:=Old(a:D.symbol)|Clock(c:H.cmd)|Ctl(c:cmd).
Definition sort s:=Old(D.sort s).
Definition native s:=Old(D.Old(L.native s)).
Definition drive c:=native(RadixLevelHost.Drive c).
Definition atlas s:=Old(D.Old(L.Old(B.shared(D.S.atlas s)))).
Definition render s:=Old(D.Old(L.Old(B.render s))).
Definition pack s:=Old(D.Old(L.Old(B.Ctl s))).
Definition clock s:=match s with H.Sort a=>sort a|H.Ctl c=>Clock c end.
Definition positive s:=match s with Old a=>D.positive a|Clock c=>H.positive(H.Ctl c)|Ctl Compiled=>true|_=>false end.
Definition arity s:=match s with Old a=>D.arity a|Clock c=>H.arity(H.Ctl c)|Ctl Begin|Ctl Leaf1|Ctl Collect=>1
 |Ctl Leaf2|Ctl Split|Ctl Close|Ctl Compiled=>2|Ctl BeginJobs|Ctl Leaf3|Ctl Unpack|Ctl Wrap|Ctl Clear=>3
 |Ctl Spawn|Ctl Extract|Ctl EndClock|Ctl Drop=>4 end.
Definition c {X:Set}s(ws:list(term symbol X)):=node(Ctl s)ws.
Definition z {X:Set}:term symbol X:=node(sort RadixPorts.EndKey)[].
Definition pair {X:Set}(l r:term symbol X):=node(sort RadixPorts.Single)[l;r].
Definition cons_ {X:Set}(l r:term symbol X):=node(sort RadixPorts.Branch)[l;r].
Definition word {X:Set} bs:=rename sort(@RadixPorts.bits X bs).
Definition gauge {X:Set} n:term symbol X:=word(repeat true n).
Definition v:=@var symbol nat.
Definition lifted k:term symbol(option nat):=var(Some k).
Inductive input:Set:=Plan|Sized|Single|Branch|End|Bit(b:bool)|Done|More|Stop.
Definition tag k:=match k with Plan=>Old(D.Ctl D.Plan)|Sized=>Clock H.Sized|Single=>sort RadixPorts.Single|Branch=>sort RadixPorts.Branch
 |End=>sort RadixPorts.EndKey|Bit b=>sort(RadixPorts.Digit b)|Done=>Clock H.Done|More=>drive RadixDriveRules.More|Stop=>drive RadixDriveRules.Stop end.
Definition special x:=match x with Old(D.Ctl D.Plan)=>Some Plan| Clock H.Sized=>Some Sized|Clock H.Done=>Some Done
 |Old(D.Old(L.Old(B.Old(D.T.Old(D.S.Core(D.K.Core(RadixLevelHost.Drive RadixDriveRules.More)))))))=>Some More
 |Old(D.Old(L.Old(B.Old(D.T.Old(D.S.Core(D.K.Core(RadixLevelHost.Drive RadixDriveRules.Stop)))))))=>Some Stop
 | _=>None end.
Definition decode x:=match special x with Some k=>Some k|None=>match x with Old a=>match D.data a with Some(D.C.Sort RadixPorts.Single)=>Some Single|Some(D.C.Sort RadixPorts.Branch)=>Some Branch|Some(D.C.Sort RadixPorts.EndKey)=>Some End|Some(D.C.Sort(RadixPorts.Digit b))=>Some(Bit b)|_=>None end|_=>None end end.
Definition seed {X:Set}(at_ mask cap ww o:term symbol X):graph symbol X:=
 equation cap(node(atlas(A.Old(A.E.Cmd(A.E.Seed true true))))[
   node(atlas(A.Cmd A.Begin))[at_;mask;node(render(R.Cmd R.Start))[node(pack B.Start)[ww;node(drive RadixDriveRules.Stop)[];o]]]]).
Definition extra k op:option(graph symbol nat):=match k,op with
 |Plan,Begin=>Some(equation(v 1)(node(Clock(H.Floor H.T.Six false))[gauge 15;c BeginJobs[v 0;v 2;v 3]]))
 |Sized,BeginJobs=>Some(equation(v 2)(c Spawn[v 0;v 1;z;v 3]))
 |Branch,Spawn=>Some(fresh(beside(equation(lifted 0)(c Leaf1[var None]))(equation(lifted 1)(c Spawn[lifted 2;lifted 3;cons_(var None)(lifted 4);lifted 5]))))
 |End,Spawn=>Some(equation(v 1)(c Unpack[v 0;v 2;v 3]))
 |Single,Leaf1=>Some(equation(v 0)(c Leaf2[v 1;v 2]))
 |Single,Leaf2=>Some(equation(v 1)(c Leaf3[v 0;v 2;v 3]))
 |Single,Leaf3=>Some(seed(v 2)(v 3)(v 0)(v 1)(v 4))
 |Single,Unpack=>Some(equation(v 1)(c Extract[v 0;v 2;v 3;v 4]))
 |Single,Extract=>Some(equation(v 3)(node(Clock H.Tick)[v 1;c EndClock[v 2;v 0;v 4;v 5]]))
 |Done,EndClock=>Some(equation(v 0)(c Clear[pair(v 2)(pair(v 3)(v 1));v 4;v 5]))
 |Bit _,Clear=>Some(equation(v 0)(c Clear[v 1;v 2;v 3]))
 |End,Clear=>Some(equation(v 1)(c Collect[c Close[v 0;v 2]]))
 |End,Collect=>Some(equation(node(drive RadixDriveRules.Stop)[])(v 0))
 |Branch,Collect=>Some(equation(v 0)(c Split[v 1;v 2]))
 |More,Split=>Some(equation(v 2)(c Drop[v 0;v 1;v 3;v 4]))
 |Stop,Drop=>Some(equation(v 2)(c Collect[c Wrap[v 0;v 1;v 3]]))
 |More,Wrap=>Some(equation(node(drive RadixDriveRules.More)[v 3;v 4;node(drive RadixDriveRules.More)[v 0;v 1;v 2]])(v 5))
 |Stop,Wrap=>Some(equation(node(drive RadixDriveRules.More)[v 0;v 1;node(drive RadixDriveRules.Stop)[]])(v 2))
 |More,Close=>Some(equation(c Compiled[node(drive RadixDriveRules.More)[v 0;v 1;v 2];v 3])(v 4))
 |Stop,Close=>Some(equation(c Compiled[node(drive RadixDriveRules.Stop)[];v 0])(v 1))
 |_,_=>None end.
Definition clockdata x:=match x with Old a=>match D.data a with Some(D.C.Sort s)=>Some(H.Sort s)|_=>None end|Clock c=>Some(H.Ctl c)|_=>None end.
Definition timed x c:=match clockdata x with Some p=>option_map(place clock)(H.table p(H.Ctl c))|None=>None end.
Definition table x y:=match y with Old b=>match x with Old a=>option_map(place Old)(D.table a b)|_=>None end|Clock c=>timed x c|Ctl c=>match decode x with Some k=>extra k c|None=>None end end.
Lemma clock_back s:clockdata(clock s)=Some s.
Proof. destruct s as[a|c];[change(match D.data(D.copier(D.C.Sort a))with Some(D.C.Sort s)=>Some(H.Sort s)|_=>None end=Some(H.Sort a));now rewrite D.data_returns|reflexivity]. Qed.
Lemma clock_from x s:clockdata x=Some s->x=clock s.
Proof. destruct x as[a|c|c];[cbn[clockdata];destruct(D.data a)as[[b|j]|]eqn:E;try discriminate;intro U;inversion U;subst;apply D.data_rep in E;now subst|intros E;inversion E;reflexivity|discriminate]. Qed.
Lemma special_from x k:special x=Some k->x=tag k.
Proof. unfold special;repeat match goal with |-context[match ?s with _=>_ end]=>destruct s end;try discriminate;intros E;inversion E;reflexivity. Qed.
Lemma decoded x k:decode x=Some k->x=tag k.
Proof. unfold decode;destruct(special x)as[i|]eqn:E;[intro U;inversion U;subst;apply special_from,E|];destruct x as[a|c|c];try discriminate;destruct(D.data a)as[[s|j]|]eqn:T;try discriminate;apply D.data_rep in T;subst;destruct s;try discriminate;intros U;inversion U;reflexivity. Qed.
Lemma clock_pol s:positive(clock s)=H.positive s. Proof. destruct s as[a|c];[destruct a|];reflexivity. Qed.
Lemma clock_ar s:arity(clock s)=H.arity s. Proof. destruct s as[a|c];[destruct a|];reflexivity. Qed.
Lemma clock_hit p n g:H.table p n=Some g->table(clock p)(clock n)=Some(place clock g).
Proof. destruct n as[a|c];[destruct p as[p|p];destruct p,a;repeat match goal with b:bool|-_=>destruct b end;discriminate|change(H.table p(H.Ctl c)=Some g->timed(clock p)c=Some(place clock g));unfold timed;rewrite clock_back;intros ->;reflexivity]. Qed.
Definition checked a s:=match extra a s with None=>true|Some g=>positive(tag a) && negb(positive(Ctl s)) && conserved(free_names g)(seq 0(arity(tag a)+arity(Ctl s))) && bound_ok g && graph_arity arity g && (size g<=?24)end.
Lemma extra_rules a s:checked a s=true. Proof. destruct a,s;try destruct b;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 24.
Proof. intros x y g T0;destruct y as[b|c0|c0].
 - destruct x as[a|a|a];try discriminate;assert(F:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old D.positive positive D.arity arity D.table 16 a b g (fun _=>eq_refl)(fun _=>eq_refl)D.signature);exact T0).
   change(option_map(place Old)(D.table a b)=Some g)in T0;destruct(D.table a b)as[r|]eqn:E;try discriminate;inversion T0;subst;unfold intact in F;rewrite regraph_size;destruct(@D.signature _ _ _ E)as(_&_&_&_&_&Size);intuition lia.
 - change(timed x c0=Some g)in T0;unfold timed in T0;destruct(clockdata x)as[p|]eqn:E;try discriminate;apply clock_from in E;subst x.
   assert(F:intact positive arity(clock p)(clock(H.Ctl c0))g)by(eapply(@inherit _ _ clock H.positive positive H.arity arity H.table 5 p(H.Ctl c0)g clock_pol clock_ar H.signature);exact T0).
   destruct(H.table p(H.Ctl c0))as[r|]eqn:U;try discriminate;inversion T0;subst;unfold intact in F;rewrite regraph_size;destruct(@H.signature _ _ _ U)as(_&_&_&_&_&Size);intuition lia.
 - change(match decode x with Some a=>extra a c0|None=>None end=Some g)in T0;destruct(decode x)as[k|]eqn:E;try discriminate;apply decoded in E;subst;pose proof(extra_rules k c0)as F;unfold checked in F;rewrite T0,!andb_true_iff,negb_true_iff,Nat.leb_le in F;destruct F as[[[[[Pol N] Fr] Bd] Ar] Size];repeat split;auto using conservation,internal_ok. Qed.
Print Assumptions signature.
