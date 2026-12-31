From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector NetALU RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryPoint RadixOrdinaryReduce RadixOrdinaryMaterial RadixRAMArithmetic.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive ctl:Set:=At|Pair|Eval|Atom|Left|Right|Sum|Values(closed:bool)|Single|Both.
Inductive label:Set:=K(s:RadixOrdinaryPoint.label)|C(c:ctl).
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition pc s:=K(RadixOrdinaryPoint.C s).
Definition reduce s:=K(RadixOrdinaryPoint.K s).
Definition recipe f:=reduce(RadixOrdinaryReduce.mat(RadixOrdinaryMaterial.Recipe f)).
Definition ar s:=K(RadixOrdinaryPoint.ar(RadixRAMArithmetic.New s)).
Definition pos k:=match k with K s=>RadixOrdinaryPoint.pos s|C At|C Pair|C(Values _)|C Single|C Both=>true|_=>false end.
Definition aux k:=match k with K s=>RadixOrdinaryPoint.aux s|C At|C Atom|C Single=>1|C Pair|C Left|C Both=>2|C Eval=>3|C Right=>4|C Sum|C(Values _)=>5 end.
Definition v:=@var label nat.
Definition fetch {U:Set} p t db(o:term label U):=equation p(node(pc RadixOrdinaryPoint.Pad)[node(pc RadixOrdinaryPoint.Lookup)[t;db;o]]).
Definition get {U:Set} x t db(o:term label U):=equation x(c Eval[t;db;o]).
Definition returned {U:Set} cl t db r n s(o:term label U):=equation(c(Values cl)[t;db;r;n;s])o.
Definition plus1 {U:Set} x y(o:term label U):=equation x(node(ar(RadixRAMArithmetic.Calc RadixRAMArithmetic.Plus true Eq))[y;o]).
Definition keep {U:Set} p(o:term label U) :=node(pc RadixOrdinaryPoint.Drop)[p;o].
Definition own p n:option(graph label nat):=match p,n with
 |At,Eval=>Some(fetch(v 0)(v 1)(v 2)(c Atom[v 3]))
 |Pair,Eval=>Some(fetch(v 0)(v 2)(v 3)(c Left[v 1;v 4]))|_,_=>None end.
Inductive action:Set:=Found(b:bool)|Added(c:bool)(ord:comparison).
Definition seen s:=match s with RadixOrdinaryPoint.C(RadixOrdinaryPoint.Found b)=>Some(Found b)|RadixOrdinaryPoint.K p=>match RadixOrdinaryPoint.afrom p with Some(RadixRAMArithmetic.New(RadixRAMArithmetic.Returned b k))=>Some(Added b k)|_=>None end|_=>None end.
Definition agent e:=match e with Found b=>pc(RadixOrdinaryPoint.Found b)|Added b k=>ar(RadixRAMArithmetic.Returned b k)end.
Definition fresh e n:option(graph label nat):=match e,n with
 |Found b,Atom=>Some(returned b(v 0)(v 1)(node(recipe RadixOrdinaryMaterial.Leaf)[v 2])(c Single[v 3])(v 4)(v 5))
 |Found _,Left=>Some(fetch(v 5)(v 0)(v 1)(c Right[v 2;v 3;v 4;v 6]))
 |Found _,Right=>Some(plus1(v 7)(v 4)(c Sum[v 0;v 1;node(recipe RadixOrdinaryMaterial.Product)[v 5;v 2];c Both[v 6;v 3];v 8]))
 |Added _ _,Sum=>Some(equation(v 1)(keep(v 2)(keep(c(Values false)[v 3;v 4;v 5;v 6;v 0])(v 7))))
 |_,_=>None end.
Definition table p n:=match p,n with K x,K y=>option_map(place K)(RadixOrdinaryPoint.table x y)|K x,C n=>match seen x with Some e=>fresh e n|_=>None end|C p,C n=>own p n|_,_=>None end.
Lemma older p n:table(K p)(K n)=option_map(place K)(RadixOrdinaryPoint.table p n). Proof. reflexivity. Qed.
Lemma exact_event p e:seen p=Some e->agent e=K p.
Proof. unfold seen;destruct p as[p|p];[destruct(RadixOrdinaryPoint.afrom p)as[a|]eqn:A;try discriminate;destruct a as[x|c];try discriminate;destruct c;try discriminate;intros E;injection E as <-;unfold agent,ar;now rewrite(RadixOrdinaryPoint.aexact _ A)|destruct p;try discriminate;intros E;now injection E as <-]. Qed.
Definition test p n z:=match z with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?20)|None=>true end.
Lemma new_ok p n:test(C p)(C n)(own p n)=true. Proof. destruct p,n;reflexivity. Qed.
Lemma old_ok e n:test(agent e)(C n)(fresh e n)=true. Proof. destruct e,n;try destruct b;reflexivity. Qed.
Lemma tested p n z g:test p n z=true->z=Some g->pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=20.
Proof. intros H ->;unfold test in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros[p|p][n|n]g E;try discriminate.
 - rewrite older in E;destruct(RadixOrdinaryPoint.table p n)as[z|]eqn:S;try discriminate;injection E as <-;exact(@embedded _ _ K _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)RadixOrdinaryPoint.signature S).
 - change(match seen p with Some e=>fresh e n|_=>None end=Some g)in E;destruct(seen p)as[e|]eqn:S;try discriminate;rewrite <-(exact_event _ S);apply(@tested _ _ _ _ (old_ok e n)E).
 - apply(@tested _ _ _ _ (new_ok p n)E). Qed.
Print Assumptions signature.
