From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryJob RadixOrdinaryExpr RadixOrdinaryPoint.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive ctl:Set:=Next|Arg|ArgBack|Both|Same|Fast|CitedProduct|Shift|Beta|Sized(target_closed:bool).
Inductive label:Set:=E(s:RadixOrdinaryExpr.label)|J(s:RadixOrdinaryJob.label)|C(c:ctl).
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition e {U:Set} s(xs:list(term label U)):=node(E(RadixOrdinaryExpr.C s))xs.
Definition drop {U:Set} a b:=@node label U(E(RadixOrdinaryExpr.pc RadixOrdinaryPoint.Drop))[a;b].
Definition pos k:=match k with E s=>RadixOrdinaryExpr.pos s|J j=>RadixOrdinaryJob.pos j|C Same|C Fast|C CitedProduct|C Shift|C Beta=>true|_=>false end.
Definition aux k:=match k with E s=>RadixOrdinaryExpr.aux s|J j=>RadixOrdinaryJob.aux j|C Same|C Fast|C CitedProduct=>0|C Shift=>1|C Beta=>3
 |C Next|C Arg=>4|C ArgBack|C Both=>6|C(Sized _)=>10 end.
Definition v:=@var label nat.
Definition get {U:Set} x t z(o:term label U):=equation x(e RadixOrdinaryExpr.Eval[t;z;o]).
Definition start {U:Set} kind(pair:bool)x y target synth t z(o:term label U):=match kind with
 |RadixOrdinaryJob.Erased=>equation y(drop(e RadixOrdinaryExpr.At[x])(e RadixOrdinaryExpr.Eval[t;z;c Next[target;c(if pair:bool then Same else Fast)[];synth;o]]))
 |RadixOrdinaryJob.Local|RadixOrdinaryJob.Global=>get(e RadixOrdinaryExpr.At[y])t z(c Next[target;c Shift[x];synth;o])
 |RadixOrdinaryJob.Product=>get(e RadixOrdinaryExpr.Pair[x;y])t z(c Next[target;c(if pair then Same else CitedProduct)[];synth;o])
 |RadixOrdinaryJob.Applied=>get(e RadixOrdinaryExpr.At[x])t z(c Arg[y;target;synth;o])end.
Definition plan k pair:graph label nat:=if pair:bool then start k true(v 0)(v 1)(e RadixOrdinaryExpr.Pair[v 2;v 3])(v 4)(v 5)(v 6)(v 7)
 else start k false(v 0)(v 1)(e RadixOrdinaryExpr.At[v 2])(v 3)(v 4)(v 5)(v 6).
Definition fresh b n:option(graph label nat):=match n with
 |Next=>Some(get(v 5)(v 0)(v 1)(c Both[v 6;v 2;v 3;v 4;v 7;v 8]))
 |Arg=>Some(get(e RadixOrdinaryExpr.At[v 5])(v 0)(v 1)(c ArgBack[v 6;v 2;v 3;v 4;v 7;v 8]))
 |ArgBack=>Some(get(v 5)(v 0)(v 1)(c Both[c Beta[v 2;v 3;v 4];v 6;v 7;v 8;v 9;v 10]))
 |Both=>Some(equation(v 5)(c(Sized b)[v 9;v 0;v 1;v 6;v 7;v 8;v 2;v 3;v 4;v 10]))
 |_=>None end.
Definition table p n:=match p,n with E a,E b=>option_map(place E)(RadixOrdinaryExpr.table a b)|J a,J b=>match RadixOrdinaryJob.table a b with Some g=>Some(place J g)|None=>match a,b with RadixOrdinaryJob.Plan k pflag,RadixOrdinaryJob.Run=>Some(plan k pflag)|_,_=>None end end
 |E x,C n=>match x with RadixOrdinaryExpr.C(RadixOrdinaryExpr.Values b)=>fresh b n|_=>None end|_,_=>None end.
Lemma older p n:table(E p)(E n)=option_map(place E)(RadixOrdinaryExpr.table p n). Proof. reflexivity. Qed.
Lemma job_hit p n g:RadixOrdinaryJob.table p n=Some g->table(J p)(J n)=Some(place J g). Proof. change(RadixOrdinaryJob.table p n=Some g->match RadixOrdinaryJob.table p n with Some z=>Some(place J z)|None=>match p,n with RadixOrdinaryJob.Plan k pflag,RadixOrdinaryJob.Run=>Some(plan k pflag)|_,_=>None end end=Some(place J g));now intros ->. Qed.
Definition test p n z:=match z with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?20)|None=>true end.
Lemma plan_ok k pair:test(J(RadixOrdinaryJob.Plan k pair))(J RadixOrdinaryJob.Run)(Some(plan k pair))=true. Proof. destruct k,pair;reflexivity. Qed.
Lemma fresh_ok b n:test(E(RadixOrdinaryExpr.C(RadixOrdinaryExpr.Values b)))(C n)(fresh b n)=true. Proof. destruct b,n;reflexivity. Qed.
Lemma tested p n z g:test p n z=true->z=Some g->pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=20.
Proof. intros H ->;unfold test in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros[p|p|p][n|n|n]g Eq;try discriminate.
 - rewrite older in Eq;destruct(RadixOrdinaryExpr.table p n)as[z|]eqn:S;try discriminate;injection Eq as <-;exact(@embedded _ _ E _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)RadixOrdinaryExpr.signature S).
 - destruct p as[p|p];try discriminate;destruct p;try discriminate;apply(@tested _ _ _ _ (fresh_ok closed n)Eq).
 - change(match RadixOrdinaryJob.table p n with Some z=>Some(place J z)|None=>match p,n with RadixOrdinaryJob.Plan k pflag,RadixOrdinaryJob.Run=>Some(plan k pflag)|_,_=>None end end=Some g)in Eq;
   destruct(RadixOrdinaryJob.table p n)as[z|]eqn:S;[injection Eq as <-;destruct(@embedded _ _ J RadixOrdinaryJob.pos pos RadixOrdinaryJob.aux aux RadixOrdinaryJob.table 2 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixOrdinaryJob.signature S)as[A[B[D[F[G Z]]]]];repeat split;auto;lia|destruct p,n;try discriminate;apply(@tested _ _ _ _(plan_ok k product)Eq)]. Qed.
Print Assumptions signature.
