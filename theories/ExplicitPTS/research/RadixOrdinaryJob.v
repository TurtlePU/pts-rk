From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive descriptor:Set:=Local|Global|Product|Applied|Erased.
Inductive label:Set:=Source(k:descriptor)|Raw|Virtual|Start|Run|ReadTarget(k:descriptor)|Plan(k:descriptor)(product:bool)|Answer(bit:bool).
Definition pos k:=match k with Start|Run|ReadTarget _=>false|_=>true end.
Definition aux k:=match k with Source _|Virtual=>2|Raw=>1|Start=>5|Run=>0|ReadTarget _=>6|Plan _ true=>8|Plan _ false=>7|Answer _=>3 end.
Definition v:=@var label nat.
Definition table(p n:label):option(graph label nat):=match p,n with
 |Source k,Start=>Some(equation(v 2)(node(ReadTarget k)[v 0;v 1;v 3;v 4;v 5;v 6]))
 |Raw,ReadTarget k=>Some(equation(node(Plan k false)[v 1;v 2;v 0;v 3;v 4;v 5;v 6])(node Run[]))
 |Virtual,ReadTarget k=>Some(equation(node(Plan k true)[v 2;v 3;v 0;v 1;v 4;v 5;v 6;v 7])(node Run[]))|_,_=>None end.
Definition checked p n:=match table p n with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?2)|None=>true end.
Lemma bounds p n:checked p n=true. Proof. destruct p,n;try destruct product;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 2.
Proof. intros p n g E;pose proof(bounds p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Inductive target(X:Type):=At(t:X)|Pair(a b:X).
Arguments At {_}. Arguments Pair {_}.
Definition destination {U:Set}(d:target(term label U)):=match d with At t=>node Raw[t]|Pair a b=>node Virtual[a;b]end.
Definition input {U:Set} k x y d synth orig slots(o:term label U):=equation(node(Source k)[x;y])(node Start[destination d;synth;orig;slots;o]).
Definition pending {U:Set} k x y d synth orig slots(o:term label U):=match d with At t=>equation(node(Plan k false)[x;y;t;synth;orig;slots;o])(node Run[])
 |Pair a b=>equation(node(Plan k true)[x;y;a;b;synth;orig;slots;o])(node Run[]) end.
Definition output {U:Set} yes synth orig slots(o:term label U):=equation(node(Answer yes)[synth;orig;slots])o.
Theorem prepare {U:Set} k x y d synth orig slots(o:term label U):
 RadixBackendWire.path pos table(input k x y d synth orig slots o)2 2(pending k x y d synth orig slots o).
Proof. destruct d;eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|apply RadixBackendWire.firing;reflexivity|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]. Qed.
Print Assumptions prepare.
