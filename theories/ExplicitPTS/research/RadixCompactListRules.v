From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive work:Set:=Sort|Inline|Virtual|Equal|Paths.
Definition live k:=match k with Sort=>1|Inline|Equal|Paths=>2|Virtual=>3 end.
Inductive kind:Set:=Absent|ZeroRank|Component|Local|Global|Product|Applied|Erased.
Inductive socket:Set:=Collected|Archive|Job(k:work)|SharedJob|Nil|ScalarLoop(b:bool)|DeclCalc|DeclSelect|DomainTake|DomainPresent|DomainAbsent|Drop|Copy|ReadSource|Raw|ScalarCase|Borrow(k:kind)|ScalarResult(b:bool)|One(b:bool)|Pad|PadLeft|Issued|Guard(b:bool).
Inductive ctl:Set:=Enter|Open|ExportAll|Carry|Loop|Resume|Shared|Classify|AppliedAt|Issue|After|Await|Done|Private|Export|Emitted.
Inductive label:Set:=X(x:socket)|C(c:ctl).
Definition sign x:=match x with Collected|Archive|Job _|SharedJob|Nil|DomainPresent|DomainAbsent|Raw|Borrow _|ScalarResult _|One _|Issued|Guard _=>true|_=>false end.
Definition degree x:=match x with Collected=>3|Archive=>7|Job k=>S(live k)|SharedJob|One _|Issued|DomainPresent=>match x with DomainPresent=>3|_=>4 end|Nil=>0|ScalarLoop _|ReadSource=>5|DeclCalc|DeclSelect|Drop|DomainAbsent|ScalarCase=>2|DomainTake|Copy|Raw|Pad|Guard _=>1|Borrow _|PadLeft=>7|ScalarResult _=>3 end.
Definition pos k:=match k with X x=>sign x|C Carry|C Resume|C Issue|C Done|C Private|C Emitted=>true|_=>false end.
Definition aux k:=match k with X x=>degree x|C Enter=>7|C Open=>9|C ExportAll=>6|C Carry=>5|C Loop|C Shared=>10|C Resume=>6|C AppliedAt=>7|C Classify|C Done|C Export=>2|C Issue|C After|C Await=>7|C Private=>8|C Emitted=>3 end.
Definition c {U:Set} k(xs:list(term label U)):=node(C k)xs.
Definition x {U:Set} s(xs:list(term label U)):=node(X s)xs.
Definition v:=@var label nat.
Definition loop {U:Set} tail raw src hd ord count pool org slots acc(o:term label U):=equation tail(c Loop[raw;src;hd;ord;count;pool;org;slots;acc;o]).
Definition guard {U:Set} b acc:=@x U(Guard b)[acc].
(* The last scalar continuation is retained as a live wire. Store the request's
   tail, count, catalog banks and accumulated replies in Resume itself. *)
Definition scalar k:=let n:=live k in let f:=fun i=>v(S n+i)in
 equation(x(Job k)(map v(seq 0 n)++[c Resume[v n;f 4;f 5;f 6;f 7;f 8]]))(x(ScalarLoop true)[f 0;f 1;f 2;f 3;f 9]).
Definition remote:=equation(v 0)(x Drop[v 8;x DeclCalc[v 1;x DeclSelect[v 4;x DomainTake[c Shared[v 2;v 3;v 5;v 6;v 7;v 9;v 10;v 11;v 12;v 13]]]]]).
Definition ext p n:option(graph label nat):=match p,n with
 |Collected,Enter=>Some(equation(v 2)(c Open[v 0;v 1;v 3;v 4;v 5;v 6;v 7;v 8;v 9]))
 |Archive,Open=>Some(loop(v 8)(v 7)(v 1)(v 4)(v 9)(v 0)(v 10)(v 11)(v 12)(v 13)(c ExportAll[v 14;v 2;v 3;v 5;v 6;v 15]))
 |Job k,Loop=>Some(scalar k)|SharedJob,Loop=>Some remote
 |Nil,Loop=>Some(equation(c Done[v 8;c Private[v 0;v 1;v 2;v 3;v 4;v 5;v 6;v 7]])(v 9))
 |DomainPresent,Shared=>Some(equation(v 3)(x Copy[x ReadSource[v 0;v 5;v 6;x Raw[v 2];c Classify[v 7;c After[v 4;v 1;v 8;v 9;v 10;v 11;v 12]]]]))
 |DomainAbsent,Shared=>Some(equation(v 2)(x Drop[v 3;c Loop[v 0;v 4;v 5;v 6;v 1;v 7;v 8;v 9;guard false(v 10);v 11]]))
 |ScalarResult b,Classify=>Some(equation(x(One b)[v 0;v 1;v 2;v 3])(v 4))
 |Borrow Applied,Classify=>Some(equation(v 3)(x Drop[v 6;c AppliedAt[v 4;v 5;v 0;v 1;v 2;v 7;v 8]]))
 |Borrow k,Classify=>Some(equation(x(Borrow k)(map v(seq 0 7)))(x ScalarCase[v 7;v 8]))
 |Raw,AppliedAt=>Some(equation(c Issue[v 1;v 0;v 2;v 3;v 4;v 5;v 6])(v 7))
 |One b,After=>Some(loop(v 4)(v 0)(v 1)(v 2)(v 3)(v 5)(v 6)(v 7)(v 8)(guard b(v 9))(v 10))
 |Issued,Await=>Some(loop(v 4)(v 6)(v 7)(v 8)(v 9)(v 5)(v 0)(v 1)(v 2)(v 3)(v 10))
 |_,_=>None end.
Definition outward p n:=match p,n with Resume,ScalarLoop b=>Some(loop(v 0)(v 6)(v 7)(v 8)(v 9)(v 1)(v 2)(v 3)(v 4)(guard b(v 5))(v 10))|_,_=>None end.
Definition own p n:=match p,n with
 |Issue,After=>Some(equation(v 0)(x Pad[x PadLeft[v 1;v 2;v 9;v 10;v 11;v 12;c Await[v 7;v 8;v 3;v 4;v 5;v 6;v 13]]]))
 |Done,ExportAll=>Some(equation(c Emitted[v 0;v 2;c Carry[v 1;v 3;v 4;v 5;v 6]])(v 7))
 |Done,Export=>Some(equation(c Emitted[v 0;v 2;v 1])(v 3))|_,_=>None end.
Definition table p n:=match p,n with X p,C n=>ext p n|C p,X n=>outward p n|C p,C n=>own p n|_,_=>None end.
Definition test p n:=match table p n with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?20)|None=>true end.
Lemma checked p n:test p n=true.
Proof. destruct p as[p|p],n as[n|n];try reflexivity;destruct p,n;try reflexivity;repeat match goal with j:work|-_=>destruct j|k:kind|-_=>destruct k|b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Eq;pose proof(checked p n)as H;unfold test in H;rewrite Eq,!andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Print Assumptions signature.
