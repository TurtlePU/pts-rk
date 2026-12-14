From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Vectors.Fin Lia.
From PTSrk.ExplicitPTS Require Import NetVector NetBits RAMPortGraph RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Gauge.
Variable b:nat.
Definition phase:=Fin.t(S b).
Definition index(i:phase):=proj1_sig(Fin.to_nat i).
Definition tick i:=index i=?b.
Definition next(i:phase):phase:=Fin.of_nat_lt(Nat.mod_upper_bound(S(index i))(S b)(Nat.neq_succ_0 b)).
Lemma index_lt i:index i<S b. Proof. exact(proj2_sig(Fin.to_nat i)). Qed.
Lemma balance i:index(next i)+S b*Nat.b2n(tick i)=S(index i).
Proof. unfold next,index at 1;rewrite Fin.to_nat_of_nat;cbn[proj1_sig];unfold tick;pose proof(index_lt i);
 destruct(Nat.eqb_spec(index i)b);cbn[Nat.b2n];[rewrite e,Nat.mod_same by lia|rewrite Nat.mod_small by lia];lia. Qed.
Fixpoint ticks i(bs:list bool):=match bs with []=>0|_::tl=>Nat.b2n(tick i)+ticks(next i)tl end.
Fixpoint final_ i(bs:list bool):=match bs with []=>i|_::tl=>final_(next i)tl end.
Lemma counter bs:forall i,index(final_ i bs)+S b*ticks i bs=index i+length bs.
Proof. induction bs;intro i;[cbn;lia|cbn[ticks final_ length];specialize(IHbs(next i));pose proof(balance i);nia]. Qed.
Inductive label:Set:=End|Bit(a:bool)|ZEnd|ZBit|WEnd|WBit|Skip(j:Fin.t 3)|Count(i:phase)|Back(a wrap:bool)|Restore(a:bool)|Built.
Definition pos k:=match k with End|Bit _|ZEnd|ZBit|WEnd|WBit|Built=>true|_=>false end.
Definition aux k:=match k with End|ZEnd|WEnd=>0|Built=>4|_=>1 end.
Definition v:=@var label nat.
Definition c {A:Set} s(xs:list(term label A)):=node s xs.
Fixpoint zeros {A:Set} n(t:term label A):term label A:=match n with 0=>t|S n=>c ZBit[zeros n t]end.
Definition end_ {A:Set}:term label A:=c End[].
Definition skip(k:Fin.t 3):label:=match k with Fin.F1=>Count Fin.F1|Fin.FS _=>if (proj1_sig(Fin.to_nat k)=?1)then Skip Fin.F1 else Skip(Fin.FS Fin.F1)end.
Definition table(p n:label):option(graph label nat):=match p,n with
 |Bit a,Skip k=>Some(equation(v 0)(c(skip k)[c(Restore a)[v 1]]))
 |End,Count _=>Some(equation(c Built[end_;c WEnd[];zeros 6(c ZEnd[]);c ZEnd[]])(v 0))
 |Bit a,Count i=>Some(equation(v 0)(c(Count(next i))[c(Back a(tick i))[v 1]]))
 |Built,Back a wrap=>Some(equation(c Built[c(Bit a)[v 0];c WBit[v 1];zeros(if wrap then 2 else 0)(v 2);zeros(if wrap then 5 else 1)(v 3)])(v 4))
 |Built,Restore a=>Some(equation(c Built[c(Bit a)[v 0];v 1;v 2;v 3])(v 4))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some h=>
 pos p &&negb(pos n)&&conserved(free_names h)(seq 0(aux p+aux n))&&bound_ok h&&graph_arity aux h&&(size h<=?12)end.
Lemma skip_arity k:aux(skip k)=1.
Proof. unfold skip;destruct k;cbn;[reflexivity|destruct(Nat.eqb _ _);reflexivity]. Qed.
Lemma local p n:checked p n=true.
Proof. destruct p,n;try reflexivity;repeat match goal with t:bool|-_=>destruct t end;try reflexivity.
 all:pose proof(skip_arity j)as Ar;unfold checked;cbn[table];destruct(skip j);try reflexivity;discriminate. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g E;pose proof(local p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Fixpoint word {A:Set} bs:term label A:=match bs with []=>end_|a::tl=>c(Bit a)[word tl]end.
Definition blank {A:Set} n:term label A:=zeros n(c ZEnd[]).
Fixpoint rawblank {A:Set} n:term label A:=match n with 0=>c WEnd[]|S n=>c WBit[rawblank n]end.
Lemma add_zeros {A:Set} m n:zeros m(@blank A n)=blank(m+n).
Proof. induction m;[reflexivity|cbn[zeros Nat.add];unfold blank in *;cbn[zeros];now rewrite IHm]. Qed.
Definition built {A:Set} i bs(o:term label A):=let t:=ticks i bs in equation(c Built[word bs;rawblank(length bs);blank(2*t+6);blank(length bs+4*t)])o.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Lemma count {A:Set} bs:forall i(o:term label A),RadixBackendWire.path pos table(equation(word bs)(c(Count i)[o]))(1+2*length bs)(1+2*length bs)(built i bs o).
Proof. induction bs as[|a bs IH];intros;[fire|];replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn;lia).
 eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[apply IH|];unfold built;cbn[ticks length];destruct(tick i)eqn:Wrap;cbn[Nat.b2n];apply RadixBackendWire.one,RadixBackendWire.firing;
 cbn[Nat.b2n].
 - replace(2*(1+ticks(next i)bs)+6)with(2+(2*ticks(next i)bs+6))by lia;
   replace(S(length bs)+4*(1+ticks(next i)bs))with(5+(length bs+4*ticks(next i)bs))by lia;reflexivity.
 - replace(S(length bs)+4*(0+ticks(next i)bs))with(1+(length bs+4*ticks(next i)bs))by lia;reflexivity. Qed.
Definition gauge {A:Set} bs(o:term label A):=equation(word bs)(c(Skip(Fin.FS(Fin.FS Fin.F1)))[o]).
Theorem serial {A:Set} q bs(o:term label A):length bs=3+NetBits.width(S b)q->
 let e:=NetBits.exponent q in let w:=NetBits.width(S b)q in
 RadixBackendWire.path pos table(gauge bs o)(2*w+7)(2*w+7)
 (equation(c Built[word bs;rawblank w;blank(6+2*e);blank(w+4*e)])o).
Proof. intros Size e w;destruct bs as[|a [|d [|g tl]]];try discriminate;change(S(S(S(length tl)))=S(S(S w)))in Size;injection Size as L.
 pose proof(counter tl Fin.F1)as P;change(index Fin.F1)with 0 in P;pose proof(index_lt(final_ Fin.F1 tl))as R.
 assert(T:ticks Fin.F1 tl=e)by(rewrite L in P;unfold w,NetBits.width in P;fold e in P;nia).
 replace(2*w+7)with(1+(1+(1+((1+2*length tl)+(1+(1+1))))))by lia.
 do 3(eapply RadixBackendWire.link;[fire|]);eapply RadixBackendWire.link;[apply count|];unfold built;rewrite L,T,Nat.add_comm with(n:=2*e)(m:=6).
 eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[fire|fire]. Qed.
End Gauge.
Print Assumptions serial.
