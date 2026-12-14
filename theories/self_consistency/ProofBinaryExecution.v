(** Operation accounting for the literal numerical proof codec, including
    conversion from the nat interface. The deliberately simple conversion
    takes linear work in p, hence exponential work in its binary length.
    This is still below the selected polynomial-height tower allowance. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia
  NArith.NArith NArith.Nnat PArith.Pnat.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec
  ExplicitDecoderExecution ExplicitCompilerBudget.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
Import ListNotations.
Module ProofBinaryExecution.
Import ProofBinaryCodec.ProofBinaryCodec ExplicitDecoderExecution.ExplicitDecoderExecution
  ExplicitCompilerBudget.ExplicitCompilerBudget.

Fixpoint number_run n:N*nat:=match n with
 |0=>(N0,1)|S n=>let r:=number_run n in(N.succ(fst r),2+snd r)end.
Lemma number_value n:fst(number_run n)=N.of_nat n.
Proof. induction n;cbn [number_run fst];[reflexivity|];rewrite IHn,Nat2N.inj_succ;reflexivity. Qed.
Lemma number_work n:snd(number_run n)=2*n+1.
Proof. induction n;cbn [number_run snd];lia. Qed.
Fixpoint unpack_run p:list bool*nat:=match p with
 |xH=>([],1)|xO p=>let r:=unpack_run p in(false::fst r,2+snd r)
 |xI p=>let r:=unpack_run p in(true::fst r,2+snd r)end.
Lemma unpack_value p:fst(unpack_run p)=unpack p.
Proof. induction p;cbn [unpack_run unpack fst];congruence. Qed.
Lemma unpack_work p:snd(unpack_run p)<=2*positive_length p.
Proof. induction p;cbn [unpack_run snd positive_length];lia. Qed.
Lemma unpack_length p:S(length(unpack p))=positive_length p.
Proof. induction p;cbn [unpack length positive_length];lia. Qed.
Fixpoint length_run{A}(xs:list A):nat*nat:=match xs with
 |[]=>(0,1)|_::xs=>let r:=length_run xs in(S(fst r),2+snd r)end.
Lemma length_value A(xs:list A):fst(length_run xs)=length xs.
Proof. induction xs;cbn [length_run fst length];congruence. Qed.
Lemma length_work A(xs:list A):snd(length_run xs)=2*length xs+1.
Proof. induction xs;cbn [length_run snd length];lia. Qed.
Fixpoint read_run fuel xs:option(code*list bool)*nat:=match fuel,xs with
 |S k,false::a::b::c::d::e::xs=>
   match read_tag a b c d e with Some t=>(Some(Atom t,xs),32)|None=>(None,32)end
 |S k,true::xs=>add_cost 4(p <~ read_run k xs;;q <~ read_run k(snd p);;ret(Pair(fst p)(fst q),snd q))
 |_,_=>(None,1)end.
Theorem read_value fuel:forall xs,fst(read_run fuel xs)=read fuel xs.
Proof.
 induction fuel;intro xs;[reflexivity|];destruct xs as[|b xs];[reflexivity|];destruct b.
 - cbn [read_run read add_cost fst];apply bind_agrees;[apply IHfuel|].
   intro p;apply bind_agrees;[apply IHfuel|];intro q;reflexivity.
 - destruct xs as[|a[|b[|c[|d[|e xs]]]]];try reflexivity;
   cbn [read_run read];destruct(read_tag a b c d e);reflexivity.
Qed.
Theorem read_work fuel:forall xs,snd(read_run fuel xs)<=64*4^fuel.
Proof.
 induction fuel;intro xs;[cbn [read_run snd Nat.pow];lia|].
 assert(HP:1<=4^fuel)by(apply power_at_least_one;lia).
 destruct xs as[|b xs];[cbn [read_run snd Nat.pow];nia|];destruct b.
 - cbn [read_run add_cost snd].
   assert(H:snd(p <~ read_run fuel xs;;q <~ read_run fuel(snd p);;ret(Pair(fst p)(fst q),snd q))<=
     1+64*4^fuel+(1+64*4^fuel+1)).
   { apply bind_work;[apply IHfuel|];intros p EP;apply bind_work;[apply IHfuel|];intros q EQ;reflexivity. }
   cbn [Nat.pow];nia.
 - destruct xs as[|a[|b[|c[|d[|e xs]]]]];cbn [read_run snd];try(cbn [Nat.pow];nia).
   destruct(read_tag a b c d e);cbn [snd Nat.pow];nia.
Qed.
Definition bits_run xs:option code*nat:=let l:=length_run xs in
 let r:=read_run(fst l)xs in
 (match fst r with Some(c,[])=>Some c|_=>None end,3+snd l+snd r).
Lemma bits_value xs:fst(bits_run xs)=decode_bits xs.
Proof. unfold bits_run,decode_bits;cbn [fst];rewrite length_value,read_value;reflexivity. Qed.
Lemma bits_work xs:snd(bits_run xs)<=4+2*length xs+64*4^(length xs).
Proof. unfold bits_run;cbn [snd];rewrite length_value,length_work;pose proof(read_work(length xs)xs);lia. Qed.
Definition decode_run p:option code*nat:=let nr:=number_run p in
 match fst nr with
 |N0=>(None,1+snd nr)
 |Npos q=>let xs:=unpack_run q in let r:=bits_run(fst xs)in(fst r,2+snd nr+snd xs+snd r)
 end.
Theorem decode_value p:fst(decode_run p)=decode p.
Proof. unfold decode_run,decode;rewrite number_value;destruct(N.of_nat p);[reflexivity|];cbn [fst];rewrite unpack_value,bits_value;reflexivity. Qed.
Lemma positive_upper p:Pos.to_nat p<2^(positive_length p).
Proof. induction p;cbn [positive_length];rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;cbn [Nat.pow];lia. Qed.
Theorem number_upper p:p<2^(bitlength p).
Proof.
 unfold bitlength;pose proof(Nat2N.id p)as H;destruct(N.of_nat p)as[|q];cbn [N.to_nat] in H.
 - subst p;cbn;lia.
 - rewrite <-H;apply positive_upper.
Qed.
Theorem decode_work p:snd(decode_run p)<=8+2*p+4*bitlength p+64*4^(bitlength p).
Proof.
 unfold decode_run,bitlength;rewrite number_value;destruct(N.of_nat p)as[|q];cbn [snd];rewrite number_work;[nia|].
 pose proof(unpack_work q)as HU;pose proof(bits_work(fst(unpack_run q)))as H.
 rewrite unpack_value in H|-*;pose proof(unpack_length q)as HL.
 assert(HP:4^(length(unpack q))<=4^(positive_length q))by(apply Nat.pow_le_mono_r;lia).
 lia.
Qed.
Theorem decode_tower p:snd(decode_run p)<=tower 3(bitlength p+32).
Proof.
 pose proof(decode_work p)as HW;pose proof(number_upper p)as HP.
 set(L:=bitlength p)in *;set(X:=L+32).
 assert(HX:32<=X)by(unfold X;lia).
 assert(HL:L<=X)by(unfold X;lia).
 assert(Htwo:2^L<=2^X)by(apply Nat.pow_le_mono_r;lia).
 assert(Hfour:4^L<=2^(2*X)).
 { change((2^2)^L<=2^(2*X));rewrite <-Nat.pow_mul_r;apply Nat.pow_le_mono_r;lia. }
 assert(Hdouble:2*X<=2^X)by(apply double_le_power;lia).
 assert(HE:2^(2*X)<=tower 2 X).
 { change(2^(2*X)<=2^(2^X));apply Nat.pow_le_mono_r;lia. }
 assert(HXpow:X<=2^X)by lia.
 assert(Hpow:2^X<=tower 2 X).
 { change(2^X<=2^(2^X));apply Nat.pow_le_mono_r;lia. }
 assert(HT:128<=tower 2 X).
 { change(2^7<=2^(2^X));apply Nat.pow_le_mono_r;lia. }
 assert(HB:8+2*p+4*L+64*4^L<=128*tower 2 X)by lia.
 assert(Hscale:128*tower 2 X<=2^(tower 2 X)).
 { (* A quadratic bound avoids any assumption of a constant-time tower. *)
   assert(Hsq:forall n,4<=n->n*n<=2^n).
   { intros n Hn;induction Hn as[|n Hn IH];[reflexivity|].
     cbn [Nat.pow];assert(2*n+1<=n*n)by nia;nia. }
   eapply Nat.le_trans;[apply Nat.mul_le_mono_r;exact HT|apply Hsq;lia]. }
 eapply Nat.le_trans;[exact HW|];eapply Nat.le_trans;[exact HB|exact Hscale].
Qed.
End ProofBinaryExecution.
Print Assumptions ProofBinaryExecution.decode_value.
Print Assumptions ProofBinaryExecution.decode_tower.
