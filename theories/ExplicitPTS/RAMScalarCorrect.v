From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetALU NetPropagate NetGates NetVector
 NetNumerals PRAMScan PRAMProgram PRAMSourceTape PRAMGeneratorMachine RAMScalarKernel RAMScalarCosts RAMScalarRoot.
Import ListNotations.

Definition operand (op:opcode) a b:=match op with
 |add|subtract|multiply=>Cell (nat_word a) (nat_word b)|_=>nat_word a end.
Definition value (op:opcode) a b:=match op with
 |increment=>S a|add=>a+b|subtract=>a-b|multiply=>a*b|half=>a/2|square_root=>Nat.sqrt a
 |bit_depth=>scan_depth a|two_power=>2^a|to_unary=>a end.
Definition output (op:opcode) a b:=match op with to_unary=>port_node a|_=>nat_word(value op a b) end.
Definition width (op:opcode) a b:= 10+length (numeral a)+length (numeral b)+
 match op with two_power|to_unary=>a|_=>0 end.
Definition price (op:opcode) a b:=1000*width op a b^4.

Lemma unary_marks n:marks n Nil=port_node n.
Proof. induction n;cbn [marks port_node];congruence. Qed.
Lemma power_marks n:marks n one=nat_word(2^n).
Proof. induction n;[reflexivity|cbn [marks];rewrite IHn;unfold nat_word;rewrite <-shifted_power;reflexivity]. Qed.
Lemma natural_fit n k:length(numeral n)<=k->n<2^k.
Proof. intro L;pose proof(bit_size _ _ L) as V;now rewrite numeral_value in V. Qed.
Lemma op_width op a b:1<=width op a b /\ length(numeral a)<=width op a b /\length(numeral b)<=width op a b.
Proof. unfold width;lia. Qed.
Lemma one_fit k:1<=k->1<2^k.
Proof. intro K;assert(H:2^1<=2^k) by (apply Nat.pow_le_mono_r;lia);cbn in H;lia. Qed.
Lemma length_fit k:k<2^k.
Proof. induction k;cbn [Nat.pow];lia. Qed.
Lemma phase_prices k:10<=k->
 fee k<=1000*k^4 /\ 3*k+6<=1000*k^4 /\ (k+1)*(fee k+2)<=1000*k^4 /\
 (k+1)*descent k+1<=1000*k^4.
Proof.
 intros K.
 assert (Square:10*k<=k*k) by nia.
 assert (Cube:10*(k*k)<=k*k*k) by nia.
 assert (Fourth:10*(k*k*k)<=k*k*k*k) by nia.
 unfold descent,level_fee,fee,arithmetic_bound;repeat split;cbn [Nat.pow];nia.
Qed.
Lemma externalized s d v z:RAMScalarKernel.path s d v z->
 forall y,RAMScalarKernel.inspect z=Some y->external_path RAMScalarKernel.machine s d v y.
Proof. induction 1;intros y A;[apply external_done;exact A|eapply external_step;eauto]. Qed.
Lemma computed op a b:reaches (boot op (operand op a b)) (out(output op a b)) (price op a b).
Proof.
 set(k:=width op a b);destruct (op_width op a b) as [K [A B]];fold k in K,A,B.
 pose proof (natural_fit _ _ A) as Af;pose proof(natural_fit _ _ B) as Bf.
 pose proof (one_fit _ K) as One;destruct(phase_prices k ltac:(unfold k,width;lia)) as [Fp [Tp [Ep Rp]]].
 unfold price;fold k;destruct op.
 - pose proof(numeric Plus result a 1 k Af One) as P;cbn [ready calculate] in P;rewrite Nat.add_1_r in P;eapply widen;[exact Fp|exact P].
 - eapply widen;[exact Fp|exact(numeric Plus result a b k Af Bf)].
 - eapply widen;[exact Fp|exact(numeric Minus result a b k Af Bf)].
 - eapply widen;[exact Fp|exact(numeric Times result a b k Af Bf)].
 - pose proof(trim result (tl (numeral a))) as P;rewrite half_value,numeral_value in P.
   change (reaches (compute result (cell_operation Normalize (tail(stream(numeral a))))) (out(nat_word(a/2))) (1000*k^4));rewrite stream_tail.
   eapply widen;[|exact P];eapply Nat.le_trans;[|exact Tp];destruct (numeral a);cbn [length tl] in A |- *;lia.
 - pose proof(down_result (numeral a) [] k A) as P;rewrite numeral_value in P.
   eapply widen;[|eapply join;[exact P|apply once;reflexivity]];eapply Nat.le_trans;[|exact Rp];apply Nat.add_le_mono_r,Nat.mul_le_mono_r;lia.
 - destruct a as [|a];[eapply widen;[|apply zero];lia|].
   pose proof (counting (numeral(S a)) 0 k ltac:(pose proof(length_fit k);lia) K) as P.
   cbn [Nat.add] in P;pose proof(clock_length (S a)) as CL;change (length(numeral (S a))=scan_depth (S a)) in CL.
   rewrite CL in P;unfold boot,operand;unfold nat_word;destruct (numeral (S a)) eqn:E;
     [exfalso;exact(positive_bits a E)|].
   eapply widen;[|exact P];eapply Nat.le_trans;[|exact Ep];apply Nat.mul_le_mono_r;lia.
 - pose proof(expansion a k one Af K) as P;rewrite power_marks in P;eapply widen;[|exact P].
   eapply Nat.le_trans;[|exact Ep];apply Nat.mul_le_mono_r;unfold k,width;lia.
 - pose proof(expansion a k Nil Af K) as P;rewrite unary_marks in P;eapply widen;[|exact P].
   eapply Nat.le_trans;[|exact Ep];apply Nat.mul_le_mono_r;unfold k,width;lia.
Qed.
Theorem run op a b:exists d v,
 external_path RAMScalarKernel.machine (start RAMScalarKernel.machine op (operand op a b)) d v (output op a b)
 /\d<=price op a b /\v<=price op a b.
Proof. destruct(computed op a b) as [d [v [P B]]];exists d,v;split;[eapply externalized;[exact P|reflexivity]|exact B]. Qed.
