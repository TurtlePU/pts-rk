From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetALU NetPropagate NetGates NetVector
 NetNumerals PRAMProgram PRAMSourceTape PRAMGeneratorMachine RAMScalarKernel.
Import ListNotations.
Definition reaches s z b:=exists d v,RAMScalarKernel.path s d v z /\d<=b /\v<=b.
Lemma zero s:reaches s s 0.
Proof. exists 0,0;auto using RAMScalarKernel.same. Qed.
Lemma join a b c i j:reaches a b i->reaches b c j->reaches a c (i+j).
Proof. intros [d [v [Go [D V]]]] [e [w [Next [E W]]]];exists (d+e),(v+w);split;[eapply RAMScalarKernel.append;eassumption|lia]. Qed.
Lemma widen s z i j:i<=j->reaches s z i->reaches s z j.
Proof. intros I [d [v [Go [D V]]]];exists d,v;split;[exact Go|lia]. Qed.
Lemma once s t:RAMScalarKernel.inspect s=None->next s=(t,1)->reaches s t 1.
Proof. intros A B;exists 1,1;auto using RAMScalarKernel.once. Qed.
Definition fee b:=arithmetic_bound b+6*b+20.
Lemma fee_mono a b:a<=b->fee a<=fee b.
Proof. unfold fee,arithmetic_bound;nia. Qed.
Lemma alu op k x y b:length x<=b->length y<=b->
 reaches (compute k (pair_op op (stream x) (stream y))) (ready k [nat_word (calculate op (number x) (number y))]) (fee b).
Proof.
 intros X Y;destruct (instruction_trace op x y b X Y) as [raw [d [v [T [Num [_ [D V]]]]]]].
 rewrite canonical_value in Num;rewrite canonical_numeral,Num in T.
 exists (S d),(S v);split;[apply (job_path k _ _ _ _ T)|unfold fee;lia].
Qed.
Lemma numeric op k x y b:x<2^b->y<2^b->
 reaches (compute k (pair_op op (nat_word x) (nat_word y))) (ready k [nat_word (calculate op x y)]) (fee b).
Proof. intros X Y;pose proof (alu op k (numeral x) (numeral y) b (numeral_bits _ _ X) (numeral_bits _ _ Y)) as R;now rewrite !numeral_value in R. Qed.
Lemma duplicated k bs:reaches (compute k (duplicate (stream bs))) (ready k [stream bs;stream bs]) (4*length bs+5).
Proof.
 destruct (NetBatch.stream_size bs) as [Shape Size];destruct (joined_copy _ Shape) as [d [v [T [D V]]]].
 pose proof (NetBatch.height_size _ Shape) as H;exists (S d),(S v);split;[apply (job_path k _ _ _ _ T)|lia].
Qed.
Lemma trim k bs:reaches (compute k (cell_operation Normalize (stream bs))) (ready k [nat_word (number bs)]) (3*length bs+6).
Proof.
 destruct (trim_trace bs) as [d [v [T [D V]]]];rewrite canonical_numeral in T;exists (S d),(S v);split;[apply (job_path k _ _ _ _ T)|lia].
Qed.
Lemma positive_bits n:numeral (S n)<>[].
Proof. intro E;pose proof (numeral_value (S n)) as V;rewrite E in V;discriminate. Qed.
Lemma unary_push j x:marks j (NetWords.Bit false x)=NetWords.Bit false (marks j x).
Proof. induction j;cbn [marks];congruence. Qed.
Lemma expansion a b back:a<2^b->1<=b->reaches (expand (nat_word a) back) (out (marks a back)) ((a+1)*(fee b+2)).
Proof.
 revert back;induction a as [|a IH];intros back Fit B.
 - eapply widen;[|apply once;reflexivity];lia.
 - assert (One:1<2^b) by (pose proof (Nat.pow_le_mono_r 2 1 b ltac:(lia) B);cbn in H;lia).
   assert (Step:reaches (expand (nat_word (S a)) back) (compute (expanded back) (pair_op Minus (nat_word (S a)) one)) 1).
   { apply once;[reflexivity|unfold nat_word;destruct (numeral (S a)) eqn:E;[exfalso;exact (positive_bits a E)|reflexivity]]. }
   pose proof (numeric Minus (expanded back) (S a) 1 b Fit One) as Calc.
   change (reaches (compute (expanded back) (pair_op Minus (nat_word (S a)) one)) (expand (nat_word (S a-1)) (NetWords.Bit false back)) (fee b)) in Calc.
   replace (S a-1) with a in Calc by lia.
   pose proof (IH (NetWords.Bit false back) ltac:(lia) B) as Rest;rewrite unary_push in Rest.
   eapply widen;[|exact (join _ _ _ _ _ Step (join _ _ _ _ _ Calc Rest))];nia.
Qed.
Lemma counting xs total b:total+length xs<2^b->1<=b->
 reaches (count_bits (stream xs) (nat_word total)) (out (nat_word (total+length xs))) ((length xs+1)*(fee b+2)).
Proof.
 revert total;induction xs as [|x xs IH];intros t Fit B;[cbn [length];rewrite Nat.add_0_r;eapply widen;[|apply once;reflexivity];lia|].
 cbn [length] in Fit |- *;assert (One:1<2^b) by (pose proof (Nat.pow_le_mono_r 2 1 b ltac:(lia) B);cbn in H;lia).
 pose proof (numeric Plus (counted (stream xs)) t 1 b ltac:(lia) One) as Calc;
 change (reaches (compute (counted (stream xs)) (pair_op Plus (nat_word t) one)) (count_bits (stream xs) (nat_word (t+1))) (fee b)) in Calc.
 pose proof (IH (t+1) ltac:(lia) B) as Rest;replace (t+1+length xs) with (t+S(length xs)) in Rest by lia.
 eapply widen;[|eapply join;[apply once;reflexivity|exact (join _ _ _ _ _ Calc Rest)]];nia.
Qed.
