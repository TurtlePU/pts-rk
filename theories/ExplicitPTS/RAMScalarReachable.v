From Stdlib Require Import Arith.PeanoNat List Bool Lia Arith.Wf_nat.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetALU NetBatch NetGates NetVector
 NetNumerals PRAMProgram PRAMSourceTape PRAMGeneratorMachine RAMScalarKernel RAMScalarRoot RAMScalarCorrect RAMScalarLocality RAMScalarRules RAMScalarTrace.
Import ListNotations.
Lemma word_head xs:bit_head(stream xs).
Proof. destruct xs;exact I. Qed.
Lemma word_low xs:low_pair(stream xs).
Proof. destruct xs;[exact I|apply word_head]. Qed.
Lemma boo b:bit_result(nat_word(Nat.b2n b)).
Proof. destruct b;exact I. Qed.
Lemma call op k xs ys:reply_shape k [nat_word(calculate op (number xs)(number ys))]->
 safe_path (compute k(pair_op op(stream xs)(stream ys)))(ready k [nat_word(calculate op(number xs)(number ys))]).
Proof.
 intro Shape;destruct(instruction_trace op xs ys (Nat.max(length xs)(length ys)) ltac:(lia) ltac:(lia)) as [raw [d [v [Go [Num _]]]]].
 rewrite canonical_value in Num;rewrite canonical_numeral,Num in Go;eapply job_return;eassumption.
Qed.
Lemma numeric op k x y:reply_shape k [nat_word(calculate op x y)]->
 safe_path (compute k(pair_op op(nat_word x)(nat_word y)))(ready k[nat_word(calculate op x y)]).
Proof. unfold nat_word at 2 3;pose proof(call op k (numeral x)(numeral y)) as P;now rewrite !numeral_value in P. Qed.
Lemma duplicate_word k xs:reply_shape k [stream xs;stream xs]->safe_path(compute k(duplicate(stream xs)))(ready k[stream xs;stream xs]).
Proof. intros S;destruct(NetPropagate.joined_copy _ (proj1(stream_size xs)))as [d [v [T _]]];eapply job_return;eassumption. Qed.
Lemma trimmed k xs:reply_shape k [nat_word(number xs)]->safe_path(compute k(cell_operation Normalize(stream xs)))(ready k[nat_word(number xs)]).
Proof. intro S;destruct(trim_trace xs)as [d [v [T _]]];rewrite canonical_numeral in T;eapply job_return;eassumption. Qed.
Ltac local_step:=apply one_step;first [reflexivity|exact I|apply word_head].
Lemma expanding n:forall t,safe_path(RAMScalarKernel.expand(nat_word n)t)(out(marks n t)).
Proof.
 induction n as [|n IH];intros;[local_step|].
 eapply then_go with(t:=compute(expanded t)(pair_op Minus(nat_word(S n))one)).
 { apply one_step;[apply word_head|reflexivity|];unfold nat_word;destruct(numeral(S n))eqn:E;[exfalso;exact(RAMScalarCosts.positive_bits n E)|reflexivity]. }
 pose proof(numeric Minus (expanded t) (S n) 1 I) as C;cbn [ready calculate] in C;replace(S n-1)with n in C by lia.
 eapply then_go;[exact C|];specialize(IH(NetWords.Bit false t));rewrite RAMScalarCosts.unary_push in IH;exact IH.
Qed.
Lemma counting xs:forall n,safe_path(count_bits(stream xs)(nat_word n))(out(nat_word(n+length xs))).
Proof.
 induction xs as [|b xs IH];intros n;cbn [length];[rewrite Nat.add_0_r;local_step|].
 eapply then_go;[local_step|];pose proof(numeric Plus(counted(stream xs))n 1 I)as C;eapply then_go;[exact C|].
 specialize(IH(n+1));replace(n+1+length xs)with(n+S(length xs))in IH by lia;exact IH.
Qed.
Lemma release bs s stack:s=Nat.sqrt(number bs/4)->
 safe_path(RAMScalarKernel.up(nat_word s)(stream bs::stack))(RAMScalarKernel.up(nat_word(Nat.sqrt(number bs)))stack).
Proof.
 intro H;eapply then_go;[local_step|].
 eapply then_go;[exact(duplicate_word(copy_candidate(stream bs)stack)(numeral s) I)|].
 eapply then_go;[exact(duplicate_word(multiply_candidate(nat_word s)(stream bs)stack)(true::numeral s) I)|].
 pose proof(call Times(compare_candidate(nat_word s)(stream bs)stack)(true::numeral s)(true::numeral s) I)as M;
 rewrite bit_numeric in M;change (calculate Times (Nat.b2n true+2*s)(Nat.b2n true+2*s)) with (odd s*odd s) in M.
 eapply then_go;[exact M|].
 pose proof(call Smaller(choose_digit(nat_word s)stack)bs(numeral(odd s*odd s))(boo _))as E;
 rewrite numeral_value in E;cbn [ready calculate] in E;rewrite digit_numeric in E.
 eapply then_go;[exact E|];pose proof(trimmed(normalized stack)(low(number bs)s::numeral s)I)as T;rewrite bit_numeric,(digit_root _ _ H) in T;exact T.
Qed.
Lemma root_compute bs:forall stack,safe_path(RAMScalarKernel.down(stream bs)stack)(RAMScalarKernel.up(nat_word(Nat.sqrt(number bs)))stack).
Proof.
 induction bs as [bs IH] using (well_founded_induction_type(well_founded_ltof _ (@length bool)));intros st;destruct bs as [|x xs];[local_step|].
 set (bs:=x::xs);set (sub:=tl(tl bs));assert (Short:length sub<length bs) by(unfold sub,bs;destruct xs;cbn;lia).
 eapply then_go;[local_step|];pose proof(duplicate_word(split_root st)bs(word_low bs))as C;cbn [ready] in C;rewrite !stream_tail in C.
 eapply then_go;[exact C|];eapply then_go;[exact(IH sub Short (stream bs::st))|apply release;unfold sub;now rewrite quarter_value].
Qed.
Theorem canonical op a b:safe_path(boot op(operand op a b))(out(RAMScalarCorrect.output op a b)).
Proof.
 destruct op.
 - pose proof(numeric Plus result a 1 I)as P;cbn [ready calculate] in P;rewrite Nat.add_1_r in P;exact P.
 - exact(numeric Plus result a b I).
 - exact(numeric Minus result a b I).
 - exact(numeric Times result a b I).
 - pose proof(trimmed result(tl(numeral a)) I)as P;rewrite half_value,numeral_value in P;
   change(safe_path(compute result(cell_operation Normalize(tail(stream(numeral a)))))(out(nat_word(a/2))));now rewrite stream_tail.
 - pose proof(root_compute(numeral a)[])as P;rewrite numeral_value in P;eapply then_go;[exact P|local_step].
 - destruct a as [|a];[apply stay|];pose proof(counting(numeral(S a))0)as C;cbn [Nat.add] in C.
   pose proof(clock_length(S a))as L;change(length(numeral(S a))=PRAMScan.scan_depth(S a))in L;rewrite L in C.
   unfold boot,operand,nat_word;destruct(numeral(S a))eqn:E;[exfalso;exact(RAMScalarCosts.positive_bits a E)|exact C].
 - pose proof(expanding a one)as P;rewrite power_marks in P;exact P.
 - pose proof(expanding a Nil)as P;rewrite unary_marks in P;exact P.
Qed.
Theorem physical op a b:exists d v,execution(boot op(operand op a b))d v(out(RAMScalarCorrect.output op a b))
 /\d<=3*price op a b /\v<=3*price op a b.
Proof.
 destruct(computed op a b)as [t [w [P [T W]]]];destruct(realizes _ _ (canonical op a b) _ _ P)as [d [v [Go [D V]]]];
 exists d,v;split;[exact Go|lia].
Qed.
