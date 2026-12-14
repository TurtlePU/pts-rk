From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetALU NetBatch NetNumerals NetVector
 PRAMScan PRAMSourceTape PRAMGeneratorMachine PRAMScriptCost PRAMStencilScript RAMScalarKernel RAMScalarCorrect RAMSourceSize.
Import ListNotations.

Definition budget x:=2000*(x+15)^4.
Lemma nat_size x:agents(nat_word x)=S(length(numeral x)).
Proof. apply (proj2(stream_size _)). Qed.
Lemma power_size x:agents(nat_word(2^x))=S(S x).
Proof. induction x;[reflexivity|unfold nat_word in *;rewrite <-shifted_power;cbn [stream agents];now rewrite IHx]. Qed.
Lemma operand_size op a b:(b=0 \/ In op [add;subtract;multiply])->
 RAMScalarCorrect.width op a b<=agents(operand op a b)+agents(RAMScalarCorrect.output op a b)+15.
Proof.
 intros D;destruct op;cbn [In] in D;try (destruct D as [->|D];[|intuition discriminate]).
 all:cbn [RAMScalarCorrect.width operand RAMScalarCorrect.output value agents];rewrite ?power_size,?nat_size,?(proj2(port_size _));unfold RAMScalarCorrect.width;change (length(numeral 0)) with 0;lia.
Qed.
Lemma covers width size d v:width<=size+15->d<=1000*width^4->v<=1000*width^4->2+Nat.max d v<=budget size.
Proof. intros W D V;unfold budget;apply (Nat.pow_le_mono_l _ _ 4) in W;pose proof(Nat.pow_nonzero (size+15) 4 ltac:(lia));lia. Qed.
Local Opaque Nat.mul Nat.add Nat.pow agents RAMScalarCorrect.width budget.
Lemma priced op a b:(b=0 \/ In op [add;subtract;multiply])->
 @executes RAMScalarKernel.machine (external op) (operand op a b) (RAMScalarCorrect.output op a b)
 (budget (agents(operand op a b)+agents(RAMScalarCorrect.output op a b))).
Proof.
 intro Input;destruct(RAMScalarCorrect.run op a b) as [d [v [Go [D V]]]].
 unfold RAMScalarCorrect.price in D,V.
 eapply weaken with(k:=2+Nat.max d v).
 - exact(operation _ _ _ _ _ Go).
 - exact(covers (RAMScalarCorrect.width op a b) (agents(operand op a b)+agents(RAMScalarCorrect.output op a b)) d v (operand_size op a b Input) D V).
Qed.
Theorem available:PRAMStencilScript.available RAMScalarKernel.machine budget.
Proof.
 intros op x y I;destruct I as [op n Ops|op n m Ops|n].
 - destruct op;cbn [In] in Ops;try (intuition discriminate);exact(priced _ n 0 (or_introl eq_refl)).
 - destruct op;cbn [In] in Ops;try (intuition discriminate);exact(priced _ n m (or_intror Ops)).
 - exact(priced to_unary n 0 (or_introl eq_refl)).
Qed.
