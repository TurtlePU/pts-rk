From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVerifier NetSupervisor RAMIntegratedVerifier PRAMIntegratedSerial.
Import ListNotations.

(** During the length-discovery pass the suffix is either the principal
    wire or the first return register. Fetching a mark from a separate
    counter leaves this suffix in place. *)
Fixpoint bits_left x:=match x with NetWords.Bit _ t=>S(bits_left t)|_=>0 end.
Definition unseen p:=match p with
 |Go Boundary x _|Go ReadExtra x _|Go ReadWidth x _=>bits_left x
 |Go Remaining _ regs|Go Grow _ regs|Go Extra _ regs|Go Width _ regs=>bits_left(hd Nil regs)
 |_=>0 end.
Lemma input_size bs:bits_left(stream bs)=length bs. Proof. induction bs;cbn;congruence. Qed.

Lemma arity_eq {A}(xs:list A)n:(length xs=?n)=true->length xs=n.
Proof. apply Nat.eqb_eq. Qed.
Lemma bit_step c p q:NetBits.fire c p=Some q->unseen p<=S(unseen q).
Proof.
 destruct p as [s t regs| |p];[|discriminate|cbn;lia].
 cbn [NetBits.fire];destruct(NetWords.inspect t)as [[h ch]|]eqn:H;[|discriminate];
 destruct(length regs=?argc s)eqn:Ar;[|discriminate];apply arity_eq in Ar.
 destruct s;cbn [argc] in Ar.
 all: repeat match goal with A:length ?xs=S ?n|-_=>destruct xs as [|? xs];[discriminate|injection A as A] end.
 all: match goal with A:length ?xs=0|-_=>apply length_zero_iff_nil in A;subst xs end.
 all: destruct t;cbn [NetWords.inspect] in H;try discriminate;inversion H;subst;clear H.
 all: try match goal with b:bool |- _=>destruct b end.
 all: cbn [NetBits.rule] in *;try discriminate;intro E;inversion E;subst;cbn [unseen bits_left hd plug_conf map plug nth app];lia.
Qed.
Definition remaining s:=match s with host(outer(FromBits p))=>unseen p|_=>0 end.
Lemma routing_head a m c s t:NetSupervisor.arrival a m c s=Some t->remaining(host s)=0.
Proof.
 destruct s as [p| | | ];try reflexivity;destruct p as [p|p| | | | | | | ];try reflexivity;
 destruct p as [| |[|]];try discriminate;reflexivity.
Qed.
Lemma exposed a m c s w t:RAMIntegratedVerifier.moves a m c s w t->remaining s<=S(remaining t).
Proof.
 intros M;destruct M as [s t R|s t R|s t R|k p q w L Sh Sub T|k raw p q w M|k raw x t R|raw k s|raw p I G].
 1:rewrite(routing_head _ _ _ _ _ R);lia.
 1:cbn;lia.
 1:apply(bit_step _ _ _ R).
 all:cbn;lia.
Qed.
Lemma prefix a m c s d v t:RAMIntegratedVerifier.path a m c s d v t->remaining s<=d+remaining t.
Proof. induction 1;[lia|pose proof(exposed _ _ _ _ _ _ H);lia]. Qed.
Theorem serial_rounds a m c input d v y:
 RAMIntegratedVerifier.path a m c(outer_state(PRAMSerialVerifier.bits_start c input))d v(outer_state(Halt y))->
 length input<=d.
Proof. intros Go;pose proof(prefix _ _ _ _ _ _ _ Go)as B;change(bits_left(stream input)<=d+0)in B;rewrite input_size in B;lia. Qed.
