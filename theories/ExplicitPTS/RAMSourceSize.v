From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetBatch NetBounds NetPrecision NetStore NetFrameWidth
 NetVector NetKernelBudget NetScheduleBound NetAdditive PRAMProgram PRAMState PRAMSourceTape.
Import ListNotations.

Lemma port_size n:copyable (port_node n) /\ agents (port_node n)=S n.
Proof. induction n as [|n [C S]];cbn [port_node agents];split;auto using dw, dn. Qed.
Lemma number_size n b:n<2^b->copyable (nat_word n) /\agents (nat_word n)<=S b.
Proof.
 intros L;destruct (stream_size (numeral n)) as [C S];unfold nat_word;split;auto.
 rewrite S;apply le_n_S,numeral_bits,L.
Qed.
Lemma expr_shape e:copyable (expr_node e).
Proof.
 induction e as [x| |r|e IH|s e IH|op a A b B|c C a A b B];
 cbn [expr_node tagged chain];repeat first [apply dc|apply dn|apply (proj1 (port_size _))|apply (proj1 (stream_size _))|assumption].
Qed.
Lemma prog_shape p:copyable (program_node p).
Proof.
 induction p;cbn [program_node tagged chain];repeat first [apply dc|apply dn|apply (proj1 (port_size _))|apply expr_shape|assumption].
Qed.
Lemma all_shape cs:copyable (commands cs).
Proof.
 induction cs;[apply dn|];change (copyable (Cell (command_node a) (commands cs)));apply dc;[|exact IHcs].
 unfold command_node;cbn [chain];repeat first [apply dc|apply dn|apply (proj1 (port_size _))|apply (proj1 (stream_size _))|apply prog_shape].
Qed.
Lemma expr_size e b:literals e<2^b->agents (expr_node e)<=(b+32)*expression_size e.
Proof.
 induction e as [n| |r|a A|s a A|op a A d D|t T a A d D];intros L;cbn [literals] in L.
 all: cbn [expr_node tagged chain agents expression_size];repeat rewrite (proj2 (port_size _)).
 - pose proof (proj2 (number_size n b L));lia.
 - lia.
 - destruct r;cbn [register];lia.
 - specialize (A L);nia.
 - specialize (A L);destruct s;cbn [side];nia.
 - specialize (A ltac:(lia));specialize (D ltac:(lia));destruct op;cbn [arithmetic_tag];nia.
 - specialize (T ltac:(lia));specialize (A ltac:(lia));specialize (D ltac:(lia));nia.
Qed.
Lemma prog_size p b:constants p<2^b->agents (program_node p)<=(b+32)*program_size p.
Proof.
 induction p as [a d|r e t IH|e t IH f IF];intros L;cbn [constants] in L;
   cbn [program_node tagged chain agents program_size];repeat rewrite (proj2 (port_size _)).
 - pose proof (expr_size a b ltac:(lia));pose proof (expr_size d b ltac:(lia));nia.
 - specialize (IH ltac:(lia));pose proof (expr_size e b ltac:(lia));destruct r;cbn [register];nia.
 - specialize (IH ltac:(lia));specialize (IF ltac:(lia));pose proof (expr_size e b ltac:(lia));nia.
Qed.
Lemma command_size c p b:ports_ok p c->width c<2^b->constants (lane_program c)<2^b->
 agents (command_node c)+1<=(p+b+32)*(program_size (lane_program c)+10).
Proof.
 intros [Banks Dest] W L;pose proof (Banks LeftBank) as Left;pose proof (Banks RightBank) as Right;cbn [src] in Left,Right.
 pose proof (prog_size (lane_program c) b L) as T;pose proof (proj2 (number_size (width c) b W)) as B.
 unfold command_node;cbn [chain agents];repeat rewrite (proj2 (port_size _));nia.
Qed.
Theorem source_geometry cs p b N:Forall (fits p N) cs->literal_bound cs b->N<2^b->
 let t:=commands cs in copyable t /\height t<=agents t /\agents t<=1+(p+b+32)*source_size cs.
Proof.
 intros F L N0 t;split;[apply all_shape|split;[apply height_size,all_shape|]].
 unfold t;revert L;induction F as [|c tl [Ports W] F IH];intros L;[cbn;lia|].
 inversion L as [|? ? C Rest];subst;specialize (IH Rest);pose proof (command_size c p b Ports ltac:(lia) C).
 change (S(agents (command_node c)+agents (commands tl))<=1+(p+b+32)*(program_size(lane_program c)+10+source_size tl));nia.
Qed.
