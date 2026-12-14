(** The completed source cap packet and a six-rule constructor may have
    opened their tag rows independently. Functionality at the same physical
    proof code identifies both wires, including the label tree. *)
From ManuscriptSourceSix Require Import TypingGoal TaggerFunction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticDecoration Require Import TagPackets Storage SubjectTags.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Theorem at_wires G e V H L K n D E c x h y j p T g
 (model:derives G(SubjectTags.model(ceiling(e 0))(e 2)))
 (old:derives G(SourceCapPacket.joined e n c x h))
 (new:derives G(And(TagPackets.ready_formula(e 0)(e 2)c y j)(CertificateLabels.paired L K V H n D E p y j T g))):
 derives G(PhysicalConversion.point e n c x h V H L K D E p T g).
Proof.
 pose(ready:=and_left _ _ _(and_left _ _ _(and_left _ _ _ old))).
 pose(tag:=and_left _ _ _(and_left _ _ _ new)).
 pose(eq:=TaggerFunction.unique _ _ _ _ _ _ _ _ model tag ready).
 pose(subject:=and_left _ _ _ eq). pose(marks:=and_right _ _ _ eq).
 pose(pair:=and_right _ _ _ new).
 apply and_intro;[exact old|apply and_intro].
 - eapply(ArithmeticFactTransport.transport G H (Succ V) Rule [n;D;E;p;y;T;g] [n;D;E;p;x;T;g]);
   [repeat split;first[exact subject|apply eq_reflexivity|exact tt]|exact(and_left _ _ _ pair)].
 - eapply(ArithmeticFactTransport.transport G K (Succ L) Tree [p;j] [p;h]);
   [repeat split;first[exact marks|apply eq_reflexivity|exact tt]|exact(and_right _ _ _ pair)].
Qed.

Theorem from_packet G e V H L K n D E c y j p T g
 (model:derives G(SubjectTags.model(ceiling(e 0))(e 2)))
 (cap:derives G(SourceCapPacket.packet e n c))
 (new:derives G(And(TagPackets.ready_formula(e 0)(e 2)c y j)(CertificateLabels.paired L K V H n D E p y j T g))):
 derives G(TypingGoal.payload e V H L K n D E c T g).
Proof.
 eapply SourceCapPacket.open_packet;[exact cap|].
 intros J f moved x h joined;rewrite TypingGoal.payload_ren.
 pose proof(moved _ model)as tags;rewrite TaggerSplit.model_ren,ceiling_ren in tags.
 pose proof(moved _ (and_left _ _ _ new))as ready;rewrite TagPackets.formula_ren in ready.
 pose proof(moved _ (and_right _ _ _ new))as cert;rewrite SignedGraft.pair_ren in cert.
 eapply TypingGoal.pack;eapply at_wires;[exact tags|exact joined|exact(and_intro _ _ _ ready cert)].
Qed.
Print Assumptions at_wires.
Print Assumptions from_packet.
