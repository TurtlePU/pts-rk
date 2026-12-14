(** Accept the operator and operand in independently allocated post-child
    banks, and the two decoded grades in the original application checker.
    The public continuation gets the final bank and the bounded packet. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds
 ArithmeticBinaryConstructors ArithmeticModelCarrier.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveDescent Require HeadGrade.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptHitGeneration Require Principal.
From ManuscriptHitSite Require Site.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedGeneration Require Import Source.
From ManuscriptPricedGeneration Require State.
From ManuscriptPricedOneConversion Require GenerationExact Pinned.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation l:=and_left.
Local Abbreviation r:=and_right.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma joined G e a fn arg W R h b P H K U O S N A0 ca cb A term0 B k ep
 (raw:derives G(model W R(Succ W)))(op:derives G(operator e a fn))(val:derives G(operand e a arg))
 (dn:derives G(fact R(Succ W)Natural[a 4;a 8]))(cn:derives G(fact R(Succ W)Natural[a 5;a 9]))
 (opfit:le G(a 10)(Q h))(argfit:le G(a 11)(Q h))(caller:le G(State.full a)(Q h))
 (key:derives G(GenerationExact.shape a A0 ca cb A term0 B k ep))
 (bank0:Receiver.worlds G b P H K)(fw:le G(size fn)b)(aw:le G(size arg)b)(rw:le G W b)
 (dst:Receiver.worlds G U O S N)(fee:le G(State.width(bank e b P H K)h)U):
 derives G(Pinned.packet e a U S N h(State.bill h)B k).
Proof.
 pose(orig:=Models.raw bank0).
 pose(natcopy:=fun xs=>ArithmeticModelCarrier.original_fact G W b R P Natural xs rw raw orig).
 exact(GenerationExact.from_models G(bank e b P H K)a h U O S N A0 ca cb A term0 B k ep orig(and_intro _ _ _ (Models.six bank0)(Models.labels bank0))
 (child _ _ _ _ _ _ _ _ _ _ _ _ _ _ op bank0 fw)(child _ _ _ _ _ _ _ _ _ _ _ _ _ _ val bank0 aw)
 (natcopy _ dn)(natcopy _ cn)opfit argfit caller dst fee key).
Qed.

Lemma at_children G e a fn arg W R h U P H K A0 ca cb A term0 B k ep
 (raw:derives G(model W R(Succ W)))(op:derives G(operator e a fn))(val:derives G(operand e a arg))
 (dn:derives G(fact R(Succ W)Natural[a 4;a 8]))(cn:derives G(fact R(Succ W)Natural[a 5;a 9]))
 (opfit:le G(a 10)(Q h))(argfit:le G(a 11)(Q h))(caller:le G(State.full a)(Q h))
 (key:derives G(GenerationExact.shape a A0 ca cb A term0 B k ep))
 (dst:Receiver.worlds G U P H K)(fee:le G(width e fn arg W h)U):
 derives G(Pinned.packet e a U H K h(State.bill h)B k).
Proof.
 pose(b:=common fn arg W).
 pose(left:=ArithmeticAdditionCancellation.extend_right G(Add(size fn)(size arg))W).
 pose(fw:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G(size fn)(size arg))left).
 pose(aw:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G(size fn)(size arg))left).
 pose(rw:=ArithmeticDigitBounds.extend_left G(Add(size fn)(size arg))W).
 eapply(Receiver.allocate G b);intros J f m O S N ro rs rl tables.
 rewrite Pinned.packet_ren,State.bill_ren.
 pose proof(m _ raw)as old;rewrite model_rename in old.
 pose proof(m _ op)as head;rewrite operator_ren in head.
 pose proof(m _ val)as arg0;rewrite operand_ren in arg0.
 pose proof(m _ dn)as an;pose proof(m _ cn)as bn;rewrite fact_rename in an,bn.
 pose proof(m _ caller)as c;cbn [rename_formula]in c;unfold State.full in c;rewrite Body.prod_ren in c.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite width_ren in cap.
 pose proof(m _ key)as code;rewrite GenerationExact.shape_ren in code.
 exact(joined _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ old head arg0 an bn(m _ opfit)(m _ argfit)c code tables
 (m _ fw)(m _ aw)(m _ rw)(Models.move _ _ _ _ _ _ _ _ _ m dst)cap).
Qed.

Theorem from_children G e a fn arg W R h A0 ca cb A term0 B k ep Z
 (raw:derives G(model W R(Succ W)))(op:derives G(operator e a fn))(val:derives G(operand e a arg))
 (dn:derives G(fact R(Succ W)Natural[a 4;a 8]))(cn:derives G(fact R(Succ W)Natural[a 5;a 9]))
 (opfit:le G(a 10)(Q h))(argfit:le G(a 11)(Q h))(caller:le G(State.full a)(Q h))
 (key:derives G(GenerationExact.shape a A0 ca cb A term0 B k ep))
 (use:forall J f,moves G J f->forall P H K,
 let U:=width(act f e)(act f fn)(act f arg)(rn f W)(rn f h) in
 le J P(Supply.price U)->le J H(Supply.price U)->le J K(Supply.price U)->Receiver.worlds J U P H K->
 derives J(Pinned.packet(act f e)(act f a)U H K(rn f h)(State.bill(rn f h))(rn f B)(rn f k))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Receiver.allocate G(width e fn arg W h));intros J f m P H K rp hp kp dst.
 rewrite width_ren in rp,hp,kp,dst.
 apply(use J f m P H K rp hp kp dst).
 pose proof(m _ raw)as old;rewrite model_rename in old.
 pose proof(m _ op)as head;rewrite operator_ren in head.
 pose proof(m _ val)as arg0;rewrite operand_ren in arg0.
 pose proof(m _ dn)as an;pose proof(m _ cn)as bn;rewrite fact_rename in an,bn.
 pose proof(m _ caller)as c;cbn [rename_formula]in c;unfold State.full in c;rewrite Body.prod_ren in c.
 pose proof(m _ key)as code;rewrite GenerationExact.shape_ren in code.
 exact(at_children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ old head arg0 an bn(m _ opfit)(m _ argfit)c code dst(reflexive _ _)).
Qed.
Print Assumptions at_children.
Print Assumptions from_children.
