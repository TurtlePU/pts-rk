(** Open dependent substitution from two source judgments and three cuts.
    Both label rows use the very keys of their corresponding typing proofs. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWalk Require WalkGoal.
From ManuscriptOperandWeakening Require Result.
From ManuscriptCompactHit Require Prepared.
From ManuscriptDeletionAllocation Require Tables.
From ManuscriptReachSetup Require Models Standalone Endpoint.
From ManuscriptReachRoot Require Layout Entry.
From ManuscriptReachDeletion Require Contract.
From ManuscriptReachPacket Require Packet.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition body_fields (a:env) i:=nth i [Succ(a 0);TypingProgram.extend(a 1)(a 3);
 TypingProgram.extend(a 2)(a 4);a 5;a 6;a 7;a 8;a 9] Zero.
Definition operand_fields (a:env) i:=nth i [a 0;a 1;a 2;a 10;a 11;a 12;a 3;a 4] Zero.
Definition old_body V H L K a:=Models.row V H L K(body_fields a).
Definition old_operand V H L K a:=Models.row V H L K(operand_fields a).
Definition cut W R u t out:=fact R(Succ W)Substitute[Zero;u;t;out].
Definition old_cuts W R(a:env):=And(cut W R(a 11)(a 6)(a 13))
 (And(cut W R(a 12)(a 7)(a 14))(cut W R(a 11)(a 8)(a 15))).
Lemma old_body_sub V H L K a s:subst_formula s(old_body V H L K a)=
 old_body(subst_term s V)(subst_term s H)(subst_term s L)(subst_term s K)(mapped(subst_term s)a).
Proof. unfold old_body,Models.row,body_fields;cbn [nth];rewrite WalkGoal.pair_sub;
 unfold TypingProgram.extend;rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma old_operand_sub V H L K a s:subst_formula s(old_operand V H L K a)=
 old_operand(subst_term s V)(subst_term s H)(subst_term s L)(subst_term s K)(mapped(subst_term s)a).
Proof. apply WalkGoal.pair_sub. Qed.
Lemma old_cuts_sub W R a s:subst_formula s(old_cuts W R a)=old_cuts(subst_term s W)(subst_term s R)(mapped(subst_term s)a).
Proof. unfold old_cuts,cut;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma old_body_ren V H L K a f:rename_formula f(old_body V H L K a)=
 old_body(rn f V)(rn f H)(rn f L)(rn f K)(act f a).
Proof. unfold old_body,Models.row,body_fields;cbn [nth];rewrite Result.pair_ren;
 unfold TypingProgram.extend;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma old_operand_ren V H L K a f:rename_formula f(old_operand V H L K a)=
 old_operand(rn f V)(rn f H)(rn f L)(rn f K)(act f a).
Proof. apply Result.pair_ren. Qed.
Lemma old_cuts_ren W R a f:rename_formula f(old_cuts W R a)=old_cuts(rn f W)(rn f R)(act f a).
Proof. unfold old_cuts,cut;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.

(** Keep both copies of each supplied cut. Contraction reads the source
    copy and the exported computation records the receiving copy. *)
Lemma with_contract G W R V H L K a Z
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (lab:derives G(CertificateLabels.model L K))(body:derives G(old_body V H L K a))
 (operand:derives G(old_operand V H L K a))(cuts:derives G(old_cuts W R a))
 (use:forall J f,ManuscriptArithmeticTyping.TypingViews.moves G J f->forall p,
 p 30=Standalone.middle(rn f(Standalone.base W V L))->Standalone.destination p->
 Prepared.bank J p(Tables.bill(p 30))->Models.receiver J p->derives J(Contract.written p(act f a))->
 derives J(Layout.cuts p(act f a))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Standalone.allocate G W R V H L K(body_fields a)(operand_fields a)Z raw six lab body operand).
 intros J f m p mid paid dest bank src dst transfer body0 operand0 operand1.
 pose proof(m _ cuts)as moved;rewrite old_cuts_ren in moved.
 pose(subject:=transfer _ _(and_left _ _ _ moved)).
 pose(marks:=transfer _ _(and_left _ _ _(and_right _ _ _ moved))).
 pose(family:=transfer _ _(and_right _ _ _(and_right _ _ _ moved))).
 apply(use J f m p mid dest bank dst).
 - apply(Contract.from_rows J p _ (act f a)bank(Endpoint.geometry _ _ _ paid)).
   + rewrite(Standalone.credit_width _ dest);apply reflexive.
   + unfold Prepared.judgment,mapped,body_fields in body0;cbn [nth] in body0.
     unfold TypingProgram.extend in body0;rewrite !ArithmeticBinaryConstructors.binary_rename in body0;exact body0.
   + exact(and_left _ _ _ operand0).
   + exact operand1.
   + exact(fst subject).
   + exact(fst marks).
   + exact(fst family).
 - exact(and_intro _ _ _ (snd subject)(and_intro _ _ _ (snd marks)(snd family))).
Qed.
Print Assumptions with_contract.

Theorem from_cuts G W R V H L K a
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (lab:derives G(CertificateLabels.model L K))(body:derives G(old_body V H L K a))
 (operand:derives G(old_operand V H L K a))(cuts:derives G(old_cuts W R a)):
 derives G(Packet.result(Standalone.middle(Standalone.base W V L))a).
Proof.
 eapply(with_contract G W R V H L K a _ raw six lab body operand cuts).
 intros J f m p mid dest bank dst written received.
 rewrite Packet.result_ren. unfold Standalone.middle;rewrite ArithmeticTermTowerBounds.iterate_rename.
 change(derives J(Packet.result(Standalone.middle(rn f(Standalone.base W V L)))(act f a))).
 rewrite <-mid. apply(Packet.put J(p 30)p(act f a)bank eq_refl dest dst written).
 - exact(and_left _ _ _ received).
 - exact(and_left _ _ _(and_right _ _ _ received)).
 - exact(and_right _ _ _(and_right _ _ _ received)).
Qed.
Print Assumptions from_cuts.
