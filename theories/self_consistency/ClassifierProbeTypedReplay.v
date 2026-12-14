(** Replay actual weak-target certificates interleaved with the original
    classifier worker's typed product eliminations. *)
From Stdlib Require Import Lists.List Arith.Wf_nat.
From PTSrk Require Import AbstractRewriting Syntax Context Typing Ranks.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import ClassifierProbeMachine ClassifierProbeReplay ClassifierProbeTyping
 AlternatingClassifierExposure NativeProofCodes CertificatePackets CertificateAdequacy PositiveNormalizationEvaluation.
Module ClassifierProbeTypedReplay.
Import ClassifierProbeMachine.ClassifierProbeMachine ClassifierProbeReplay.ClassifierProbeReplay
 ClassifierProbeTyping.ClassifierProbeTyping.
Definition event {n} (D:Ctx nat n) (p q:Term nat n*list (Term nat n)):Prop:=
 (RkEval.head_step (fst p)=Some (fst q) /\ snd p=snd q) \/
 exists A B x, fst p=Π A B /\ snd p=x::snd q /\ fst q=subst B x /\ @typ nat RankSorts n D x A.
Lemma expose_legal n (D:Ctx nat n) (s:state n):
 exists t,RTC (legal D) s t /\ view s=view t /\ stable (focus t).
Proof.
 remember (weight (focus s)) as w eqn:W;revert s W;induction w using lt_wf_ind;intros [c l q] W.
 assert (run:forall t,admin (State c l q) t->exists u,RTC (legal D) (State c l q) u /\ view (State c l q)=view u /\ stable (focus u)).
 { intros t E;destruct (H (weight (focus t)) ltac:(subst;exact (admin_decreases _ _ _ E)) t eq_refl) as [u [P [V U]]].
   exists u;split;[eapply rtc_step;[apply administrative;exact E|exact P]|];destruct E;exact (conj V U). }
 destruct c as [i|k G t e];[eexists;split;[constructor|split;[reflexivity|exact I]]|].
 destruct t;try (eexists;split;[constructor|split;[reflexivity|exact I]]);eapply run;constructor.
Qed.
Lemma genuine_beta n (D:Ctx nat n) (s t:state n) u:
 compute s t->RkEval.head_step (display s)=Some u->legal D s t.
Proof. destruct 1;[intros;apply beta|discriminate]. Qed.
Lemma genuine_projection n (D:Ctx nat n) (s t:state n) A B x q:
 compute s t->display s=Π A B->arguments s=x::q->@typ nat RankSorts n D x A->legal D s t.
Proof. destruct 1;intros Z L XX.
 - exfalso;eapply nonempty_product;exact Z.
 - cbn [display focus read replace pending apps map] in Z;injection Z as <- <-.
   cbn [arguments probes map] in L;injection L as <- <-;apply eliminate;exact XX.
Qed.
Theorem replay_one n (D:Ctx nat n) (s:state n) p:event D (view s) p->
 exists t,RTC (legal D) s t /\ view t=p.
Proof.
 destruct (expose_legal _ D s) as [v [P [V St]]];rewrite V;destruct p as [u q];unfold event,view;cbn [fst snd].
 intros [[E R]|[A [B [x [E [R [-> X]]]]]]].
 - destruct (stable_head _ v _ St E) as [t [C W]];exists t;split;[eapply rtc_trans;[exact P|apply rtc_in;eapply genuine_beta;eassumption]|rewrite R in W;exact W].
 - destruct (stable_product _ v _ _ _ _ St E R) as [t [C W]];exists t;split;[eapply rtc_trans;[exact P|apply rtc_in;eapply genuine_projection;eassumption]|exact W].
Qed.
Theorem replay n (D:Ctx nat n) p q (H:RTC (event D) p q):forall s,view s=p->exists t,RTC (legal D) s t /\ view t=q.
Proof. induction H as [p|p v q E P IH];intros s V;[exists s;split;[constructor|assumption]|].
 rewrite <-V in E;destruct (replay_one _ _ _ _ E) as [u [M U]],(IH u U) as [t [R T]].
 exists t;split;[eapply rtc_trans;eassumption|exact T]. Qed.
Theorem checked_inputs n (D:Ctx nat n) J M f C g T k:
 AlternatingClassifierExposure.trace D J M f C g T k->
 exists q,apps f q=g /\ RTC (event D) (C,q) (T,nil).
Proof.
 intro H;induction H as [f C|f C D0 g T k w EW L [q [S P]]|f A B u g T k U CU BU JU MU L [q [S P]]].
 - exists nil;split;constructor.
 - exists q;split;[exact S|];eapply rtc_step with (y:=(D0,q));[left;split;[eapply PositiveNormalizationEvaluation.witness_target_head_step;exact EW|reflexivity]|exact P].
 - exists (u::q);split;[exact S|];eapply rtc_step with (y:=(subst B u,q));[right;exists A,B,u;repeat apply conj;try reflexivity|exact P].
   destruct (CertificatePackets.raw_checked U) as [K [Y Z]].
   pose proof (CertificateAdequacy.certificate_sound _ _ K) as TY;rewrite Y,Z in TY;exact TY.
Qed.
End ClassifierProbeTypedReplay.
Print Assumptions ClassifierProbeTypedReplay.replay.
Print Assumptions ClassifierProbeTypedReplay.checked_inputs.
