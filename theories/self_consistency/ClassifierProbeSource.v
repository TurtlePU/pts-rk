(** Start with the classifier and the very argument certificates consumed by
    the original trace. A later closure recovers its small immutable packet
    under a genuinely typed substitution, independently of trace length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import AbstractRewriting Syntax Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import ClassifierProbeMachine ClassifierProbeReplay ClassifierProbeTyping
 ClassifierProbeTypedReplay ClassifierProbeProvenance NativeProofCodes CertificateAdequacy CertificatePackets
 CertificateScopedFocus CertificateTermFocus CertificateMass CertificateStructureMass CertificateStructureRanks
 CertificateRankBounds CertificateHereditaryCache CertificateSpanBudget CertificateSpanPackets CertificateClassifierErasure
 OpenClassifierReductOrigins OriginalClassifierExposureInitialization AlternatingClassifierExposure PositiveNormalizationEvaluation.
Module ClassifierProbeSource.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
 CertificateScopedFocus.CertificateScopedFocus CertificateTermFocus.CertificateTermFocus
 ClassifierProbeMachine.ClassifierProbeMachine ClassifierProbeReplay.ClassifierProbeReplay
 ClassifierProbeTyping.ClassifierProbeTyping ClassifierProbeProvenance.ClassifierProbeProvenance
 CertificateMass.CertificateMass CertificateStructureMass.CertificateStructureMass
 CertificateStructureRanks.CertificateStructureRanks CertificateRankBounds.CertificateRankBounds
 CertificateHereditaryCache.CertificateHereditaryCache CertificateSpanBudget.CertificateSpanBudget
 CertificateSpanPackets.CertificateSpanPackets OriginalClassifierExposureInitialization.OriginalClassifierExposureInitialization.
Local Abbreviation event:=ClassifierProbeTypedReplay.event.
Definition data {n} (D:Ctx nat n) J M (p:Certificate n):=
 check D p=true /\ cached p /\ supported p M /\ transport_rank p<=J /\ structure_mass p<=M.
Lemma arguments_of n (D:Ctx nat n) J M f C g T k:
 AlternatingClassifierExposure.trace D J M f C g T k->
 exists ps:list (Certificate n),Forall (data D J M) ps /\
   RTC (event D) (C,map subject ps) (T,nil) /\ apps f (map subject ps)=g.
Proof.
 intro H;induction H as [f C|f C D0 g T k w EW L [ps [U [P S]]]|f A B u g T k U CU BU JU MU L [ps [V [P S]]]].
 - exists nil;repeat split;constructor.
 - exists ps;split;[assumption|split;[|assumption]];eapply rtc_step with (y:=(D0,map subject ps));[left;split;[eapply PositiveNormalizationEvaluation.witness_target_head_step;exact EW|reflexivity]|exact P].
 - exists (raw U::ps);destruct (raw_checked U) as [K [Y Z]];split;[constructor;[unfold data;repeat apply conj;assumption|assumption]|].
   cbn [map];rewrite Y;split;[|exact S];eapply rtc_step with (y:=(subst B u,map subject ps));[right;exists A,B,u;repeat apply conj;try reflexivity|exact P].
   pose proof (CertificateAdequacy.certificate_sound _ _ K) as TY;rewrite Y,Z in TY;exact TY.
Qed.
Definition close {n} (D:Ctx nat n) (t:Term nat n):=pack D t (@free n).
Lemma read_close n (D:Ctx nat n) t:read (close D t)=t.
Proof. apply replace_var. Qed.
Lemma close_env n (D:Ctx nat n) t:environments D (close D t).
Proof. split;[intro i;cbn [read];rewrite replace_var;constructor|exact (fun _=>I)]. Qed.
Definition forest {n} (D:Ctx nat n) p ps:=Place D p::map (Place D) ps.
Definition start {n} (D:Ctx nat n) p ps:=State (close D (subject p)) nil (map (fun q=>close D (subject q)) ps).
Lemma start_view n (D:Ctx nat n) p ps:view (start D p ps)=(subject p,map subject ps).
Proof. unfold view,display,arguments,start;cbn [focus pending probes apps map];rewrite read_close,map_map;f_equal;apply map_ext;intro;apply read_close. Qed.
Lemma root_in n (D:Ctx nat n) (p:Certificate n) F:In (Place D p) F->ClassifierProbeMachine.valid (occurs F) (close D (subject p)).
Proof. intro HD;split;[exists (Place D p),nil;auto|exact (fun _=>I)]. Qed.
Lemma start_roots n (D:Ctx nat n) p ps:roots (occurs (forest D p ps)) (start D p ps).
Proof.
 split;[apply root_in;left;reflexivity|split;[constructor|]].
 apply Forall_map,Forall_forall;intros x E;apply root_in;right;apply in_map;exact E.
Qed.
Lemma start_env n (D:Ctx nat n) p ps:all_env D (start D p ps).
Proof. split;[apply close_env|split;[constructor|apply Forall_map,Forall_forall;intros;apply close_env]]. Qed.
Lemma ready n (D:Ctx nat n) H J M X p ps:environment_bounds D H J M->context_mass D<=X->context_rank D<=J->
 M<=X->Forall (data D J X) (p::ps)->holds (forest D p ps) J (X+X).
Proof.
 intros Env CD RD MX A;unfold holds;replace (forest D p ps) with (map (Place D) (p::ps)) by reflexivity;apply Forall_map.
 eapply Forall_impl;[|exact A];intros z [K [C [B [R S]]]];cbn [place_checked OpenClassifierReductOrigins.cached_place place_mass place_bounds].
 repeat apply conj;try assumption;try lia;[eapply supported_mono;[exact B|lia]|].
 exists H;destruct Env as [W V G Bound];constructor;try assumption;intro i;specialize (Bound i);lia.
Qed.
Lemma lift_data n (D:Ctx nat n) J M X p:M<=X->data D J M p->data D J X p.
Proof. intros L [K [C [B [R S]]]];repeat apply conj;try assumption;try lia;eapply supported_mono;eassumption. Qed.
Lemma raw_path n (D:Ctx nat n) (s v:state n):RTC (legal D) s v->trace s v.
Proof. induction 1;[constructor|eapply rtc_step;[eapply genuine;eassumption|assumption]]. Qed.
Theorem packet n (D:Ctx nat n) H J M f C g T k X:
 AlternatingClassifierExposure.trace D J M f C g T k->environment_bounds D H J M->
 context_rank D<=J->context_mass D<=X->M<=X->AlternatingClassifierExposure.carries D H J f C X->
 exists pc ps v,subject pc=C /\ apps f (map subject ps)=g /\ view v=(T,nil) /\ stable (focus v) /\
 RTC (legal D) (start D pc ps) v /\
 (forall m (G:Ctx nat m) t e,focus v=pack G t e->
  TypedSub G D (fun i=>read (e i)) /\ exists root path cert,
   In root (forest D pc ps) /\ fst (locate path root)=Some (Place G cert) /\ subject cert=t /\
   OpenClassifierReductOrigins.observation G cert J (X+X)).
Proof.
 intros P Env RD CD MX [r [F [PC [_ [_ [CC [_ [BC [_ [RC [_ MC]]]]]]]]]]].
 destruct (arguments_of _ _ _ _ _ _ _ _ _ P) as [ps [A [E AP]]].
 destruct (raw_checked PC) as [KC [SC TC]];set (p:=raw PC) in *.
 assert (H0:holds (forest D p ps) J (X+X)).
 { eapply ready;[exact Env|exact CD|exact RD|exact MX|constructor;[unfold data;repeat apply conj;assumption|]].
   eapply Forall_impl;[|exact A];intros z DZ; exact (lift_data _ D J M X z MX DZ). }
 destruct (ClassifierProbeTypedReplay.replay _ D _ _ E (start D p ps) ltac:(rewrite start_view,SC;reflexivity)) as [u [PU VU]].
 destruct (ClassifierProbeTypedReplay.expose_legal _ D u) as [v [UV [VS ST]]].
 assert (RV:RTC (legal D) (start D p ps) v) by (eapply rtc_trans;eassumption).
 pose proof (retained _ _ _ _ (raw_path _ D _ _ RV) (start_roots _ D p ps)) as At.
 destruct (well_formed _ _ _ _ Env) as [DW].
 assert (TY:typable D (display (start D p ps))) by (exists (type p);unfold display,start;cbn [focus pending map apps];rewrite read_close;apply CertificateAdequacy.certificate_sound;exact KC).
 destruct (typed_trace _ D _ _ DW RV (start_env _ D p ps) TY) as [[VE _] _].
 exists p,ps,v;split;[exact SC|];split;[exact AP|];split;[rewrite <-VS;exact VU|];split;[exact ST|];split;[exact RV|].
 intros m G t e K;destruct At as [AO _];rewrite K in AO,VE;split;[exact (proj1 VE)|].
 destruct (origin_packet _ _ _ _ _ _ H0 (proj1 AO)) as [x [l [c [I0 [L [S0 [_ Obs]]]]]]];exists x,l,c;auto.
Qed.
End ClassifierProbeSource.
Print Assumptions ClassifierProbeSource.packet.
