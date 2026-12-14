(** Recover original (uninstantiated) typing and classifier certificates
    for the head entered after any sequence of genuine classifier exposures. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import AbstractRewriting Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateScopedFocus CertificateTermFocus
  OpenClassifierReductOrigins OriginalClassifierExposureInitialization ClassifierProbeMachine ClassifierProbeReplay.
Module ClassifierProbeProvenance.
Import NativeProofCodes.NativeProofCodes CertificateScopedFocus.CertificateScopedFocus
 CertificateTermFocus.CertificateTermFocus ClassifierProbeMachine.ClassifierProbeMachine
 ClassifierProbeReplay.ClassifierProbeReplay.
Derive NoConfusion for node.
Definition occurs (forest:list place) k (G:Ctx nat k) t :=
 exists p path,In p forest /\ walk path (subject_node p)=Some (Node G t).
Lemma next_path path:forall side x y z,walk path x=Some y->child_node side y=Some z->
 walk (path++List.cons side nil) x=Some z.
Proof. induction path;intros side x y z E C;cbn [List.app walk] in *.
 - injection E as ->;change (match child_node side y with Some v=>Some v|None=>None end=Some z);rewrite C;reflexivity.
 - destruct (child_node a x);[eapply IHpath;eassumption|discriminate].
Qed.
Lemma child F k (G:Ctx nat k) t m (D:Ctx nat m) v side:occurs F k G t->
 child_node side (Node G t)=Some (Node D v)->occurs F m D v.
Proof. intros [p [path [I W]]] C;exists p,(path++List.cons side nil);split;[exact I|eapply next_path;eassumption]. Qed.
Theorem retained F n (s t:state n):trace s t->roots (occurs F) s->roots (occurs F) t.
Proof. eapply entered;intros;first [eapply child with (side:=false);[eassumption|reflexivity]|eapply child with (side:=true);[eassumption|reflexivity]]. Qed.
Definition holds (forest:list place) (J X:nat):=Forall (fun p=>place_checked p /\
 OpenClassifierReductOrigins.cached_place p J /\ place_mass p<=X /\
 OriginalClassifierExposureInitialization.place_bounds p X J X) forest.
Lemma origin_packet F J X k (G:Ctx nat k) t (C:holds F J X) (O:occurs F k G t):
 exists root path p,In root F /\ fst (locate path root)=Some (Place G p) /\ subject p=t /\
 place_full_mass (Place G p)+length path<=place_full_mass root /\
 OpenClassifierReductOrigins.observation G p J X.
Proof.
 destruct O as [x [l [I W]]];unfold holds in C;rewrite Forall_forall in C;specialize (C x I) as [K [JC [X0 H]]].
 destruct (occurrence_covered _ _ _ K W) as [[d D p] [L [E V]]].
 cbn [subject_node] in E;dependent elimination E.
 exists x,l,p;repeat apply conj;try assumption;try reflexivity.
 - exact (locate_full_mass _ _ _ L).
 - exact (OpenClassifierReductOrigins.observation_at _ _ _ _ _ _ _ K JC X0 H L).
Qed.
Theorem exposed F J X n (s:state n) p :
 holds F J X->roots (occurs F) s->RTC observe (view s) p->
 exists t,view t=p /\ stable (focus t) /\ trace s t /\ roots (occurs F) t /\
 (forall k (G:Ctx nat k) v e,focus t=pack G v e->
   exists root path cert,In root F /\ fst (locate path root)=Some (Place G cert) /\ subject cert=v /\
   place_full_mass (Place G cert)+length path<=place_full_mass root /\
   OpenClassifierReductOrigins.observation G cert J X).
Proof.
 intros H O P;destruct (replay _ _ _ P _ eq_refl) as [v [R V]].
 destruct (expose _ v) as [w [W [VW S]]];assert (RW:trace s w) by (eapply rtc_trans;eassumption).
 pose proof (retained F _ _ _ RW O) as N;exists w;split;[rewrite <-VW;exact V|];split;[exact S|];split;[exact RW|];split;[exact N|].
 intros k G t e E;apply origin_packet;[exact H|];destruct N as [N _];rewrite E in N;exact (proj1 N).
Qed.
End ClassifierProbeProvenance.
Print Assumptions ClassifierProbeProvenance.exposed.
