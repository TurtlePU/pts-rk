(** The stopped case defeats the selected interpretation of the original
    two-variable Hw hierarchy axiom, for any successor-closed alternative. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require ProofCode Theories.
From HierarchyTest Require Readback.
From Uniform Require Selector.
From UniformLogic Require Branch.
From RankCountermodel Require Import Split.
From RankCountermodel Require Certificate Cofinal Cutoff Geometry Failure Site Instance Eventual.
Import ListNotations FirstOrder FunctionalSyntax.

Lemma resident_of_admitted N b x h : Geometry.admitted N b x h -> Instance.resident N b x h.
Proof.
 intros adm m rho c u v cap value rank.
 apply Geometry.literal_admitted; now rewrite cap,value,rank.
Qed.

Lemma no_witness k :
 ~ sat (Cofinal.code k) origin Certificate.stopped.
Proof.
 set (N:=Cofinal.code k).
 intros [g [stop [b [tier law]]]].
 pose (rg := fin_match g origin).
 pose (rb := fin_match b rg).
 assert (edge : sat N rb (Selector.boundary (variable (fsucc fzero)))).
 { apply (proj2 (Cutoff.boundary k _ _)).
   exact (proj1 (Cutoff.boundary k rg (variable fzero)) stop). }
 pose proof (Cutoff.capacity k rb (variable (fsucc fzero)) (variable fzero) edge tier) as size.
 destruct (Site.at_split k) as [bad [empty [_ absent]]].
 refine (Instance.rejects N (Readback.rank N) (Site.sample k)
   (resident_of_admitted _ _ _ _ empty) (resident_of_admitted _ _ _ _ bad)
   _ _ rb (variable fzero) size law).
 - pose proof (Cofinal.rank_gap k); unfold N; lia.
 - intros m rho x h y t input height old. apply Failure.literal_member in old.
   rewrite input,height in old. exact (absent _ _ old).
Qed.

Theorem fails k : ~ sat (Cofinal.code k) origin Certificate.translated.
Proof. intros [stop _]; exact (no_witness k (stop (Cutoff.finite k))). Qed.

Theorem not_derivable : Eventual.dne -> ~ derives [] Certificate.translated.
Proof.
 intro classical. apply (Eventual.refute_closed _ classical).
 intro k; exists (Cofinal.code k); split; [exact (proj1 (Cofinal.past k)) | apply fails].
Qed.

Corollary stopped_obstruction (alternative : formula 0) : Eventual.dne ->
 ~ derives [] (Branch.choose Selector.finite_branch Certificate.stopped alternative).
Proof.
 intro classical; apply (Eventual.refute_closed _ classical).
 intro k; exists (Cofinal.code k); split; [exact (proj1 (Cofinal.past k)) |].
 intros [stop _]; exact (no_witness k (stop (Cutoff.finite k))).
Qed.

Theorem hierarchy_test : Eventual.dne ->
 Theories.check_proof Theories.TH Certificate.lines Certificate.claim = true /\
 ProofCode.check_code_for Theories.TH Certificate.claim
   (ProofCode.encode_packet_code (ProofCode.Packet Theories.TH Certificate.claim Certificate.lines)) = true /\
 ~ derives [] Certificate.translated.
Proof.
 intro classical; destruct Certificate.accepted as [lines packet].
 exact (conj lines (conj packet (not_derivable classical))).
Qed.

Print Assumptions fails.
Print Assumptions not_derivable.
Print Assumptions stopped_obstruction.
Print Assumptions hierarchy_test.
