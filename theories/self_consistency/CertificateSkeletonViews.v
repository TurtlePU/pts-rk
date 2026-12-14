(** Executable views used by skeleton transport. The actual cached classifier
    is a stored premise; conversion peeling need not construct its old span.
    Checked packet views expose exact raw constructor equations. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificatePackets CertificateEqualityOperations CertificateInversion
  CertificateHereditaryCache CertificateTypingSkeleton CertificateClassifierErasure.

Module CertificateSkeletonViews.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateEqualityOperations.CertificateEqualityOperations CertificateInversion.CertificateInversion
  CertificateHereditaryCache.CertificateHereditaryCache CertificateTypingSkeleton.CertificateTypingSkeleton.

Fixpoint head {n} (p : Certificate n) : Certificate n :=
  match p with ConversionRule _ _ _ _ p _ _ => head p | p => p end.
Definition stored {n} (p : Certificate n) : option (nat * Certificate n) :=
  match p with ConversionRule _ _ _ a _ q _ => Some (a,q) | _ => None end.

Lemma stored_execution n (p : Certificate n) G H : cached p ->
  stored p=Some (CertificateClassifierErasure.execute p G H).
Proof. destruct p; cbn [cached]; try contradiction; reflexivity. Qed.

Lemma head_peel n (p : Certificate n) : head p=fst (peel p).
Proof.
  induction p; cbn [head peel]; try reflexivity.
  destruct (peel p1); exact IHp1.
Qed.
Lemma head_strip n (p : Certificate n) : head (strip p)=strip (head p).
Proof. induction p; cbn [head strip]; congruence. Qed.
Lemma head_core n (p : Certificate n) : core p -> core (head p).
Proof. induction p; cbn [core head]; tauto. Qed.

Theorem head_view n (p : Certificate n) G : check G p=true ->
  check G (head p)=true /\ direct (head p)=true /\ subject (head p)=subject p /\
  exists e,witnessed e (type (head p)) (type p).
Proof.
  intro HP; rewrite head_peel; destruct (peel_correct _ _ _ HP) as [HC [HD [HS HE]]].
  split; [exact HC|split; [exact HD|split; [exact HS|]]].
  destruct (snd (peel p)) as [e|]; cbn [connects] in HE.
  - exists e; exact HE.
  - exists (Refl (type (fst (peel p)))); rewrite <-HE; repeat split; reflexivity.
Qed.

Theorem stored_view n G t T (P : @CertificateFor n G t T) : cached (raw P) ->
  exists r (PC : CertificateFor G T (𝓤 r)),stored (raw P)=Some (r,raw PC).
Proof.
  destruct P as [p [HP [HS HT]]]; cbn [raw]; destruct p; cbn [cached]; try contradiction.
  intros _; cbn [check] in HP; repeat rewrite andb_true_iff in HP.
  destruct HP as [[[[[[HP HQ] MP] MQ] HE] ES] ET]; apply matchesb_correct in MQ.
  cbn [type] in HT; subst T.
  exists n0, {| raw:=p2;raw_checked:=conj HQ MQ |}; reflexivity.
Qed.

Theorem product_view n G A B T (P : @CertificateFor n G (Π A B) T) : core (raw P) ->
  exists a b (PA : CertificateFor G A (𝓤 a)) (PB : CertificateFor (G & A) B (𝓤 b)) e,
    witnessed e (𝓤 (Nat.max (S a) b)) T /\
    head (raw P)=ProductRule A B a b (raw PA) (raw PB) /\ cached (raw PA) /\ cached (raw PB).
Proof.
  intro HC; pose proof (head_core _ _ HC) as HB.
  destruct (raw_checked P) as [HP [HS HT]].
  destruct (head_view _ _ _ HP) as [HQ [HD [ES [e HE]]]].
  rewrite HS in ES; rewrite HT in HE.
  destruct (head (raw P)) eqn:E; cbn [subject direct] in ES,HD; try discriminate.
  injection ES as EA EB; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HP1 HQ] MP] MQ]; apply matchesb_correct in MP,MQ.
  exists n0,n1, {|raw:=c1;raw_checked:=conj HP1 MP|}, {|raw:=c2;raw_checked:=conj HQ MQ|},e.
  split; [exact HE|split; [reflexivity|exact HB]].
Qed.

Theorem lambda_view n G A t T (P : @CertificateFor n G (lam A t) T) : core (raw P) ->
  exists a B (PA : CertificateFor G A (𝓤 a)) (PB : CertificateFor (G & A) t B) e,
    witnessed e (Π A B) T /\
    head (raw P)=AbstractionRule A t B a (raw PA) (raw PB) /\ cached (raw PA) /\ cached (raw PB).
Proof.
  intro HC; pose proof (head_core _ _ HC) as HB.
  destruct (raw_checked P) as [HP [HS HT]].
  destruct (head_view _ _ _ HP) as [HQ [HD [ES [e HE]]]].
  rewrite HS in ES; rewrite HT in HE.
  destruct (head (raw P)) eqn:E; cbn [subject direct] in ES,HD; try discriminate.
  injection ES as EA Et; subst t0 t1.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HP1 HQ] MP] MQ]; apply matchesb_correct in MP,MQ.
  exists n0,t2, {|raw:=c1;raw_checked:=conj HP1 MP|}, {|raw:=c2;raw_checked:=conj HQ MQ|},e.
  split; [exact HE|split; [reflexivity|exact HB]].
Qed.

Theorem application_view n G f u T (P : @CertificateFor n G (app f u) T) : core (raw P) ->
  exists A B (PF : CertificateFor G f (Π A B)) (PU : CertificateFor G u A) e,
    witnessed e (B ◁ u) T /\
    head (raw P)=ApplicationRule f u A B (raw PF) (raw PU) /\ cached (raw PF) /\ cached (raw PU).
Proof.
  intro HC; pose proof (head_core _ _ HC) as HB.
  destruct (raw_checked P) as [HP [HS HT]].
  destruct (head_view _ _ _ HP) as [HQ [HD [ES [e HE]]]].
  rewrite HS in ES; rewrite HT in HE.
  destruct (head (raw P)) eqn:E; cbn [subject direct] in ES,HD; try discriminate.
  injection ES as Ef Eu; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HP1 HQ] MP] MQ]; apply matchesb_correct in MP,MQ.
  exists t1,t2, {|raw:=c1;raw_checked:=conj HP1 MP|}, {|raw:=c2;raw_checked:=conj HQ MQ|},e.
  split; [exact HE|split; [reflexivity|exact HB]].
Qed.

End CertificateSkeletonViews.
Print Assumptions CertificateSkeletonViews.head_view.
Print Assumptions CertificateSkeletonViews.stored_view.
Print Assumptions CertificateSkeletonViews.product_view.
Print Assumptions CertificateSkeletonViews.lambda_view.
Print Assumptions CertificateSkeletonViews.application_view.
