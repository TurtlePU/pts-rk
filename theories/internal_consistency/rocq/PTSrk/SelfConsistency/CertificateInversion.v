(** Strip conversion wrappers from a checked six-rule certificate. The output
    retains the actual constructor premises and composes the written equality
    evidence. Its total structural mass does not exceed the input mass. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateMass CertificateEqualityOperations CertificateConversionBounds.

Module CertificateInversion.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificateConversionBounds.CertificateConversionBounds.

Definition connects {n} (e : option (EqualityCode n)) t u : Prop :=
  match e with None => t = u | Some e => witnessed e t u end.
Definition append {n} (e : option (EqualityCode n)) f : option (EqualityCode n) :=
  Some (match e with None => f | Some e => Transitivity e f end).
Definition link_mass {n} (e : option (EqualityCode n)) : nat :=
  match e with None => 0 | Some e => equality_mass e end.
Definition direct {n} (p : Certificate n) : bool :=
  match p with ConversionRule _ _ _ _ _ _ _ => false | _ => true end.

Fixpoint peel {n} (p : Certificate n) : Certificate n * option (EqualityCode n) :=
  match p in Certificate k return (Certificate k * option (EqualityCode k))%type with
  | ConversionRule _ _ _ _ p _ e =>
      let '(q,f) := peel p in (q,append f e)
  | q => (q,None)
  end.

Lemma append_connects n (e : option (EqualityCode n)) f t u v :
  connects e t u -> witnessed f u v -> connects (append e f) t v.
Proof.
  destruct e as [e|]; cbn [connects append];
    [apply trans_witnessed | intros -> H; exact H].
Qed.

Theorem peel_correct n (p : Certificate n) : forall G, check G p = true ->
  check G (fst (peel p)) = true /\ direct (fst (peel p)) = true /\
  subject (fst (peel p)) = subject p /\
  connects (snd (peel p)) (type (fst (peel p))) (type p).
Proof.
  induction p as [n a|n i A|n A B a b p IH q JH|n A t B a p IH q JH|
    n f u A B p IH q JH|n t A B a p IH q JH e]; intros G HC;
    try solve [cbn [peel fst snd direct connects]; auto].
  cbn [check] in HC; repeat rewrite andb_true_iff in HC.
  destruct HC as [[[[[[HP HQ] EP] EQ] HE] ES] ET].
  apply matchesb_correct in EP; destruct EP as [SP TP].
  apply term_eqb_correct in ES,ET.
  specialize (IH G HP); destruct (peel p) as [q' f'] eqn:EE.
  cbn [fst snd] in IH; destruct IH as [HC [HD [HS HF]]].
  cbn [peel]; rewrite EE; cbn [fst snd subject type];
    split; [exact HC | split; [exact HD | split; [now rewrite HS,SP |]]].
  eapply append_connects; [exact HF |].
  unfold witnessed; rewrite TP; auto.
Qed.

Theorem peel_mass n (p : Certificate n) :
  certificate_mass (fst (peel p)) + link_mass (snd (peel p)) <= certificate_mass p.
Proof.
  induction p; cbn [peel]; try solve [cbn [fst snd link_mass]; lia].
  destruct (peel p1) as [q f] eqn:E; cbn [fst snd] in IHp1 |- *.
  destruct f; cbn [append link_mass equality_mass certificate_mass] in *; lia.
Qed.

Lemma connects_sort n (e : option (EqualityCode n)) a b :
  connects e (𝓤 a) (𝓤 b) -> a = b.
Proof.
  destruct e as [e|]; cbn [connects]; [|intro H; congruence].
  intros [HC [ES ET]]; eapply checked_sort_rigid; eassumption.
Qed.

(** The product classifier's actual grade is recovered, even through any
    number of conversion wrappers. The domain and codomain proofs are literal
    subcertificates of the exposed constructor. *)
Theorem product_grade n (G : Ctx nat n) p A B s :
  check G p = true -> subject p = Π A B -> type p = 𝓤 s ->
  exists a b pA pB (e : option (EqualityCode n)),
    check G pA = true /\ matches pA A (𝓤 a) /\
    check (G & A) pB = true /\ matches pB B (𝓤 b) /\
    s = Nat.max (S a) b /\
    connects e (𝓤 (Nat.max (S a) b)) (𝓤 s) /\
    certificate_mass pA + certificate_mass pB + link_mass e <= certificate_mass p.
Proof.
  intros HC HS HT; pose proof (peel_correct _ p G HC) as HP.
  pose proof (peel_mass _ p) as HM; destruct (peel p) as [q e] eqn:E.
  cbn [fst snd] in HP,HM; destruct HP as [HQ [HD [ES HE]]].
  rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EA EB; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HA HB] MA] MB]; apply matchesb_correct in MA,MB.
  cbn [type] in HE; pose proof (connects_sort _ e _ _ HE) as HG.
  exists n0,n1,q1,q2,e; split; [exact HA | split; [exact MA |]].
  split; [exact HB | split; [exact MB |]].
  split; [symmetry; exact HG | split; [exact HE |]].
  cbn [certificate_mass] in HM; lia.
Qed.

Corollary product_grade_zero n (G : Ctx nat n) p A B :
  check G p = true -> subject p = Π A B -> type p = 𝓤 0 -> False.
Proof.
  intros HC HS HT; destruct (product_grade _ G p A B 0 HC HS HT)
    as [a [b [pA [pB [e [HA [MA [HB [MB [HG _]]]]]]]]]].
  pose proof (Nat.le_max_l (S a) b); lia.
Qed.

Theorem variable_conversion n (G : Ctx nat n) p i T :
  check G p = true -> subject p = var i -> type p = T ->
  exists e, connects e (G !! i) T /\ link_mass e <= certificate_mass p.
Proof.
  intros HC HS HT; pose proof (peel_correct _ p G HC) as HP.
  pose proof (peel_mass _ p) as HM; destruct (peel p) as [q e] eqn:E.
  cbn [fst snd] in HP,HM; destruct HP as [HQ [HD [ES HE]]].
  rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EI; subst i.
  cbn [check] in HQ; apply term_eqb_correct in HQ.
  exists e; split; [cbn [type] in HE; now rewrite HQ | lia].
Qed.

Theorem lambda_conversion n (G : Ctx nat n) p Ann body T :
  check G p = true -> subject p = lam Ann body -> type p = T ->
  exists a B pA pb e,
    check G pA = true /\ matches pA Ann (𝓤 a) /\
    check (G & Ann) pb = true /\ matches pb body B /\
    connects e (Π Ann B) T /\
    certificate_mass pA + certificate_mass pb + link_mass e <= certificate_mass p.
Proof.
  intros HC HS HT; pose proof (peel_correct _ p G HC) as HP.
  pose proof (peel_mass _ p) as HM; destruct (peel p) as [q e] eqn:E.
  cbn [fst snd] in HP,HM; destruct HP as [HQ [HD [ES HE]]].
  rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EA EB; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HA HB] MA] MB]; apply matchesb_correct in MA,MB.
  exists n0,t1,q1,q2,e; split; [exact HA | split; [exact MA |]].
  split; [exact HB | split; [exact MB | split; [exact HE |]]].
  cbn [certificate_mass] in HM; lia.
Qed.

Theorem application_conversion n (G : Ctx nat n) p f u T :
  check G p = true -> subject p = app f u -> type p = T ->
  exists A B pf pu e,
    check G pf = true /\ matches pf f (Π A B) /\
    check G pu = true /\ matches pu u A /\
    connects e (subst B u) T /\
    certificate_mass pf + certificate_mass pu + link_mass e <= certificate_mass p.
Proof.
  intros HC HS HT; pose proof (peel_correct _ p G HC) as HP.
  pose proof (peel_mass _ p) as HM; destruct (peel p) as [q e] eqn:E.
  cbn [fst snd] in HP,HM; destruct HP as [HQ [HD [ES HE]]].
  rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EF EU; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HF HU] MF] MU]; apply matchesb_correct in MF,MU.
  exists t1,t2,q1,q2,e; split; [exact HF | split; [exact MF |]].
  split; [exact HU | split; [exact MU | split; [exact HE |]]].
  cbn [certificate_mass] in HM; lia.
Qed.

End CertificateInversion.
Print Assumptions CertificateInversion.peel_correct.
Print Assumptions CertificateInversion.peel_mass.
Print Assumptions CertificateInversion.product_grade.
Print Assumptions CertificateInversion.variable_conversion.
Print Assumptions CertificateInversion.lambda_conversion.
Print Assumptions CertificateInversion.application_conversion.
