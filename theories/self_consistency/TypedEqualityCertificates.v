(** Finite explicit typed-equality certificates over the ORIGINAL annotated
    syntax and six typing rules. A contextual beta step carries independently
    checked certificates for both actual endpoints at one literal classifier.
    Equality conversion also checks a typed equality between the classifiers.

    Accepted certificates erase to the existing six-rule checker. This is an
    external one-way checker theorem, not an internal translation, semantic
    soundness program, or identification of the final predicate-only formula.
    Comparison with a presentation using separate primitive congruence rules
    remains explicit work. Context well-formedness is checked independently. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Preservation.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy.

Module TypedEqualityCertificates.
Import NativeProofCodes.NativeProofCodes.

Inductive Certificate : nat -> Type :=
| SortRule {n} : nat -> Certificate n
| VariableRule {n} : Fin n -> Term nat n -> Certificate n
| ProductRule {n} : Term nat n -> Term nat (S n) -> nat -> nat ->
    Certificate n -> Certificate (S n) -> Certificate n
| AbstractionRule {n} : Term nat n -> Term nat (S n) -> Term nat (S n) ->
    nat -> Certificate n -> Certificate (S n) -> Certificate n
| ApplicationRule {n} : Term nat n -> Term nat n -> Term nat n ->
    Term nat (S n) -> Certificate n -> Certificate n -> Certificate n
| ConversionRule {n} : Term nat n -> Term nat n -> Term nat n -> nat ->
    Certificate n -> Certificate n -> Equality n -> Certificate n
with Equality : nat -> Type :=
| Refl {n} : Certificate n -> Equality n
| TypedStep {n} : StepCode n -> Term nat n ->
    Certificate n -> Certificate n -> Equality n
| Symmetry {n} : Equality n -> Equality n
| Transitivity {n} : Equality n -> Equality n -> Equality n
| EqConvert {n} : Term nat n -> nat -> Equality n -> Equality n -> Equality n.

Scheme certificate_mutual := Induction for Certificate Sort Prop
with equality_mutual := Induction for Equality Sort Prop.
Combined Scheme certificate_equality_mutual from certificate_mutual, equality_mutual.

Definition subject {n}(p:Certificate n) : Term nat n :=
  match p with
  | SortRule i=>𝓤 i | VariableRule i A=>var i
  | ProductRule A B a b p q=>Π A B
  | AbstractionRule A t B r p q=>lam A t
  | ApplicationRule f u A B p q=>app f u
  | ConversionRule t A B r p q e=>t
  end.
Definition type {n}(p:Certificate n) : Term nat n :=
  match p with
  | SortRule i=>𝓤 0 | VariableRule i A=>A
  | ProductRule A B a b p q=>𝓤(Nat.max(S a)b)
  | AbstractionRule A t B r p q=>Π A B
  | ApplicationRule f u A B p q=>subst B u
  | ConversionRule t A B r p q e=>B
  end.
Fixpoint equality_source {n}(e:Equality n) : Term nat n :=
  match e with
  | Refl p=>subject p | TypedStep s A p q=>step_source s
  | Symmetry p=>equality_target p
  | Transitivity p q=>equality_source p
  | EqConvert B r p q=>equality_source p
  end
with equality_target {n}(e:Equality n) : Term nat n :=
  match e with
  | Refl p=>subject p | TypedStep s A p q=>step_target s
  | Symmetry p=>equality_source p
  | Transitivity p q=>equality_target q
  | EqConvert B r p q=>equality_target p
  end.
Fixpoint equality_type {n}(e:Equality n) : Term nat n :=
  match e with
  | Refl p=>type p | TypedStep s A p q=>A
  | Symmetry p=>equality_type p
  | Transitivity p q=>equality_type p
  | EqConvert B r p q=>B
  end.
Definition matchesb {n}(p:Certificate n)(t A:Term nat n) : bool :=
  term_eqb(subject p)t && term_eqb(type p)A.

Fixpoint check {n}(G:Ctx nat n)(p:Certificate n) {struct p} : bool :=
  match p in Certificate k return Ctx nat k->bool with
  | SortRule _=>fun G=>true
  | VariableRule i A=>fun G=>term_eqb(G!!i)A
  | ProductRule A B a b p q=>fun G=>check G p && check(G&A)q &&
      matchesb p A(𝓤 a) && matchesb q B(𝓤 b)
  | AbstractionRule A t B r p q=>fun G=>check G p && check(G&A)q &&
      matchesb p A(𝓤 r) && matchesb q t B
  | ApplicationRule f u A B p q=>fun G=>check G p && check G q &&
      matchesb p f(Π A B) && matchesb q u A
  | @ConversionRule k t A B r p q e=>fun G=>check G p && check G q &&
      matchesb p t A && matchesb q B(𝓤 r) && equality_check G e &&
      term_eqb(equality_source e)A && term_eqb(equality_target e)B &&
      term_eqb(equality_type e)(@𝓤 nat k r)
  end G
with equality_check {n}(G:Ctx nat n)(e:Equality n) {struct e} : bool :=
  match e in Equality k return Ctx nat k->bool with
  | Refl p=>fun G=>check G p
  | TypedStep s A p q=>fun G=>check G p && check G q &&
      matchesb p(step_source s)A && matchesb q(step_target s)A
  | Symmetry p=>fun G=>equality_check G p
  | Transitivity p q=>fun G=>equality_check G p && equality_check G q &&
      term_eqb(equality_target p)(equality_source q) &&
      term_eqb(equality_type p)(equality_type q)
  | @EqConvert k B r p q=>fun G=>equality_check G p && equality_check G q &&
      term_eqb(equality_type q)(@𝓤 nat k r) &&
      term_eqb(equality_source q)(equality_type p) &&
      term_eqb(equality_target q)B
  end G.

Fixpoint erase {n}(p:Certificate n) : NativeProofCodes.NativeProofCodes.Certificate n :=
  match p with
  | SortRule i=>NativeProofCodes.NativeProofCodes.SortRule i
  | VariableRule i A=>NativeProofCodes.NativeProofCodes.VariableRule i A
  | ProductRule A B a b p q=>NativeProofCodes.NativeProofCodes.ProductRule A B a b(erase p)(erase q)
  | AbstractionRule A t B r p q=>NativeProofCodes.NativeProofCodes.AbstractionRule A t B r(erase p)(erase q)
  | ApplicationRule f u A B p q=>NativeProofCodes.NativeProofCodes.ApplicationRule f u A B(erase p)(erase q)
  | ConversionRule t A B r p q e=>NativeProofCodes.NativeProofCodes.ConversionRule t A B r(erase p)(erase q)(erase_equality e)
  end
with erase_equality {n}(e:Equality n) : EqualityCode n :=
  match e with
  | Refl p=>NativeProofCodes.NativeProofCodes.Refl(subject p)
  | TypedStep s A p q=>Reduce s
  | Symmetry p=>NativeProofCodes.NativeProofCodes.Symmetry(erase_equality p)
  | Transitivity p q=>NativeProofCodes.NativeProofCodes.Transitivity(erase_equality p)(erase_equality q)
  | EqConvert B r p q=>erase_equality p
  end.

Lemma erase_subject n(p:Certificate n) :
  NativeProofCodes.NativeProofCodes.subject(erase p)=subject p.
Proof. destruct p;reflexivity. Qed.
Lemma erase_type n(p:Certificate n) :
  NativeProofCodes.NativeProofCodes.type(erase p)=type p.
Proof. destruct p;reflexivity. Qed.
Lemma erase_matchesb n(p:Certificate n)t A :
  NativeProofCodes.NativeProofCodes.matchesb(erase p)t A=matchesb p t A.
Proof. unfold NativeProofCodes.NativeProofCodes.matchesb,matchesb.
  now rewrite erase_subject,erase_type. Qed.
Lemma erase_equality_endpoints : forall n(e:Equality n),
  NativeProofCodes.NativeProofCodes.equality_source(erase_equality e)=equality_source e /\
  NativeProofCodes.NativeProofCodes.equality_target(erase_equality e)=equality_target e.
Proof.
  fix IH 2;intros n e;destruct e;cbn.
  - split;reflexivity.
  - split;reflexivity.
  - destruct(IH _ e)as[HS HT];auto.
  - destruct(IH _ e1)as[HS HT],(IH _ e2)as[HS' HT'];auto.
  - exact(IH _ e1).
Qed.

Fixpoint certificate_erasure_checked n(p:Certificate n) {struct p} :
  forall G,check G p=true -> NativeProofCodes.NativeProofCodes.check G(erase p)=true
with equality_erasure_checked n(e:Equality n) {struct e} :
  forall G,equality_check G e=true ->
    NativeProofCodes.NativeProofCodes.equality_check(erase_equality e)=true.
Proof.
  - destruct p;intros G H;cbn[check]in H;
      cbn[erase NativeProofCodes.NativeProofCodes.check];
      repeat rewrite andb_true_iff in H;repeat rewrite andb_true_iff.
    + reflexivity.
    + exact H.
    + destruct H as[[[HP HQ]EP]EQ];repeat split.
      * exact(certificate_erasure_checked _ p1 _ HP).
      * exact(certificate_erasure_checked _ p2 _ HQ).
      * now rewrite erase_matchesb.
      * now rewrite erase_matchesb.
    + destruct H as[[[HP HQ]EP]EQ];repeat split.
      * exact(certificate_erasure_checked _ p1 _ HP).
      * exact(certificate_erasure_checked _ p2 _ HQ).
      * now rewrite erase_matchesb.
      * now rewrite erase_matchesb.
    + destruct H as[[[HP HQ]EP]EQ];repeat split.
      * exact(certificate_erasure_checked _ p1 _ HP).
      * exact(certificate_erasure_checked _ p2 _ HQ).
      * now rewrite erase_matchesb.
      * now rewrite erase_matchesb.
    + destruct H as[[[[[[[HP HQ]EP]EQ]HE]ES]ET]EC].
      destruct(erase_equality_endpoints _ e)as[HS HT];repeat split.
      * exact(certificate_erasure_checked _ p1 _ HP).
      * exact(certificate_erasure_checked _ p2 _ HQ).
      * now rewrite erase_matchesb.
      * now rewrite erase_matchesb.
      * exact(equality_erasure_checked _ e _ HE).
      * now rewrite HS.
      * now rewrite HT.
  - destruct e;intros G H;cbn[equality_check]in H;
      cbn[erase_equality NativeProofCodes.NativeProofCodes.equality_check].
    + reflexivity.
    + reflexivity.
    + exact(equality_erasure_checked _ e _ H).
    + repeat rewrite andb_true_iff in H;repeat rewrite andb_true_iff.
      destruct H as[[[HP HQ]EJ]EC].
      destruct(erase_equality_endpoints _ e1)as[HS HT].
      destruct(erase_equality_endpoints _ e2)as[HS' HT'].
      repeat split.
      * exact(equality_erasure_checked _ e1 _ HP).
      * exact(equality_erasure_checked _ e2 _ HQ).
      * now rewrite HT,HS'.
    + repeat rewrite andb_true_iff in H.
      destruct H as[[[[HP HQ]EC]ES]ET].
      exact(equality_erasure_checked _ e1 _ HP).
Defined.

Theorem certificate_sound n(p:Certificate n)G :
  check G p=true -> @typ nat RankSorts n G(subject p)(type p).
Proof.
  intro H;rewrite <-erase_subject,<-erase_type.
  apply CertificateAdequacy.certificate_sound.
  exact(certificate_erasure_checked _ p _ H).
Qed.

Lemma matchesb_correct n(p:Certificate n)t A :
  matchesb p t A=true -> subject p=t /\ type p=A.
Proof. unfold matchesb;rewrite andb_true_iff;intros[HT HA];
  apply term_eqb_correct in HT,HA;auto. Qed.

(** Equality acceptance supplies BOTH endpoint typings at its displayed
    common classifier. No untyped equality intermediate is admitted here. *)
Theorem equality_endpoints_typed : forall n(e:Equality n)G,
  equality_check G e=true ->
  @typ nat RankSorts n G(equality_source e)(equality_type e) /\
  @typ nat RankSorts n G(equality_target e)(equality_type e).
Proof.
  fix IH 2;intros n e G H;destruct e;cbn[equality_check]in H;
    cbn[equality_source equality_target equality_type].
  - split;now apply certificate_sound.
  - repeat rewrite andb_true_iff in H.
    destruct H as[[[HP HQ]EP]EQ].
    apply matchesb_correct in EP,EQ.
    destruct EP as[ES ET],EQ as[ES' ET'];split.
    + rewrite <-ES,<-ET;now apply certificate_sound.
    + rewrite <-ES',<-ET';now apply certificate_sound.
  - destruct(IH _ e _ H)as[HS HT];auto.
  - repeat rewrite andb_true_iff in H.
    destruct H as[[[HP HQ]EJ]EC].
    apply term_eqb_correct in EC.
    destruct(IH _ e1 _ HP)as[HS HT],(IH _ e2 _ HQ)as[HS' HT'].
    split;[exact HS|now rewrite EC].
  - repeat rewrite andb_true_iff in H.
    destruct H as[[[[HP HQ]EC]ES]ET].
    apply term_eqb_correct in EC,ES,ET.
    destruct(IH _ e1 _ HP)as[HS HT],(IH _ e2 _ HQ)as[HA HB].
    pose proof(CertificateAdequacy.equality_code_sound(erase_equality e2)
      (equality_erasure_checked _ e2 _ HQ))as HE.
    destruct(erase_equality_endpoints _ e2)as[ES' ET'];rewrite ES',ET',ES,ET in HE.
    rewrite EC,ET in HB;split;
      eapply typ_conv;[exact HS|exact HB|exact HE|exact HT|exact HB|exact HE].
Qed.

Theorem equality_sound n(e:Equality n)G : equality_check G e=true ->
  equality_source e =ᵝ equality_target e.
Proof.
  intro H;pose proof(CertificateAdequacy.equality_code_sound(erase_equality e)
    (equality_erasure_checked _ e _ H))as HE.
  destruct(erase_equality_endpoints _ e)as[HS HT];now rewrite HS,HT in HE.
Qed.

Inductive ContextCode : nat -> Type :=
| EmptyContext : ContextCode 0
| ExtendContext {n} : ContextCode n -> nat -> Certificate n -> ContextCode(S n).
Fixpoint context {n}(c:ContextCode n) : Ctx nat n :=
  match c with EmptyContext=>ε | ExtendContext c r p=>context c & subject p end.
Fixpoint context_check {n}(c:ContextCode n) : bool :=
  match c with
  | EmptyContext=>true
  | @ExtendContext k c r p=>context_check c && check(context c)p &&
      term_eqb(type p)(@𝓤 nat k r)
  end.
Fixpoint erase_context {n}(c:ContextCode n) : NativeProofCodes.NativeProofCodes.ContextCode n :=
  match c with
  | EmptyContext=>NativeProofCodes.NativeProofCodes.EmptyContext
  | ExtendContext c r p=>NativeProofCodes.NativeProofCodes.ExtendContext(erase_context c)r(erase p)
  end.
Lemma erase_context_exact n(c:ContextCode n) :
  NativeProofCodes.NativeProofCodes.context(erase_context c)=context c.
Proof. induction c;cbn[erase_context NativeProofCodes.NativeProofCodes.context context];
  [reflexivity|now rewrite IHc,erase_subject]. Qed.
Theorem context_erasure_checked n(c:ContextCode n) : context_check c=true ->
  NativeProofCodes.NativeProofCodes.context_check(erase_context c)=true.
Proof.
  induction c;cbn[context_check erase_context NativeProofCodes.NativeProofCodes.context_check];
    [reflexivity|].
  repeat rewrite andb_true_iff;intros[[HC HP]ET];repeat split.
  - exact(IHc HC).
  - rewrite erase_context_exact;exact(certificate_erasure_checked _ c0 _ HP).
  - now rewrite erase_type.
Qed.
Theorem context_sound n(c:ContextCode n) : context_check c=true ->
  @wf nat RankSorts n(context c).
Proof.
  intro H;rewrite <-erase_context_exact.
  apply CertificateAdequacy.context_code_sound,context_erasure_checked;exact H.
Qed.

Definition accepts_bottom(p:Certificate 0) : bool :=
  check ε p && term_eqb(type p)NativeProofCodes.NativeProofCodes.Bottom.
Theorem bottom_erasure_accepted p : accepts_bottom p=true ->
  NativeProofCodes.NativeProofCodes.accepts_bottom(erase p)=true.
Proof.
  unfold accepts_bottom,NativeProofCodes.NativeProofCodes.accepts_bottom.
  repeat rewrite andb_true_iff;intros[HP HT];split.
  - exact(certificate_erasure_checked _ p _ HP).
  - now rewrite erase_type.
Qed.
Theorem bottom_acceptance_sound p : accepts_bottom p=true ->
  @typ nat RankSorts 0 ε(subject p)NativeProofCodes.NativeProofCodes.Bottom.
Proof.
  intro H;rewrite <-erase_subject.
  apply CertificateAdequacy.bottom_acceptance_sound,bottom_erasure_accepted;exact H.
Qed.

End TypedEqualityCertificates.
Print Assumptions TypedEqualityCertificates.certificate_erasure_checked.
Print Assumptions TypedEqualityCertificates.equality_erasure_checked.
Print Assumptions TypedEqualityCertificates.certificate_sound.
Print Assumptions TypedEqualityCertificates.equality_endpoints_typed.
Print Assumptions TypedEqualityCertificates.equality_sound.
Print Assumptions TypedEqualityCertificates.context_erasure_checked.
Print Assumptions TypedEqualityCertificates.context_sound.
Print Assumptions TypedEqualityCertificates.bottom_erasure_accepted.
Print Assumptions TypedEqualityCertificates.bottom_acceptance_sound.
