(** Instrumented simultaneous substitution. Binder callbacks perform and
    charge the actual annotated replacement/shift and certificate renaming.
    No substitution or whole lookup is assigned unit cost. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateMass CertificateTraversalCost.

Module CertificateSubstitutionCost.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificateMass.CertificateMass
  CertificateTraversalCost.CertificateTraversalCost.

Fixpoint replace_step_run {n} (p:StepCode n) {m} (sigma:Fin n->Term nat m*nat) : StepCode m*nat :=
  match p in StepCode k return (Fin k->Term nat m*nat)->StepCode m*nat with
  | Contract A t u => fun sigma => build3 Contract
      (replaceCosted A sigma) (replaceCosted t (liftSubst sigma)) (replaceCosted u sigma)
  | PiLeft p B => fun sigma => build2 PiLeft (replace_step_run p sigma) (replaceCosted B (liftSubst sigma))
  | PiRight A p => fun sigma => build2 PiRight (replaceCosted A sigma) (replace_step_run p (liftSubst sigma))
  | LamLeft p t => fun sigma => build2 LamLeft (replace_step_run p sigma) (replaceCosted t (liftSubst sigma))
  | LamRight A p => fun sigma => build2 LamRight (replaceCosted A sigma) (replace_step_run p (liftSubst sigma))
  | AppLeft p u => fun sigma => build2 AppLeft (replace_step_run p sigma) (replaceCosted u sigma)
  | AppRight t p => fun sigma => build2 AppRight (replaceCosted t sigma) (replace_step_run p sigma)
  end sigma.
Fixpoint replace_equality_run {n} (p:EqualityCode n) {m} (sigma:Fin n->Term nat m*nat) : EqualityCode m*nat :=
  match p with
  | Refl t => build1 Refl (replaceCosted t sigma)
  | Reduce p => build1 Reduce (replace_step_run p sigma)
  | Symmetry p => build1 Symmetry (replace_equality_run p sigma)
  | Transitivity p q => build2 Transitivity (replace_equality_run p sigma) (replace_equality_run q sigma)
  end.

Definition lift_certificates_run {n m} (sigma:Fin n->Term nat m*nat)
    (qs:Fin n->Certificate m*nat) (A:Term nat n) (i:Fin(S n)) : Certificate(S m)*nat :=
  fin_match (fun _ : unit => let ar:=replaceCosted A sigma in let sr:=shiftCosted(fst ar) in
      (VariableRule fzero (fst sr),1+snd ar+snd sr))
    (fun j _ => let qr:=qs j in
      let rr:=rename_certificate_run (fst qr) (fun k=>(fsucc k,1)) in
      (fst rr,1+snd qr+snd rr)) i tt.

Fixpoint replace_certificate_run {n} (p:Certificate n) {m}
    (sigma:Fin n->Term nat m*nat) (qs:Fin n->Certificate m*nat) : Certificate m*nat :=
  match p in Certificate k return
    (Fin k->Term nat m*nat)->(Fin k->Certificate m*nat)->Certificate m*nat with
  | SortRule a => fun sigma qs => (SortRule a,1)
  | VariableRule i A => fun sigma qs => let qr:=qs i in (fst qr,S(snd qr))
  | ProductRule A B a b p q => fun sigma qs => build4 (fun A B p q=>ProductRule A B a b p q)
      (replaceCosted A sigma) (replaceCosted B (liftSubst sigma))
      (replace_certificate_run p sigma qs)
      (replace_certificate_run q (liftSubst sigma) (lift_certificates_run sigma qs A))
  | AbstractionRule A t B a p q => fun sigma qs => build5 (fun A t B p q=>AbstractionRule A t B a p q)
      (replaceCosted A sigma) (replaceCosted t (liftSubst sigma)) (replaceCosted B (liftSubst sigma))
      (replace_certificate_run p sigma qs)
      (replace_certificate_run q (liftSubst sigma) (lift_certificates_run sigma qs A))
  | ApplicationRule t u A B p q => fun sigma qs => build6 ApplicationRule
      (replaceCosted t sigma) (replaceCosted u sigma) (replaceCosted A sigma) (replaceCosted B (liftSubst sigma))
      (replace_certificate_run p sigma qs) (replace_certificate_run q sigma qs)
  | ConversionRule t A B a p q e => fun sigma qs => build6 (fun t A B p q e=>ConversionRule t A B a p q e)
      (replaceCosted t sigma) (replaceCosted A sigma) (replaceCosted B sigma)
      (replace_certificate_run p sigma qs) (replace_certificate_run q sigma qs) (replace_equality_run e sigma)
  end sigma qs.

Lemma lift_substitution_value n m (sigma:Fin n->Term nat m*nat) s :
  (forall i,fst(sigma i)=s i) -> forall i,fst(liftSubst sigma i)=transpose s i.
Proof.
  intros H i;rewrite liftSubst_correct;dependent elimination i as [fzero|fsucc j];
    cbn [transpose fin_match];[reflexivity|now rewrite H].
Qed.
Lemma term_substitution_value n (t:Term nat n) m sigma s :
  (forall i,fst(sigma i)=s i) -> fst(@replaceCosted n t m sigma)=replace s t.
Proof. intro H;rewrite replaceCosted_correct;apply replace_ext;exact H. Qed.

Theorem replace_step_value n (p:StepCode n) : forall m sigma s,
  (forall i,fst(sigma i)=s i) -> fst(@replace_step_run n p m sigma)=replace_step p s.
Proof.
  induction p;intros m sigma s H;cbn [replace_step_run replace_step build2 build3 fst];
    f_equal;eauto using term_substitution_value,lift_substitution_value.
Qed.
Theorem replace_equality_value n (p:EqualityCode n) : forall m sigma s,
  (forall i,fst(sigma i)=s i) -> fst(@replace_equality_run n p m sigma)=replace_equality p s.
Proof.
  induction p as [t|p|p IHp|p IHp q IHq];intros m sigma s H;
    cbn [replace_equality_run replace_equality build1 build2 fst];
    f_equal;eauto using term_substitution_value,replace_step_value.
Qed.
Lemma lift_certificates_value n m sigma qs A s rs :
  (forall i,fst(sigma i)=s i) -> (forall i,fst(qs i)=rs i) ->
  forall i,fst(@lift_certificates_run n m sigma qs A i)=lift_certificates s rs A i.
Proof.
  intros HS HQ i;dependent elimination i as [fzero|fsucc j].
  - cbn [lift_certificates_run lift_certificates fin_match fst];rewrite shiftCosted_correct.
    rewrite (term_substitution_value _ A _ sigma s HS);reflexivity.
  - change (fst(rename_certificate_run (fst(qs j)) (fun k=>(fsucc k,1)))=
      rename_certificate (rs j) fsucc).
    rewrite (rename_certificate_value m (fst(qs j)) (S m)
      (fun k=>(fsucc k,1)) fsucc (fun _=>eq_refl)),HQ;reflexivity.
Qed.
Theorem replace_certificate_value n (p:Certificate n) : forall m sigma qs s rs,
  (forall i,fst(sigma i)=s i) -> (forall i,fst(qs i)=rs i) ->
  fst(@replace_certificate_run n p m sigma qs)=replace_certificate p s rs.
Proof.
  induction p;intros m sigma qs s rs HS HQ;
    cbn [replace_certificate_run replace_certificate build2 build4 build5 build6 fst];
    try apply HQ;f_equal;
    eauto using term_substitution_value,replace_equality_value,lift_substitution_value,lift_certificates_value.
Qed.

Definition term_environment {n m} (sigma:Fin n->Term nat m*nat) K C :=
  forall i,nodes(fst(sigma i))<=K /\ snd(sigma i)<=C.
Definition certificate_environment {n m} (qs:Fin n->Certificate m*nat) M Q :=
  forall i,certificate_mass(fst(qs i))<=M /\ snd(qs i)<=Q.

Lemma term_replace_work n (t:Term nat n) m sigma K C F :
  1<=K -> 1<=C -> term_environment sigma K C -> C+nodes t*liftCharge K<=F ->
  snd(@replaceCosted n t m sigma)<=F*nodes t.
Proof. intros HK HC HS HF;pose proof (replaceCosted_bound t m sigma K C HK HC HS);nia. Qed.

Ltac substitution_term_work sigma K C F HK HC HS := repeat match goal with
  | |- context [@snd ?Ty nat (@replaceCosted ?n ?t ?m ?s)] =>
    let z:=fresh "z" in let E:=fresh "E" in let H:=fresh "HT" in
    remember (@snd Ty nat (@replaceCosted n t m s)) as z eqn:E;
    assert (H:z<=F*nodes t) by
      (subst z;first
        [solve [apply term_replace_work with(K:=K)(C:=C);try assumption;nia]
        |solve [apply term_replace_work with(K:=K)(C:=C+liftCharge K);
          [exact HK|lia|exact (liftSubst_bounds sigma K C HK HC HS)|nia]]])
  end.

Theorem replace_step_work n (p:StepCode n) : forall m sigma K C F,
  1<=K -> 1<=C -> term_environment sigma K C -> C+step_mass p*liftCharge K<=F ->
  snd(@replace_step_run n p m sigma)<=8*F*step_mass p.
Proof.
  induction p;intros m sigma K C F HK HC HS HF;cbn [step_mass] in HF|-*.
  all: try specialize (IHp m sigma K C F HK HC HS ltac:(nia)).
  all: try specialize (IHp (S m) (liftSubst sigma) K (C+liftCharge K) F HK ltac:(lia)
    (liftSubst_bounds sigma K C HK HC HS) ltac:(nia)).
  all: cbn [replace_step_run build2 build3 snd].
  all: substitution_term_work sigma K C F HK HC HS.
  all: nia.
Qed.
Theorem replace_equality_work n (p:EqualityCode n) : forall m sigma K C F,
  1<=K -> 1<=C -> term_environment sigma K C -> C+equality_mass p*liftCharge K<=F ->
  snd(@replace_equality_run n p m sigma)<=8*F*equality_mass p.
Proof.
  induction p as [t|p|p IHp|p IHp q IHq];intros m sigma K C F HK HC HS HF;
    cbn [equality_mass] in HF|-*.
  all: try specialize (IHp m sigma K C F HK HC HS ltac:(nia)).
  all: try specialize (IHq m sigma K C F HK HC HS ltac:(nia)).
  all: cbn [replace_equality_run build1 build2 snd].
  all: substitution_term_work sigma K C F HK HC HS;try nia.
  pose proof (replace_step_work _ p m sigma K C F HK HC HS ltac:(nia));nia.
Qed.

End CertificateSubstitutionCost.
Print Assumptions CertificateSubstitutionCost.replace_certificate_value.
Print Assumptions CertificateSubstitutionCost.replace_equality_work.
