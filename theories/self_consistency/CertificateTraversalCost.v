(** Executable constructor/word-operation accounting for certificate
    renaming. Callbacks carry their own cost; every annotated term and
    conversion branch is traversed. This extends Runtime's existing model. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming CertificateMass.

Module CertificateTraversalCost.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateMass.CertificateMass.

Definition build1 {A B} (f:A->B) (x:A*nat) := (f(fst x),S(snd x)).
Definition build2 {A B C} (f:A->B->C) (x:A*nat) (y:B*nat) :=
  (f(fst x)(fst y),1+snd x+snd y).
Definition build3 {A B C D} (f:A->B->C->D) (x:A*nat) (y:B*nat) (z:C*nat) :=
  (f(fst x)(fst y)(fst z),1+snd x+snd y+snd z).
Definition build4 {A B C D E} (f:A->B->C->D->E) (x:A*nat) (y:B*nat) (z:C*nat) (w:D*nat) :=
  (f(fst x)(fst y)(fst z)(fst w),1+snd x+snd y+snd z+snd w).
Definition build5 {A B C D E F} (f:A->B->C->D->E->F)
    (x:A*nat) (y:B*nat) (z:C*nat) (w:D*nat) (v:E*nat) :=
  (f(fst x)(fst y)(fst z)(fst w)(fst v),1+snd x+snd y+snd z+snd w+snd v).
Definition build6 {A B C D E F G} (f:A->B->C->D->E->F->G)
    (x:A*nat) (y:B*nat) (z:C*nat) (w:D*nat) (v:E*nat) (u:F*nat) :=
  (f(fst x)(fst y)(fst z)(fst w)(fst v)(fst u),1+snd x+snd y+snd z+snd w+snd v+snd u).

Fixpoint rename_step_run {n} (p:StepCode n) {m} (rho:Fin n->Fin m*nat) : StepCode m*nat :=
  match p in StepCode k return (Fin k->Fin m*nat)->StepCode m*nat with
  | Contract A t u => fun rho => build3 Contract
      (renameCosted A rho) (renameCosted t (liftRename rho)) (renameCosted u rho)
  | PiLeft p B => fun rho => build2 PiLeft (rename_step_run p rho) (renameCosted B (liftRename rho))
  | PiRight A p => fun rho => build2 PiRight (renameCosted A rho) (rename_step_run p (liftRename rho))
  | LamLeft p t => fun rho => build2 LamLeft (rename_step_run p rho) (renameCosted t (liftRename rho))
  | LamRight A p => fun rho => build2 LamRight (renameCosted A rho) (rename_step_run p (liftRename rho))
  | AppLeft p u => fun rho => build2 AppLeft (rename_step_run p rho) (renameCosted u rho)
  | AppRight t p => fun rho => build2 AppRight (renameCosted t rho) (rename_step_run p rho)
  end rho.
Fixpoint rename_equality_run {n} (p:EqualityCode n) {m} (rho:Fin n->Fin m*nat) : EqualityCode m*nat :=
  match p with
  | Refl t => build1 Refl (renameCosted t rho)
  | Reduce p => build1 Reduce (rename_step_run p rho)
  | Symmetry p => build1 Symmetry (rename_equality_run p rho)
  | Transitivity p q => build2 Transitivity (rename_equality_run p rho) (rename_equality_run q rho)
  end.
Fixpoint rename_certificate_run {n} (p:Certificate n) {m} (rho:Fin n->Fin m*nat) : Certificate m*nat :=
  match p in Certificate k return (Fin k->Fin m*nat)->Certificate m*nat with
  | SortRule a => fun rho => (SortRule a,1)
  | VariableRule i A => fun rho => build2 VariableRule (rho i) (renameCosted A rho)
  | ProductRule A B a b p q => fun rho => build4 (fun A B p q =>ProductRule A B a b p q)
      (renameCosted A rho) (renameCosted B (liftRename rho))
      (rename_certificate_run p rho) (rename_certificate_run q (liftRename rho))
  | AbstractionRule A t B a p q => fun rho => build5 (fun A t B p q =>AbstractionRule A t B a p q)
      (renameCosted A rho) (renameCosted t (liftRename rho)) (renameCosted B (liftRename rho))
      (rename_certificate_run p rho) (rename_certificate_run q (liftRename rho))
  | ApplicationRule t u A B p q => fun rho => build6 ApplicationRule
      (renameCosted t rho) (renameCosted u rho) (renameCosted A rho) (renameCosted B (liftRename rho))
      (rename_certificate_run p rho) (rename_certificate_run q rho)
  | ConversionRule t A B a p q e => fun rho => build6 (fun t A B p q e =>ConversionRule t A B a p q e)
      (renameCosted t rho) (renameCosted A rho) (renameCosted B rho)
      (rename_certificate_run p rho) (rename_certificate_run q rho) (rename_equality_run e rho)
  end rho.

Lemma lift_rename_value n m (rho:Fin n->Fin m*nat) f :
  (forall i,fst(rho i)=f i) -> forall i,fst(liftRename rho i)=weak f i.
Proof.
  intros H i;dependent elimination i as [fzero|fsucc j];cbn [liftRename weak fin_match].
  - reflexivity.
  - cbn;destruct(rho j)eqn:E;cbn;specialize(H j);rewrite E in H;cbn in H.
    now f_equal.
Qed.
Lemma term_rename_value n (t:Term nat n) m rho f :
  (forall i,fst(rho i)=f i) -> fst(@renameCosted n t m rho)=rename f t.
Proof. intro H;rewrite renameCosted_correct;apply rename_ext;exact H. Qed.

Theorem rename_step_value n (p:StepCode n) : forall m rho f,
  (forall i,fst(rho i)=f i) -> fst(@rename_step_run n p m rho)=rename_step p f.
Proof.
  induction p;intros m rho f H;cbn [rename_step_run rename_step build2 build3 fst];
    f_equal;eauto using term_rename_value,lift_rename_value.
Qed.
Theorem rename_equality_value n (p:EqualityCode n) : forall m rho f,
  (forall i,fst(rho i)=f i) -> fst(@rename_equality_run n p m rho)=rename_equality p f.
Proof.
  induction p;intros m rho f H;cbn [rename_equality_run rename_equality build1 build2 fst];
    f_equal;eauto using term_rename_value,rename_step_value.
Qed.
Theorem rename_certificate_value n (p:Certificate n) : forall m rho f,
  (forall i,fst(rho i)=f i) -> fst(@rename_certificate_run n p m rho)=rename_certificate p f.
Proof.
  induction p;intros m rho g H;
    cbn [rename_certificate_run rename_certificate build2 build4 build5 build6 fst];
    f_equal;eauto using term_rename_value,rename_equality_value,lift_rename_value.
Qed.

Lemma term_rename_work n (t:Term nat n) m rho F C :
  (forall i,snd(rho i)<=F) -> F+nodes t<=C ->
  snd(@renameCosted n t m rho)<=C*nodes t.
Proof. intros HR HC;pose proof (renameCosted_bound t m rho F HR);nia. Qed.

Ltac renaming_term_work rho F C HR := repeat match goal with
  | |- context [@snd ?Ty nat (@renameCosted ?n ?t ?m ?r)] =>
    let z:=fresh "z" in let E:=fresh "E" in let H:=fresh "HT" in
    remember (@snd Ty nat (@renameCosted n t m r)) as z eqn:E;
    assert (H:z<=C*nodes t) by
      (subst z;first
        [solve [apply term_rename_work with(F:=F);[exact HR|lia]]
        |solve [apply term_rename_work with(F:=S F);[apply liftRename_bound;exact HR|lia]]])
  end.

Theorem rename_step_work n (p:StepCode n) : forall m rho F C,
  (forall i,snd(rho i)<=F) -> F+step_mass p<=C ->
  snd(@rename_step_run n p m rho)<=8*C*step_mass p.
Proof.
  induction p;intros m rho F C HR HC;cbn [step_mass] in HC|-*.
  all: try specialize (IHp m rho F C HR ltac:(lia)).
  all: try specialize (IHp (S m) (liftRename rho) (S F) C (liftRename_bound rho F HR) ltac:(lia)).
  all: cbn [rename_step_run build2 build3 snd].
  all: renaming_term_work rho F C HR.
  all: nia.
Qed.
Theorem rename_equality_work n (p:EqualityCode n) : forall m rho F C,
  (forall i,snd(rho i)<=F) -> F+equality_mass p<=C ->
  snd(@rename_equality_run n p m rho)<=8*C*equality_mass p.
Proof.
  induction p as [t|p|p IHp|p IHp q IHq];intros m rho F C HR HC;cbn [equality_mass] in HC|-*.
  all: try specialize (IHp m rho F C HR ltac:(lia)).
  all: try specialize (IHq m rho F C HR ltac:(lia)).
  all: cbn [rename_equality_run build1 build2 snd];renaming_term_work rho F C HR;try nia.
  pose proof (rename_step_work _ p m rho F C HR ltac:(lia));nia.
Qed.
Theorem rename_certificate_work n (p:Certificate n) : forall m rho F C,
  (forall i,snd(rho i)<=F) -> F+certificate_mass p<=C ->
  snd(@rename_certificate_run n p m rho)<=8*C*certificate_mass p.
Proof.
  induction p;intros m rho F C HR HC;cbn [certificate_mass] in HC|-*.
  all: try specialize (IHp1 m rho F C HR ltac:(lia)).
  all: try specialize (IHp2 m rho F C HR ltac:(lia)).
  all: try specialize (IHp2 (S m) (liftRename rho) (S F) C (liftRename_bound rho F HR) ltac:(lia)).
  all: cbn [rename_certificate_run build2 build4 build5 build6 snd];renaming_term_work rho F C HR.
  all: try match goal with H : forall i,snd (?f i)<=_ |- context [snd(?f ?i)] =>
    pose proof (H i) end.
  all: try nia.
  pose proof (rename_equality_work _ e m rho F C HR ltac:(lia));nia.
Qed.

End CertificateTraversalCost.
Print Assumptions CertificateTraversalCost.rename_certificate_value.
Print Assumptions CertificateTraversalCost.rename_certificate_work.
