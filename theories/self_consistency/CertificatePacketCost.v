(** Raw executable forms of the compiler's checked packet operations.
    The proof-carrying wrappers agree with these forms; all computations on
    their implicit annotations are made explicit here and charged. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass CertificatePackets
  CertificateRenaming CertificateSubstitution CertificateEqualityOperations
  CertificateTraversalCost CertificateSubstitutionCost CertificateSubstitutionWork CertificateLookupCost.

Module CertificatePacketCost.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass CertificatePackets.CertificatePackets
  CertificateRenaming.CertificateRenaming CertificateSubstitution.CertificateSubstitution
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificateTraversalCost.CertificateTraversalCost CertificateSubstitutionCost.CertificateSubstitutionCost
  CertificateSubstitutionWork.CertificateSubstitutionWork CertificateLookupCost.CertificateLookupCost.

Definition substitution_data {n} (G:Ctx nat n) (p:Certificate(S n)) q u :=
  replace_certificate p (fin_match u (fun i=>var i))
    (fin_match q (fun i=>VariableRule i(G!!i))).
Definition substitution_run {n} (G:Ctx nat n) (p:Certificate(S n)) q u :=
  replace_certificate_run p (fin_match (u,1) (fun i=>(var i,1)))
    (fin_match (q,1) (fun i=>variable_run G i)).
Theorem substitution_value n (G:Ctx nat n) p q u :
  fst(substitution_run G p q u)=substitution_data G p q u.
Proof.
  apply replace_certificate_value;intro i;dependent elimination i as [fzero|fsucc j];
    try reflexivity;change(fst(variable_run G j)=VariableRule j(G!!j));apply variable_value.
Qed.
Theorem substitution_packet_data n G A t T u
    (p:@CertificateFor(S n)(G&A)t T) (q:CertificateFor G u A) :
  raw(substitution_certificate p q)=substitution_data G (raw p)(raw q)u.
Proof. reflexivity. Qed.

Definition binder_atom {n} (A A':Term nat n) a (pA:Certificate n) (e:EqualityCode n) :=
  ConversionRule (var fzero) (shift A') (shift A) a
    (VariableRule fzero (shift A')) (rename_certificate pA fsucc)
    (rename_equality (Symmetry e) fsucc).
Definition binder_data {n} (G:Ctx nat n) A A' a pA e (p:Certificate(S n)) :=
  replace_certificate p (fun i=>var i)
    (fin_match (binder_atom A A' a pA e) (fun i=>VariableRule (fsucc i)((G&A')!!fsucc i))).
Definition binder_run {n} (G:Ctx nat n) A A' a pA e (p:Certificate(S n)) :=
  let ar:=shiftCosted A in let ar':=shiftCosted A' in
  let pr:=rename_certificate_run pA (fun k=>(fsucc k,1)) in
  let er:=rename_equality_run (Symmetry e) (fun k=>(fsucc k,1)) in
  let z:=ConversionRule (var fzero) (fst ar') (fst ar) a
    (VariableRule fzero (fst ar')) (fst pr) (fst er) in
  let r:=replace_certificate_run p (fun i=>(var i,1))
    (fin_match (z,1) (fun i=>variable_run (G&A') (fsucc i))) in
  (fst r,5+snd ar+snd ar'+snd pr+snd er+snd r).
Theorem binder_value n (G:Ctx nat n) A A' a pA e p :
  fst(binder_run G A A' a pA e p)=binder_data G A A' a pA e p.
Proof.
  unfold binder_run,binder_data,binder_atom;cbn [fst].
  rewrite !shiftCosted_correct,
    (rename_certificate_value n pA (S n) (fun k=>(fsucc k,1)) fsucc (fun _=>eq_refl)),
    (rename_equality_value n (Symmetry e) (S n) (fun k=>(fsucc k,1)) fsucc (fun _=>eq_refl)).
  apply replace_certificate_value;intro i;try reflexivity.
  dependent elimination i as [fzero|fsucc j];[reflexivity|].
  change(fst(variable_run (G&A')(fsucc j))=VariableRule(fsucc j)((G&A')!!fsucc j));apply variable_value.
Qed.
Theorem binder_packet_data n G A A' a t T (pA:@CertificateFor n G A (𝓤 a)) e (HE:witnessed e A A')
    (p:CertificateFor(G&A)t T) :
  raw(binder_certificate pA e HE p)=binder_data G A A' a (raw pA) e (raw p).
Proof. reflexivity. Qed.

Lemma variables_environment n (G:Ctx nat n) :
  certificate_environment (variable_run G) (1+context_mass G) (4*(context_mass G+1)^3).
Proof.
  intro i;split;[rewrite variable_value;cbn [certificate_mass];pose proof(lookup_nodes _ G i);lia|apply variable_work].
Qed.
Theorem substitution_work_bound n (G:Ctx nat n) p q u :
  snd(substitution_run G p q u)<=substitution_work (certificate_mass p) (S(nodes u)) 1
    (certificate_mass q+context_mass G+1) (4*(context_mass G+1)^3).
Proof.
  unfold substitution_run;apply replace_certificate_work;[lia|lia| |].
  - intro i;dependent elimination i as [fzero|fsucc j];cbn [fin_match nodes fst snd];lia.
  - intro i;dependent elimination i as [fzero|fsucc j].
    + cbn [fin_match fst snd];split;[lia|cbn [Nat.pow];nia].
    + change(certificate_mass(fst(variable_run G j))<=certificate_mass q+context_mass G+1 /\
        snd(variable_run G j)<=4*(context_mass G+1)^3).
      destruct(variables_environment _ G j);split;[lia|assumption].
Qed.

Definition binder_setup_work {n} (A A':Term nat n) (pA:Certificate n) (e:EqualityCode n) :=
  5+nodes A*(1+nodes A)+nodes A'*(1+nodes A')+
    8*(1+certificate_mass pA)*certificate_mass pA+
    8*(1+equality_mass(Symmetry e))*equality_mass(Symmetry e).

Theorem binder_work_bound n (G:Ctx nat n) A A' a pA e p :
  snd(binder_run G A A' a pA e p)<=binder_setup_work A A' pA e+
    substitution_work (certificate_mass p) 1 1
      (certificate_mass(binder_atom A A' a pA e)+context_mass(G&A')+1)
      (4*(context_mass(G&A')+1)^3).
Proof.
  pose proof(shift_work _ A)as HA;pose proof(shift_work _ A')as HA'.
  pose proof(rename_certificate_work n pA (S n) (fun k=>(fsucc k,1))
    1 (1+certificate_mass pA) (fun _=>Nat.le_refl 1)(Nat.le_refl _))as HP.
  pose proof(rename_equality_work n (Symmetry e) (S n) (fun k=>(fsucc k,1))
    1 (1+equality_mass(Symmetry e)) (fun _=>Nat.le_refl 1)(Nat.le_refl _))as HE.
  assert (HR : snd(replace_certificate_run p (fun i=>(var i,1))
    (fin_match (binder_atom A A' a pA e,1) (fun i=>variable_run(G&A')(fsucc i))))<=
    substitution_work (certificate_mass p) 1 1
      (certificate_mass(binder_atom A A' a pA e)+context_mass(G&A')+1)
      (4*(context_mass(G&A')+1)^3)).
  { apply replace_certificate_work;[lia|lia|intro i;split;reflexivity|].
    intro i;dependent elimination i as [fzero|fsucc j].
    - cbn [fin_match fst snd];split;[lia|cbn [Nat.pow];nia].
    - change (certificate_mass(fst(variable_run(G&A')(fsucc j)))<=
        certificate_mass(binder_atom A A' a pA e)+context_mass(G&A')+1 /\
        snd(variable_run(G&A')(fsucc j))<=4*(context_mass(G&A')+1)^3).
      destruct(variables_environment _ (G&A')(fsucc j));split;[lia|assumption]. }
  unfold binder_run;cbn [snd].
  rewrite !shiftCosted_correct,
    (rename_certificate_value n pA (S n) (fun k=>(fsucc k,1)) fsucc (fun _=>eq_refl)),
    (rename_equality_value n (Symmetry e) (S n) (fun k=>(fsucc k,1)) fsucc (fun _=>eq_refl)).
  fold (binder_atom A A' a pA e);unfold binder_setup_work;lia.
Qed.

End CertificatePacketCost.
Print Assumptions CertificatePacketCost.substitution_value.
Print Assumptions CertificatePacketCost.binder_value.
Print Assumptions CertificatePacketCost.binder_packet_data.
Print Assumptions CertificatePacketCost.substitution_work_bound.
Print Assumptions CertificatePacketCost.binder_work_bound.
