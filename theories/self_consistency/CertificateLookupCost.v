(** Linked-context lookup executes every enclosing annotated shift. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass.

Module CertificateLookupCost.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass.

Fixpoint lookup_run {n} (G:Ctx nat n) : Fin n->Term nat n*nat :=
  match G in Ctx _ k return Fin k->Term nat k*nat with
  | ε => fun i=>match i with end
  | G & A => fun i=>fin_match
      (fun _ : unit=>let ar:=shiftCosted A in(fst ar,1+snd ar))
      (fun j _=>let gr:=lookup_run G j in let ar:=shiftCosted(fst gr) in
        (fst ar,1+snd gr+snd ar)) i tt
  end.
Theorem lookup_value n (G:Ctx nat n) : forall i,fst(lookup_run G i)=G!!i.
Proof.
  induction G;intro i;[dependent elimination i|].
  dependent elimination i as [fzero|fsucc j].
  - change(fst(shiftCosted t)=shift t);apply shiftCosted_correct.
  - change(fst(shiftCosted(fst(lookup_run G j)))=shift(G!!j));
      rewrite shiftCosted_correct,IHG;reflexivity.
Qed.
Lemma shift_work n (t:Term nat n) : snd(shiftCosted t)<=nodes t*(1+nodes t).
Proof. apply renameCosted_bound with(F:=1);intro;reflexivity. Qed.

Theorem lookup_work n (G:Ctx nat n) : forall M i,context_mass G<=M ->
  snd(lookup_run G i)<=2*(M+1)^2*context_mass G.
Proof.
  induction G;intros M i HM;[dependent elimination i|].
  cbn [context_mass] in HM|-*;dependent elimination i as [fzero|fsucc j].
  - change(1+snd(shiftCosted t)<=2*(M+1)^2*S(context_mass G+nodes t)).
    pose proof(shift_work _ t);cbn [Nat.pow];nia.
  - change(1+snd(lookup_run G j)+snd(shiftCosted(fst(lookup_run G j)))<=
      2*(M+1)^2*S(context_mass G+nodes t)).
    specialize(IHG M j ltac:(lia));pose proof(shift_work _ (fst(lookup_run G j)))as HS.
    rewrite lookup_value in HS;pose proof(lookup_nodes _ G j)as HN.
    assert(HS' : snd(shiftCosted(fst(lookup_run G j)))<=(M+1)^2).
    { rewrite lookup_value;eapply Nat.le_trans;[exact HS|cbn [Nat.pow];nia]. }
    assert(1<=(M+1)^2)by(cbn [Nat.pow];nia);nia.
Qed.
Definition variable_run {n} (G:Ctx nat n) i :=let r:=lookup_run G i in(VariableRule i(fst r),1+snd r).
Theorem variable_value n (G:Ctx nat n) i : fst(variable_run G i)=VariableRule i(G!!i).
Proof. unfold variable_run;cbn [fst];rewrite lookup_value;reflexivity. Qed.
Theorem variable_work n (G:Ctx nat n) i : snd(variable_run G i)<=4*(context_mass G+1)^3.
Proof.
  unfold variable_run;cbn [snd];pose proof(lookup_work _ G (context_mass G) i (Nat.le_refl _));
    cbn [Nat.pow]in *;nia.
Qed.

End CertificateLookupCost.
Print Assumptions CertificateLookupCost.lookup_value.
Print Assumptions CertificateLookupCost.variable_work.
