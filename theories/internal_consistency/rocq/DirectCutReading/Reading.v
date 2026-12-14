(** Direct, proof-relative transfer for an arbitrary closed relativization.
    The finite range agreement below uses only the individual genuine
    rule instances; it does not call the closed witness or its typing proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWindow Require Import Window Ground Ladder Replay Sequent Sheet Ports
  Proposition Fold Specialize Observer Search Use.
Import Core CommonCodes ListNotations.

Section Direct.
Variables (cut phi : E.formula).
Let target := S.relativize cut phi.
Variable closed : Scope.formula_scope 0 target.
Variable d : A.derives [] target.
Definition occurrences := Sheet.compile [] target d.
Definition names := labels occurrences.
Definition wires := layout occurrences 0.
Definition classifier := Specialize.K names wires.
Definition witness : built ε classifier := compiled occurrences.
Lemma root : sentence (label names 0) = target.
Proof.
  transitivity (sentence ([],target)).
  - f_equal; apply (head occurrences names 0).
    intros i q member; exact (nth_error_nth _ _ fallback member).
  - apply no_added_binder, closed.
Qed.
Definition specialize levels (paid : reads levels zero_env (ledger names wires)) :
  built ε (Arrow classifier (truth (eval levels zero_env target))).
Proof. rewrite <- root. exact (port levels names wires paid). Defined.
End Direct.

Theorem common_reading (em : forall P:Prop, P \/ ~P) cut phi names wires
    (laws : writable names wires) floor :
  exists levels, Forall (Nat.le floor) levels /\ reads levels zero_env (ledger names wires) /\
    (eval levels zero_env (S.relativize cut phi) = true <-> E.holds zero_env (S.relativize cut phi)).
Proof.
  pose (qs :=
    [(ledger names wires, zero_env); (S.relativize cut phi, zero_env)]).
  destruct (finite_cover em (height qs) qs floor (tall qs)) as [levels [_ [large exact]]].
  exists levels; split; [exact large|]; split.
  - apply (proj2 (exact _ (or_introl eq_refl))), lawful; assumption.
  - exact (exact _ (or_intror (or_introl eq_refl))).
Qed.

Corollary tower_reading (em : forall P:Prop, P \/ ~P) phi names wires (laws : writable names wires) floor :
  exists levels, Forall (Nat.le floor) levels /\ reads levels zero_env (ledger names wires) /\
    (eval levels zero_env (S.relativize D.domain phi) = true <-> E.holds zero_env phi).
Proof.
  destruct (@common_reading em D.domain phi names wires laws floor) as [levels [large [paid truth]]].
  exists levels; split; [exact large|]; split; [exact paid|].
  exact (iff_trans truth (ordinary phi zero_env)).
Qed.
Print Assumptions witness.
Print Assumptions specialize.
Print Assumptions tower_reading.

Theorem from_tower (em : forall P:Prop, P \/ ~P) phi
    (closed : Scope.formula_scope 0 (S.relativize D.domain phi))
    (d : A.derives [] (S.relativize D.domain phi)) floor :
  let K := @classifier D.domain phi d in
  inhabited (built ε K) /\ exists levels,
    Forall (Nat.le floor) levels /\
    (eval levels zero_env (S.relativize D.domain phi) = true <-> E.holds zero_env phi) /\
    inhabited (built ε (Arrow K (truth (eval levels zero_env (S.relativize D.domain phi))))).
Proof.
  cbn zeta; split; [constructor; exact (@witness D.domain phi d)|].
  destruct (@tower_reading em phi _ _ (public (@occurrences D.domain phi d)) floor)
    as [levels [large [paid agreement]]].
  exists levels; split; [exact large|]; split; [exact agreement|constructor].
  exact (@specialize D.domain phi closed d levels paid).
Qed.
Print Assumptions from_tower.
