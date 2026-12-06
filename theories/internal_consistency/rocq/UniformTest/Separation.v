(** Two chronological base-H lines, with separation followed by genuine
    generalization. The R branch proof exhibits the first code as the empty
    subset, at every valuation and in each of the two domains. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode.
From UniformLogic Require Branch Replay.
From UniformTest Require Order Ordinal.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Local Definition z := H.Var 0.
Local Definition impossible := H.Not (H.Eq z z).
Definition instance := Theories.separation_formula z impossible.
Definition claim := H.All instance.
Definition lines := Hilbert.gen_certificate (Hilbert.ax_certificate (Theories.HSep z impossible) instance) instance.

Lemma accepted : Theories.check_proof Theories.TH lines claim = true.
Proof. exact eq_refl. Qed.
Lemma numerical : ProofCode.check_code_for Theories.TH claim
    (ProofCode.encode_packet_code (ProofCode.Packet Theories.TH claim lines)) = true.
Proof. rewrite ProofCode.check_code_encode; exact accepted. Qed.

Theorem write {n} s G (env : nat -> term n) :
 derives G (Branch.translate (Ordinal.interpretation s) env instance).
Proof.
  unfold instance, Theories.separation_formula.
  apply (Ordinal.ex_at s G env _ (numeral (Order.start s))).
  - exact (Order.domain_name G s 0).
  - apply universal_intro, implication_intro.
    cbn [impossible z H.ren H.up_ren H.ren_term Theories.mem H.Iff H.And Branch.translate
      Ordinal.interpretation Branch.atom Branch.bind Ordinal.push Ordinal.atomic Ordinal.read].
    rewrite FiniteFold.rename_numeral. apply Ordinal.both.
    + apply implication_intro, source_ex_falso.
      eapply implication_elim; [apply Order.first_empty; apply Branch.under,Branch.here|apply Branch.here].
    + apply implication_intro, source_ex_falso.
      eapply implication_elim; [apply Branch.here|apply implication_intro, implication_intro].
      eapply implication_elim; [apply Branch.here|apply equality_refl].
Qed.

Theorem replay s n (env : nat -> term n) G :
 derives G (Branch.translate (Branch.mix s (Ordinal.interpretation false) (Ordinal.interpretation true)) env claim).
Proof.
 apply (Replay.checked (Theories.axiom_formula Theories.TH) s _ _ lines _ n env G accepted);
 apply write.
Qed.
Print Assumptions accepted.
Print Assumptions numerical.
Print Assumptions replay.
