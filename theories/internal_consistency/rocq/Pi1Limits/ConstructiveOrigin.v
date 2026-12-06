(** Recover an H proof from an arbitrary R proof of the actual diagram
    sentence, using answer-relative completeness at the same margin. *)
From Hw Require Import Theories Hilbert CertifiedProofSearch FullNATInterpretation.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.

From FiniteReflection Require Inference Reading.
From CutTransfer Require Prefix Transfer.
From Pi1Limits Require ExplodingH RelativeRecovery.
Import FirstOrder FunctionalSyntax.
Unset Implicit Arguments.
Definition written b p:=@derives 0 nil(Reading.close(Prefix.stage b)p).

Theorem from_diagram p (wf:formula_wf TH p=true)(closed_p:Hw.Syntax.closed p=true)
 g (auth:Inference.genuine g)
 (proof:@FunctionalSyntax.derives 0 nil (Reading.close g p)):
 Provable TH p.
Proof.
 apply(ExplodingH.completeness p wf closed_p);intros B M hm v.
 exact(RelativeRecovery.from_r B M v g p auth hm proof).
Qed.
Theorem h_exact p (wf:formula_wf TH p=true)(closed_p:Hw.Syntax.closed p=true):
 (exists b,written b p) <-> Provable TH p.
Proof.
 split.
 - intros [b proof];exact(from_diagram p wf closed_p (Prefix.stage b)(Prefix.genuine b)proof).
 - intro proof;pose(packet:=certified_single_proof proof).
   destruct(Inference.certified _ _ (certificate_ok packet))as [auth replay].
   destruct(Prefix.covers _ auth)as [b covered];exists b.
   apply universal_intro,universal_intro,universal_intro,implication_intro.
   apply replay,covered,here_rule.
Qed.
Definition recompile p (wf:formula_wf TH p=true)(closed_p:Hw.Syntax.closed p=true)
 b (proof:written b p):Transfer.family p.
Proof.
 pose(packet:=certified_single_proof(from_diagram p wf closed_p (Prefix.stage b)(Prefix.genuine b)proof)).
 exact(@Transfer.from_certificate (certificate packet) p (certificate_ok packet)).
Defined.
Print Assumptions from_diagram.
Print Assumptions h_exact.
Print Assumptions recompile.
