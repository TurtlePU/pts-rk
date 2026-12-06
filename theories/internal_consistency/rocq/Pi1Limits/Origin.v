(** The antecedent on the R side is an ordinary deduction of the exact
    three-parameter diagram sentence. It can use any intermediate formulas. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Import Theories Hilbert CertifiedProofSearch EAInterpretation HSetSemantics
 FullNATInterpretation EAHReverseTranslation CertifiedForwardTranslation.
From Robinson Require Import FiniteFold.
From FiniteReflection Require Reading Inference.
From CutTransfer Require Prefix Transfer.
From Pi1Limits Require TableRecovery.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Definition written p b:=@derives 0 [](Reading.close(Prefix.stage b)p).
Theorem from_h p (h:Provable TH p):exists first,forall b,first<=b -> written p b.
Proof.
 pose(packet:=certified_single_proof h).
 destruct(Inference.certified _ _ (certificate_ok packet))as [auth replay].
 destruct(Prefix.covers _ auth)as [first covers];exists first;intros b fit.
 apply universal_intro,universal_intro,universal_intro,implication_intro.
 apply replay,covers,(Prefix.weaken_index _ _ fit),here_rule.
Qed.
Theorem h_exact (classic:h_classical) p (wf:formula_wf TH p=true)(closed_p:Hw.Syntax.closed p=true):
 (exists b,written p b) <-> Provable TH p.
Proof.
 split;[intros [b pr];exact(TableRecovery.to_h classic b p wf closed_p pr)|].
 intro pr;destruct(from_h p pr)as [b h];exists b;apply h,le_n.
Qed.
Theorem to_cut (classic:h_classical) phi margin b (legal:pi1_pred_sentenceb phi=true)
 (r:written(full_nat_translation margin phi)b):Provable TEA(ea_superexp_translation phi).
Proof.
 assert(ok:full_nat_target_checked margin phi=Some(full_nat_translation margin phi))
    by (unfold full_nat_target_checked;now rewrite legal).
 destruct(full_nat_target_checked_language _ _ _ ok)as [wf cls].
 apply(h_ea_superexp_reverse classic margin phi legal),(TableRecovery.to_h classic b _ wf cls),r.
Qed.
Theorem cut_exact (classic:h_classical) phi (legal:pi1_pred_sentenceb phi=true):
 Provable TEA(ea_superexp_translation phi) <-> exists margin b,written(full_nat_translation margin phi)b.
Proof.
 split.
 - intro pr;destruct(ea_h_superexp_conservation classic phi legal pr)as [m h].
   destruct(from_h _ h)as [b later];exists m,b;apply later,le_n.
 - intros [m [b pr]];exact(to_cut classic phi m b legal pr).
Qed.
Theorem readback_criterion (classic:h_classical) phi (legal:pi1_pred_sentenceb phi=true):
 (forall m b,Transfer.closed_at(Transfer.classifier phi m b)->Provable TEA(ea_superexp_translation phi))
 <->
 (forall m b,Transfer.closed_at(Transfer.classifier phi m b)->
    exists margin stage,written(full_nat_translation margin phi)stage).
Proof. split;intros convert m b term;apply(cut_exact classic phi legal), (convert m b),term. Qed.
Print Assumptions from_h.
Print Assumptions h_exact.
Print Assumptions to_cut.
Print Assumptions cut_exact.
Print Assumptions readback_criterion.
