(** Actual EA preservation of bounded original clauses. Their head bound is
    obtained from the supplied literal table digit, not assumed globally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTraceSyntax
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticDomainDeductions ArithmeticRowValidity
  ArithmeticEarlierValidity ArithmeticQuantifierBlocks ArithmeticClauseInvariant ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticDigitCertificates.
Module ArithmeticBoundedClauseInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticRowValidity.ArithmeticRowValidity ArithmeticEarlierValidity.ArithmeticEarlierValidity
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticDigitCertificates.ArithmeticDigitCertificates.
Definition body_apply G I V c T b i (HP:derives G (prior I T b i))
  (HL:derives G (guarded_law I V c)) (HB:derives G (functional (clause_body c T b i)))
  (HV:derives G (Le T V)) : derives G (valid I T b i).
Proof.
  eapply ArithmeticRowValidity.introduce;[eapply and_left;exact HB|].
  eapply imp_elim.
  - eapply imp_elim.
    + eapply imp_elim;[exact HL|eapply and_left;eapply and_right;exact HB].
    + eapply values_from_earlier;[exact HP|eapply and_right;eapply and_right;exact HB].
  - eapply ArithmeticOrderDeductions.transitive;[|exact HV].
    eapply and_right;eapply bounded_certificate;eapply and_left;exact HB.
Defined.
Definition clause_apply G I V c T b i (HP:derives G (prior I T b i))
  (HL:derives G (clause_law I V c)) (HC:derives G (certificate c V T b i))
  (HV:derives G (Le T V)) : derives G (valid I T b i).
Proof.
  pose proof (fresh (local_count c) V G _ HL) as Hlaw.
  pose proof (push (local_count c) V G _ HP) as Hprior.
  pose proof (push (local_count c) V G _ HV) as Hbound.
  unfold raise in Hprior;rewrite prior_rename in Hprior.
  eapply eliminate;[|exact HC].
  unfold raise;rewrite valid_rename.
  eapply body_apply;[apply under;exact Hprior|apply under;exact Hlaw|apply here|apply under;exact Hbound].
Defined.
Definition program_apply P : forall G I V T b i,
  derives G (prior I T b i)->derives G (program_law I V P)->
  derives G (certificates P V T b i)->derives G (Le T V)->derives G (valid I T b i).
Proof.
  induction P as [|c P IH];intros G I V T b i HP HL HC HV.
  - apply false_elim;exact HC.
  - eapply or_elim;[exact HC| |].
    + eapply clause_apply;[apply under;exact HP|apply under;eapply and_left;exact HL|apply here|apply under;exact HV].
    + eapply IH;[apply under;exact HP|apply under;eapply and_right;exact HL|apply here|apply under;exact HV].
Defined.
End ArithmeticBoundedClauseInvariant.
Print Assumptions ArithmeticBoundedClauseInvariant.clause_apply.
Print Assumptions ArithmeticBoundedClauseInvariant.program_apply.
