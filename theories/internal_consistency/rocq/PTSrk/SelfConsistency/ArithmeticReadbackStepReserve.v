(** One caller-chosen affine rate pays for substitution, WeakTarget and
    total raw replacement. The rate dominates the corresponding local cost;
    output code budgets and the surviving reserve are derived, not assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticMultiplicationOrder
 ArithmeticReplacementCodeBudget ArithmeticSubstitutionCodeSetup ArithmeticSubstitutionCodeEnvelope
 ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetCodeSyntax ArithmeticWeakTargetCodeEnvelope
 ArithmeticReadbackRawReserve ArithmeticReadbackReplacementReserve
 ArithmeticRawEnvelopeCapacities ArithmeticEnvironmentNodesSetup ArithmeticEnvironmentCodeSyntax
 ArithmeticReplacementCodeSyntax ArithmeticReservedRawOperations.
Module ArithmeticReadbackStepReserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition kept r C e k:=ArithmeticReadbackRawReserve.reserve r (Succ e) k C.
Definition result r C e h u:=And (kept r C e h) (envelope e u).
Lemma kept_rename r C e k f : rename_formula f (kept r C e k)=kept (rename_term f r) (rename_term f C) (rename_term f e) (rename_term f k).
Proof. reflexivity. Qed.
Lemma kept_subst r C e k f : subst_formula f (kept r C e k)=kept (subst_term f r) (subst_term f C) (subst_term f e) (subst_term f k).
Proof. reflexivity. Qed.
Lemma result_rename r C e h u f : rename_formula f (result r C e h u)=result (rename_term f r) (rename_term f C) (rename_term f e) (rename_term f h) (rename_term f u).
Proof. unfold result;cbn [rename_formula];rewrite kept_rename,envelope_rename;reflexivity. Qed.
Lemma result_subst r C e h u f : subst_formula f (result r C e h u)=result (subst_term f r) (subst_term f C) (subst_term f e) (subst_term f h) (subst_term f u).
Proof. reflexivity. Qed.
Definition advance G r c S C e s k h
 (RC:derives G (Le (ArithmeticReadbackRawReserve.replacement_rate c S) r))
 (HS:derives G (Le s S)) (HK:derives G (Le (Succ h) k))
 (HR:derives G (kept r C e k)) :
 derives G (kept r C (ArithmeticReplacementCodeBudget.budget c e s) h).
Proof.
 eapply ArithmeticReadbackRawReserve.code_update;[apply reflexive| |exact HK|exact HR].
 eapply transitive;[apply successor_monotone,ArithmeticMultiplicationOrder.right_monotone;exact HS|exact RC].
Defined.
Definition output_budget G r c S C e s k h
 (RC:derives G (Le (ArithmeticReadbackRawReserve.replacement_rate c S) r))
 (HS:derives G (Le s S)) (HK:derives G (Le (Succ h) k))
 (HR:derives G (kept r C e k)) : derives G (Le (ArithmeticReplacementCodeBudget.budget c e s) C).
Proof. apply ArithmeticCallBounds.forget_successor.
 exact (ArithmeticReadbackRawReserve.current G r _ h C (advance G r c S C e s k h RC HS HK HR)). Defined.
Definition substitution G r W R N H K S C t n a u b s e k h
 (HM:derives G (ArithmeticSubstitutionCodeSetup.models W R N H K S C))
 (HT:derives G (ArithmeticTermNodesProgram.fact N H t s))
 (HA:derives G (ArithmeticTermNodesProgram.fact N H a b))
 (ST:derives G (fact R (Succ W) Scope [Succ n;t]))
 (SA:derives G (fact R (Succ W) Scope [n;a]))
 (HF:derives G (fact R (Succ W) Substitute [Zero;a;t;u]))
 (BN:derives G (Le (Add n s) K)) (BS:derives G (Le s S)) (BA:derives G (Le b S))
 (RC:derives G (Le (ArithmeticReadbackRawReserve.replacement_rate (ArithmeticSubstitutionCodeSetup.cost K S) S) r))
 (HK:derives G (Le (Succ h) k)) (HR:derives G (kept r C e k))
 (ET:derives G (envelope e t)) (EA:derives G (envelope e a)) :
 derives G (result r C (ArithmeticSubstitutionCodeSetup.budget K S e s) h u).
Proof.
 pose proof (advance G r (ArithmeticSubstitutionCodeSetup.cost K S) S C e s k h RC BS HK HR) as KR.
 pose proof (output_budget G r (ArithmeticSubstitutionCodeSetup.cost K S) S C e s k h RC BS HK HR) as BC.
 pose proof (ArithmeticWeakTargetCodeSetup.budget_monotone G K b S e s s BA (reflexive G s)) as BE.
 apply and_intro;[exact KR|].
 eapply enlarge;[exact BE|].
 eapply ArithmeticSubstitutionCodeEnvelope.bound;
 [exact (ArithmeticWeakTargetCodeSetup.narrow G W R N H K S C b HM BA)|exact HT|exact HA|exact ST|exact SA|exact HF|exact BN| |exact ET|exact EA].
 eapply transitive;[exact BE|exact BC].
Defined.
Definition weak_step G r W R V T N H K S C t n d u s e k h
 (HM:derives G (ArithmeticWeakTargetCodeSetup.models W R V T N H K S C))
 (HT:derives G (ArithmeticTermNodesProgram.fact N H t s))
 (ST:derives G (fact R (Succ W) Scope [n;t]))
 (HF:derives G (ArithmeticWeakTargetCodeSyntax.weak V T n t d u))
 (BN:derives G (Le (Add n s) K)) (BS:derives G (Le s S))
 (RC:derives G (Le (ArithmeticReadbackRawReserve.replacement_rate (ArithmeticSubstitutionCodeSetup.cost K S) S) r))
 (HK:derives G (Le (Succ h) k)) (HR:derives G (kept r C e k))
 (ET:derives G (envelope e t)) :
 derives G (result r C (ArithmeticSubstitutionCodeSetup.budget K S e s) h u).
Proof.
 apply and_intro;[exact (advance G r (ArithmeticSubstitutionCodeSetup.cost K S) S C e s k h RC BS HK HR)|].
 eapply ArithmeticWeakTargetCodeEnvelope.bound;[exact HM|exact HT|exact ST|exact HF|exact BN|exact BS| |exact ET].
 exact (output_budget G r (ArithmeticSubstitutionCodeSetup.cost K S) S C e s k h RC BS HK HR).
Defined.
Definition replacement G r B K L C R T U H A Q S n l E t e s k h
 (HM:derives G (ArithmeticRawEnvelopeCapacities.models B K L C R T U H A Q))
 (HE:derives G (ArithmeticEnvironmentCodeSyntax.scoped (ArithmeticRawEnvelopeCapacities.instance B K L C R T H A) n l E))
 (HT:derives G (fact R (Succ (ArithmeticRawEnvelopeCapacities.syntax_limit B K L C)) Scope [l;t]))
 (HL:derives G (ArithmeticEnvironmentNodesSetup.listed (ArithmeticRawEnvelopeCapacities.instance B K L C R T H A) E))
 (HN:derives G (ArithmeticReplacementCodeSyntax.count (ArithmeticRawEnvelopeCapacities.instance B K L C R T H A) t s))
 (BN:derives G (Le (Add n s) K)) (BL:derives G (Le (Add l s) L))
 (BS:derives G (Le s S))
 (RC:derives G (Le (ArithmeticReadbackRawReserve.replacement_rate (ArithmeticReadbackReplacementReserve.cost B K L) S) r))
 (HK:derives G (Le (Succ h) k)) (HR:derives G (kept r C e k))
 (BE:derives G (envelope e E)) (BT:derives G (envelope e t)) :
 derives G (And (kept r C (ArithmeticReservedRawOperations.exponent B K L e s) h)
  (ArithmeticReservedRawOperations.certificate B K L C R U n E t e s)).
Proof.
 apply and_intro;[exact (advance G r (ArithmeticReadbackReplacementReserve.cost B K L) S C e s k h RC BS HK HR)|].
 eapply ArithmeticReservedRawOperations.total;[exact HM|exact HE|exact HT|exact HL|exact HN| |exact BE|exact BT].
 apply and_intro;[exact BN|apply and_intro;[exact BL|]].
 exact (output_budget G r (ArithmeticReadbackReplacementReserve.cost B K L) S C e s k h RC BS HK HR).
Defined.
End ArithmeticReadbackStepReserve.
Print Assumptions ArithmeticReadbackStepReserve.substitution.
Print Assumptions ArithmeticReadbackStepReserve.weak_step.
Print Assumptions ArithmeticReadbackStepReserve.replacement.
