(** Consume one recursion unit to construct raw replacement in the SAME
    fixed models. Its precise affine output exponent still satisfies the
    shared geometric reserve. No successful replacement is an input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticEnvironmentNodesSetup ArithmeticEnvironmentCodeSyntax
 ArithmeticReplacementCodeBudget ArithmeticReplacementCodeSyntax ArithmeticReplacementCodeReserves
 ArithmeticRawEnvelopeCapacities ArithmeticReservedRawOperations ArithmeticReadbackRawReserve.
Module ArithmeticReadbackReplacementReserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRawEnvelopeCapacities.ArithmeticRawEnvelopeCapacities.

Definition cost B K L:=ArithmeticReplacementCodeBudget.lift_cost (Succ B) (Add K (Succ B)) L.
Definition rate B K L S:=ArithmeticReadbackRawReserve.replacement_rate (cost B K L) S.
Definition kept B K L S C e k:=ArithmeticReadbackRawReserve.reserve (rate B K L S) (Succ e) k C.
Definition result B K L C R U S n E t e s h:=And
 (kept B K L S C (ArithmeticReservedRawOperations.exponent B K L e s) h)
 (ArithmeticReservedRawOperations.certificate B K L C R U n E t e s).
Lemma kept_rename B K L S C e k f : rename_formula f (kept B K L S C e k)=kept
 (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f S) (rename_term f C) (rename_term f e) (rename_term f k).
Proof. reflexivity. Qed.
Lemma kept_subst B K L S C e k f : subst_formula f (kept B K L S C e k)=kept
 (subst_term f B) (subst_term f K) (subst_term f L) (subst_term f S) (subst_term f C) (subst_term f e) (subst_term f k).
Proof. reflexivity. Qed.
Lemma result_rename B K L C R U S n E t e s h f : rename_formula f (result B K L C R U S n E t e s h)=result
 (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C) (rename_term f R) (rename_term f U)
 (rename_term f S) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f e) (rename_term f s) (rename_term f h).
Proof. unfold result;cbn [rename_formula];rewrite kept_rename,ArithmeticReservedRawOperations.exponent_rename,ArithmeticReservedRawOperations.certificate_rename;reflexivity. Qed.
Definition advance G B K L S C e s k h
 (HS:derives G (Le s S)) (HK:derives G (Le (Succ h) k))
 (HR:derives G (kept B K L S C e k)) :
 derives G (kept B K L S C (ArithmeticReservedRawOperations.exponent B K L e s) h).
Proof. exact (ArithmeticReadbackRawReserve.replacement_update G (cost B K L) S s e k h C HS HK HR). Defined.
Definition output_budget G B K L S C e s k h
 (HS:derives G (Le s S)) (HK:derives G (Le (Succ h) k))
 (HR:derives G (kept B K L S C e k)) :
 derives G (Le (ArithmeticReservedRawOperations.exponent B K L e s) C).
Proof.
 apply ArithmeticCallBounds.forget_successor.
 exact (ArithmeticReadbackRawReserve.current G (rate B K L S)
 (Succ (ArithmeticReservedRawOperations.exponent B K L e s)) h C (advance G B K L S C e s k h HS HK HR)).
Defined.
Definition total G B K L C R T U H A Q S n l E t e s k h
 (HM:derives G (models B K L C R T U H A Q))
 (HE:derives G (ArithmeticEnvironmentCodeSyntax.scoped (instance B K L C R T H A) n l E))
 (HT:derives G (fact R (Succ (syntax_limit B K L C)) Scope [l;t]))
 (HL:derives G (ArithmeticEnvironmentNodesSetup.listed (instance B K L C R T H A) E))
 (HN:derives G (ArithmeticReplacementCodeSyntax.count (instance B K L C R T H A) t s))
 (BN:derives G (Le (Add n s) K)) (BL:derives G (Le (Add l s) L))
 (HS:derives G (Le s S)) (HK:derives G (Le (Succ h) k))
 (HR:derives G (kept B K L S C e k))
 (BE:derives G (ArithmeticPairEnvelope.envelope e E))
 (BT:derives G (ArithmeticPairEnvelope.envelope e t)) : derives G (result B K L C R U S n E t e s h).
Proof.
 apply and_intro;[exact (advance G B K L S C e s k h HS HK HR)|].
 eapply (ArithmeticReservedRawOperations.total G B K L C R T U H A Q n l E t e s);
 [exact HM|exact HE|exact HT|exact HL|exact HN| |exact BE|exact BT].
 apply and_intro;[exact BN|apply and_intro;[exact BL|]].
 exact (output_budget G B K L S C e s k h HS HK HR).
Defined.
End ArithmeticReadbackReplacementReserve.
Print Assumptions ArithmeticReadbackReplacementReserve.total.
