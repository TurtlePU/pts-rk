(** Actual scope, normality, typed entries and source lookup totality for
    single substitution, with the original source judgments and finite models. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironmentCompletion
 ArithmeticTypingShiftSetup ArithmeticTypedLiftSetup ArithmeticTypedLiftOperations ArithmeticTypedDestinationCarriers
 ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticTypedSingleOperations ArithmeticTypedSingleInput
 ArithmeticTypedSingleEntries ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentConstructors.
Module ArithmeticTypedSingleConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame.ArithmeticTypedSingleFrame.
Definition worker_export G H op xs (HM:derives G (conditions H))
 (HW:derives G (fact (ArithmeticHereditaryNormalSetup.worker_table (worker_source H)) (Succ (ArithmeticHereditaryNormalSetup.worker_bound (worker_source H)))
 (ArithmeticHereditaryProgram.slot op) xs)) : derives G
 (fact (ArithmeticHereditaryNormalSetup.worker_table (target H)) (Succ (ArithmeticHereditaryNormalSetup.worker_bound (target H))) (ArithmeticHereditaryProgram.slot op) xs).
Proof. exact (ArithmeticTypedDestinationCarriers.worker G (worker_source H) (target H) op xs
 (ArithmeticTypedLiftOperations.old_target_model G (lift_setup H) (models G H HM)) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) (models G H HM))
 (ArithmeticTypedLiftOperations.old_syntax_cover G (lift_setup H) (models G H HM)) (ArithmeticTypedLiftOperations.old_worker_cover G (lift_setup H) (models G H HM)) HW). Defined.
Definition normal_export G H n u (HM:derives G (conditions H))
 (NU:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n u)) : derives G (ArithmeticHereditaryNormalSyntax.normal (target H) n u).
Proof.
 pose proof (models G H HM) as M.
 eapply (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal [n;u]);
 [exact (ArithmeticTypedLiftOperations.old_normal_cover G (lift_setup H) M)|exact (ArithmeticTypedLiftOperations.old_syntax_cover G (lift_setup H) M)|
 exact (ArithmeticHereditaryNormalSetup.original_model G (worker_source H) (ArithmeticTypedLiftOperations.old_target_model G (lift_setup H) M))|
 exact (ArithmeticHereditaryNormalSetup.original_model G (target H) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M))|
 exact (ArithmeticHereditaryNormalSetup.normal_model G (worker_source H) (ArithmeticTypedLiftOperations.old_target_model G (lift_setup H) M))|
 exact (ArithmeticHereditaryNormalSetup.normal_model G (target H) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M))|].
 exact (ArithmeticTypedSingleInput.normal_export G (worker H) (identity H) n u
  (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (identity_model G H HM)
  (identity_syntax_cover G H HM) (identity_normal_cover G H HM)
  (ArithmeticTypedSingleOperations.normal_identity G H n u HM NU)).
Defined.
Definition environment G H r n D A u a av E
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E)) : derives G
 (ArithmeticTypedEnvironmentSyntax.environment (new_source H) (target H) r (Succ n) (binary GExtend D A) n D (binary GExtend E u)).
Proof.
 pose proof (models G H HM) as M.
 pose proof (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M) as MK.
 pose proof (root_scope G H r n D A u a av E HM HF) as HR.
 apply and_intro.
 - eapply worker_export;[exact HM|eapply and_left;eapply and_right;exact HR].
 - apply and_intro.
   + eapply ArithmeticNormalEnvironmentConstructors.single_normal;
     [exact (ArithmeticHereditaryNormalSetup.original_model G (target H) MK)|exact (ArithmeticHereditaryNormalSetup.normal_model G (target H) MK)|
      exact (ArithmeticHereditaryNormalSetup.entry_model G (target H) MK)|exact (ArithmeticHereditaryNormalSetup.worker_model G (target H) MK)| |
      exact (normal_export G H n u HM (value_normal G H r n D A u a av E HF))|].
     * apply and_intro;[eapply and_left;exact (ArithmeticHereditaryNormalSetup.capacities G (target H) MK)|].
       eapply ArithmeticNormalEnvironmentBounds.lower;[exact (ArithmeticHereditaryNormalSetup.capacities G (target H) MK)|apply extend_right].
     * eapply worker_export;[exact HM|eapply and_left;exact HR].
   + exact (ArithmeticTypedSingleEntries.construct G H r n D A u a av E HM HF).
Defined.
Definition completed G H r n D A u a av E
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E)) : derives G
 (ArithmeticTypedEnvironmentCompletion.complete (new_source H) (target H) r (Succ n) (binary GExtend D A) n D (binary GExtend E u)).
Proof.
 eapply ArithmeticTypedEnvironmentCompletion.from_context;
 [exact (ArithmeticTypedLiftSetup.new_source_model G (lift_setup H) (models G H HM))|
 exact (ArithmeticTypingShiftSetup.context_original G (source_transport H) (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) (models G H HM)))|
 exact (ArithmeticTypedLiftSetup.coverage_cover G (lift_setup H) (models G H HM))|
 eapply and_left;eapply and_right;exact (insertion G H r n D A u a av E HM HF)|
 exact (environment G H r n D A u a av E HM HF)].
Defined.
Definition construct G H r n D A u a av E
 (HM:derives G (conditions H))
 (TA:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D A (unary TSort a)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n A))
 (TU:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D u A))
 (NU:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n u))
 (HA:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source H))) Natural [a;av]))
 (BR:derives G (Le av r)) (BW:derives G (Le r (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))))
 (HI:derives G (ArithmeticIdentityReplaceSyntax.identity (identity H) n E)) : derives G
 (ArithmeticTypedEnvironmentCompletion.complete (new_source H) (target H) r (Succ n) (binary GExtend D A) n D (binary GExtend E u)).
Proof. eapply (completed G H r n D A u a av E);[exact HM|]. do 8 (apply and_intro;[assumption|]);apply eq_reflexivity. Defined.
End ArithmeticTypedSingleConstruction.
Print Assumptions ArithmeticTypedSingleConstruction.construct.

