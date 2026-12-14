(** The whole typed single-substitution environment at a data-only allowance.
    The original context is extracted from the domain typing and reconstructed
    at the polynomial carrier for its actual query. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticContextLookupModelSyntax
 ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticTypedSingleOperations ArithmeticTypingShiftSetup
 ArithmeticTypedLiftSetup ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticOriginalModelExistence
 ArithmeticFusedContextRecovery ArithmeticFusedSingleFields ArithmeticBinaryConstructors.
Module ArithmeticFusedDataEnvironment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup
 ArithmeticTypedSingleFrame.ArithmeticTypedSingleFrame.
Definition context_limit n D:=ArithmeticFusedContextRecovery.capacity (invoke Context [n;D]).
Lemma context_limit_rename n D f : rename_term f (context_limit n D)=
 context_limit (rename_term f n) (rename_term f D).
Proof. unfold context_limit;rewrite ArithmeticFusedContextRecovery.capacity_rename,ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma context_limit_subst n D f : subst_term f (context_limit n D)=
 context_limit (subst_term f n) (subst_term f D).
Proof. unfold context_limit;rewrite ArithmeticFusedContextRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Definition limit n D A u:=ArithmeticFusedSingleFields.limit (context_limit n D) n A u.
Lemma limit_rename n D A u f : rename_term f (limit n D A u)=
 limit (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f u).
Proof. unfold limit;rewrite ArithmeticFusedSingleFields.limit_rename,context_limit_rename;reflexivity. Qed.
Lemma limit_subst n D A u f : subst_term f (limit n D A u)=
 limit (subst_term f n) (subst_term f D) (subst_term f A) (subst_term f u).
Proof. unfold limit;rewrite ArithmeticFusedSingleFields.limit_subst,context_limit_subst;reflexivity. Qed.

Definition environment_at G H d r n D A u a av E (HM:derives G (conditions H))
 (HF:derives G (ArithmeticFusedSingleFields.permits H d r n D A u a av E)) :
 derives G (ArithmeticJointEnvironment.environment (new_source H) (target H) (target H)
 (limit n D A u) r (Succ n) (binary GExtend D A) n D (binary GExtend E u)).
Proof.
 pose proof (ArithmeticTypedSingleOperations.context G H n D A (unary TSort a) HM
  (type_typing G H d n D A u a av E (and_left _ _ _ HF))) as HC.
 pose proof (ArithmeticTypingShiftSetup.context_original G (source_transport H)
  (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) (models G H HM))) as MR.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticFusedSingleFields.permits_ren in PF.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite fact_rename in PC;cbn [map rename_term] in PC.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR;cbn [rename_term] in PR.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (context_limit n D)
  (Succ (context_limit n D)))|].
 unfold shift_formula;rewrite ArithmeticJointEnvironment.environment_rename,limit_rename;cbn [rename_term];
 rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply (ArithmeticFusedSingleFields.environment_at _ (rename_parameters Datatypes.S H) (shift_term d) _ (Var 0));
 [apply under;exact PM|apply under;exact PF|].
 match goal with |- derives (?F :: ?C) _ => pose proof (and_right _ _ _ (here C F)) as MT end.
 unfold shift_term in MT;cbn [rename_term] in MT;rewrite !context_limit_rename in MT.
 apply and_intro;[exact MT|].
 eapply ArithmeticFusedContextRecovery.recover;
 [apply under;exact PR|exact MT|apply reflexive|apply under;exact PC|apply reflexive].
Defined.
Definition environment G H r n D A u a av E (HM:derives G (conditions H))
 (HF:derives G (frame H r n D A u a av E)) :
 derives G (ArithmeticJointEnvironment.environment (new_source H) (target H) (target H)
 (limit n D A u) r (Succ n) (binary GExtend D A) n D (binary GExtend E u)).
Proof. eapply environment_at;[exact HM|exact (ArithmeticFusedSingleFields.same_rank _ _ _ _ _ _ _ _ _ _ HF)]. Defined.
End ArithmeticFusedDataEnvironment.
Print Assumptions ArithmeticFusedDataEnvironment.environment_at.
