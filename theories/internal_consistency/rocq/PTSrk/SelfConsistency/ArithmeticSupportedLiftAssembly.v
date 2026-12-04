(** Combine the actual bounded replacement with the same lookup value.
    Export only the worker relation; retain support and source classification. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup
 ArithmeticLiftedEnvironmentSyntax ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypedEnvironmentSyntax ArithmeticPrefixClassifierSyntax
 ArithmeticSupportedReplacementSyntax ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedLiftFrame.
Module ArithmeticSupportedLiftAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSupportedLiftFrame.ArithmeticSupportedLiftFrame.
Definition export G W K op xs
 (MW:derives G (ArithmeticBoundedWorkerSetup.conditions W))
 (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (CB:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticBoundedWorkerSetup.transport W))
  (ArithmeticHereditaryNormalSetup.syntax_bound K)))
 (CW:derives G (Le (ArithmeticBoundedWorkerSetup.destination_bound W) (ArithmeticHereditaryNormalSetup.worker_bound K)))
 (HW:derives G (fact (ArithmeticBoundedWorkerSetup.destination_table W) (Succ (ArithmeticBoundedWorkerSetup.destination_bound W))
  (ArithmeticHereditaryProgram.slot op) xs)) :
 derives G (fact (ArithmeticHereditaryNormalSetup.worker_table K) (Succ (ArithmeticHereditaryNormalSetup.worker_bound K))
  (ArithmeticHereditaryProgram.slot op) xs).
Proof.
 eapply ArithmeticHereditaryCarrier.two_model_fact;
 [exact CW|exact CB|exact (ArithmeticHereditaryNaturalitySetup.completion_model G _
   (ArithmeticBoundedWorkerSetup.transport_conditions G W MW))|
  exact (ArithmeticHereditaryNormalSetup.original_model G K MK)|
  exact (ArithmeticBoundedWorkerSetup.destination_model G W MW)|
  exact (ArithmeticHereditaryNormalSetup.worker_model G K MK)|exact HW].
Defined.
Lemma imp_rename f A B : rename_formula f (Imp A B)=Imp (rename_formula f A) (rename_formula f B).
Proof. reflexivity. Qed.
Section Mode.
Variable retained:bool.
Definition from_replacement_for G W P Q K L r m C n D d l F A Z Y i a u v
 (HF:derives G (frame W P Q K L d l F A Z Y))
 (HU:derives G (Le u L))
 (HG:derives G (ArithmeticTypedEnvironmentSyntax.get K (ArithmeticLiftedEnvironmentSyntax.lifted Y) i u))
 (HH:derives G (Imp (ArithmeticTypedEnvironmentSyntax.lambda u)
  (ArithmeticPrefixClassifierSyntax.entry P r m C (Succ d) a)))
 (HE:derives G ((ArithmeticSupportedReplacementSyntax.result_for retained) W Q L n D (Succ d) r (Succ l)
  (ArithmeticLiftedEnvironmentSyntax.lifted Y) a (binary GExtend F A) u v)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q K L r m C n D (Succ d) (Succ l)
  (binary GExtend F A) (ArithmeticLiftedEnvironmentSyntax.lifted Y) i a).
Proof.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite frame_rename in PHF.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;cbn [rename_formula] in PHU.
 pose proof (renaming _ _ Datatypes.S HG) as PHG;rewrite ArithmeticTypedEnvironmentSyntax.get_rename,
  ArithmeticLiftedEnvironmentSyntax.lifted_rename in PHG.
 pose proof (renaming _ _ Datatypes.S HH) as PHH;rewrite imp_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename,
  ArithmeticPrefixClassifierSyntax.entry_rename in PHH;cbn [rename_term] in PHH.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite (ArithmeticSupportedEnvironmentSyntax.witness_rename_for retained),
  binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename;cbn [rename_term].
 eapply (ArithmeticSupportedEnvironmentSyntax.witness_intro_for retained);[relax PHU| |].
 - eapply transitive;[eapply and_left;apply here|relax (field_cover _ _ _ _ _ _ _ _ _ _ _ _ PHF)].
 - apply and_intro;[relax PHG|apply and_intro;[|apply and_intro]].
   + eapply export;
     [relax (worker_models _ _ _ _ _ _ _ _ _ _ _ _ PHF)|relax (output_models _ _ _ _ _ _ _ _ _ _ _ _ PHF)|
      relax (syntax_cover _ _ _ _ _ _ _ _ _ _ _ _ PHF)|relax (worker_cover _ _ _ _ _ _ _ _ _ _ _ _ PHF)|
      eapply and_left;eapply and_right;apply here].
   + do 3 eapply and_right;apply here.
   + relax PHH.
Defined.
End Mode.
Definition from_replacement := from_replacement_for false.
End ArithmeticSupportedLiftAssembly.
Print Assumptions ArithmeticSupportedLiftAssembly.from_replacement.
