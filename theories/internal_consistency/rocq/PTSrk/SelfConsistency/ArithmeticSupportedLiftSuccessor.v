(** Full-lift successor entries use the actual worker lookup and replacement.
    The retained source classifier follows the very same shifted value. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticLiftedEnvironmentSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax
 ArithmeticBoundedTypedReplacement ArithmeticBoundedLiftLookups ArithmeticSupportedReplacement ArithmeticPrefixClassifierHeads
 ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedLiftFrame ArithmeticSupportedLiftAssembly.
Module ArithmeticSupportedLiftSuccessor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSupportedLiftFrame.ArithmeticSupportedLiftFrame.
Section Mode.
Variable retained:bool.
Definition at_value_for G W P Q K Lo L r m C n D d l F T Z Y i a u v b z
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.value_for retained) P Q (ArithmeticBoundedWorkerSetup.source W)
  Lo r m C n D d l F Z i a u v))
 (BS:derives G (Le b (ArithmeticBoundedWorkerSyntax.range_bound W)))
 (HS:derives G (ArithmeticBoundedWorkerSyntax.shifted W Zero a b))
 (BZ:derives G (Le z (ArithmeticBoundedWorkerSyntax.range_bound W)))
 (HG:derives G (ArithmeticTypedEnvironmentSyntax.get K (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i) z))
 (HU:derives G (ArithmeticBoundedWorkerSyntax.shifted W Zero u z)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q K L r m C n D (Succ d) (Succ l)
  (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i) b).
Proof.
 pose proof (worker_models G W P Q K L d l F T Z Y HF) as MW.
 pose proof (source_models G W P Q K L d l F T Z Y HF) as MP.
 pose proof (target_models G W P Q K L d l F T Z Y HF) as MQ.
 pose proof (transitive _ _ _ _ BZ (field_cover G W P Q K L d l F T Z Y HF)) as BU.
 eapply (ArithmeticSupportedLiftAssembly.from_replacement_for retained);[exact HF|exact BU|exact HG| |].
 - eapply ArithmeticPrefixClassifierHeads.advance;
   [exact MP|exact (ArithmeticHereditaryNaturalitySetup.completion_model G _
     (ArithmeticBoundedWorkerSetup.transport_conditions G W MW))|
    exact (source_depth G W P Q K L d l F T Z Y HF)|do 3 eapply and_right;exact HE|exact HU|].
   exact (ArithmeticBoundedTypedReplacement.export_shift G W P Zero a b MW MP
    (source_shift_cover G W P Q K L d l F T Z Y HF) HS).
 - eapply (ArithmeticSupportedReplacement.lift_entry_for retained);
   [exact MW|exact MQ|exact (target_shift_cover G W P Q K L d l F T Z Y HF)|
    exact (target_depth G W P Q K L d l F T Z Y HF)|
    eapply and_left;eapply and_right;eapply and_right;exact HE|
    exact (declaration_code G W P Q K L d l F T Z Y HF)|exact HU|
    exact (successor_capacity G W P Q K L d l F T Z Y HF)|exact BU|
    exact (depth_cover G W P Q K L d l F T Z Y HF)|eapply and_left;eapply and_right;exact HE|
    exact (normal_environment G W P Q K L d l F T Z Y HF)|
    exact (environment_shift G W P Q K L d l F T Z Y HF)|exact (root G W P Q K L d l F T Z Y HF)|
    exact BS|exact HS].
Defined.
Definition value_for G W P Q K Lo L r m C n D d l F T Z Y i a u v b
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.value_for retained) P Q (ArithmeticBoundedWorkerSetup.source W)
  Lo r m C n D d l F Z i a u v))
 (BS:derives G (Le b (ArithmeticBoundedWorkerSyntax.range_bound W)))
 (HS:derives G (ArithmeticBoundedWorkerSyntax.shifted W Zero a b)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q K L r m C n D (Succ d) (Succ l)
  (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i) b).
Proof.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite frame_rename in PHF.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite (ArithmeticSupportedEnvironmentSyntax.value_rename_for retained) in PHE.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticBoundedWorkerSyntax.shifted_rename in PHS.
 eapply ex_elim.
 - eapply ArithmeticBoundedLiftLookups.construct;
   [exact (worker_models G W P Q K L d l F T Z Y HF)|exact (output_models G W P Q K L d l F T Z Y HF)|
    exact (syntax_cover G W P Q K L d l F T Z Y HF)|exact (worker_cover G W P Q K L d l F T Z Y HF)|
    exact (root G W P Q K L d l F T Z Y HF)|exact (environment_shift G W P Q K L d l F T Z Y HF)|
    eapply and_left;exact HE].
 - unfold shift_formula;rewrite (ArithmeticSupportedEnvironmentSyntax.witness_rename_for retained),binary_rename,
    ArithmeticLiftedEnvironmentSyntax.lifted_rename;cbn [rename_term].
   eapply (at_value_for _ (ArithmeticBoundedWorkerSetup.rename_parameters Datatypes.S W)
    (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P)
    (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
    (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S K));
   [relax PHF|relax PHE|relax PBS|relax PHS|eapply and_left;apply here|
    eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition witness_for G W P Q K Lo L r m C n D d l F T Z Y i a b
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q (ArithmeticBoundedWorkerSetup.source W)
  Lo r m C n D d l F Z i a))
 (BS:derives G (Le b (ArithmeticBoundedWorkerSyntax.range_bound W)))
 (HS:derives G (ArithmeticBoundedWorkerSyntax.shifted W Zero a b)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q K L r m C n D (Succ d) (Succ l)
  (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i) b).
Proof.
 pose proof (push 2 Lo G _ HF) as PHF;unfold raise in PHF;rewrite frame_rename in PHF.
 pose proof (push 2 Lo G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS.
 pose proof (push 2 Lo G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticBoundedWorkerSyntax.shifted_rename in PHS.
 eapply eliminate;[|exact HE].
 unfold raise;rewrite (ArithmeticSupportedEnvironmentSyntax.witness_rename_for retained),binary_rename,
  ArithmeticLiftedEnvironmentSyntax.lifted_rename;cbn [rename_term].
 eapply (value_for _ (ArithmeticBoundedWorkerSetup.up_parameters 2 W)
  (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 K));[relax PHF|apply here|relax PBS|relax PHS].
Defined.
End Mode.
Definition at_value := at_value_for false.
Definition value := value_for false.
Definition witness := witness_for false.
End ArithmeticSupportedLiftSuccessor.
Print Assumptions ArithmeticSupportedLiftSuccessor.witness.
