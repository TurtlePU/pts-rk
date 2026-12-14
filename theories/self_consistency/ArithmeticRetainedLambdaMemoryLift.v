(** Preserve small source provenance through the actual worker lift.
    Only subject lookups and their shifts are needed; the old classifier
    computation and its support proof are reused independently. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticLiftedEnvironmentSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax
 ArithmeticBoundedWorkerOperations ArithmeticBoundedWorkerBounds ArithmeticBoundedTypedReplacement ArithmeticBoundedLiftLookups
 ArithmeticSupportedLiftFrame ArithmeticRetainedLambdaMemory ArithmeticLookupViews ArithmeticDiscreteOrder.
Module ArithmeticRetainedLambdaMemoryLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSupportedLiftFrame.ArithmeticSupportedLiftFrame.
Local Abbreviation val:=ArithmeticRetainedLambdaMemory.value.
Local Abbreviation wit:=ArithmeticRetainedLambdaMemory.witness.
Definition fresh G O W P Q K L m D d l F T Z Y
 (HF:derives G (frame W P Q K L d l F T Z Y)):
 derives G (wit O Q K L m D (Succ d) (ArithmeticLiftedEnvironmentSyntax.lifted Y) Zero).
Proof.
 pose proof (worker_models G W P Q K L d l F T Z Y HF) as MW.
 pose proof (root G W P Q K L d l F T Z Y HF) as HR.
 pose proof (ArithmeticBoundedWorkerOperations.state_bound G W l Z (ArithmeticLiftedEnvironmentSyntax.lifted Y) MW HR) as BY.
 eapply ArithmeticRetainedLambdaMemory.introduce.
 - eapply transitive;[exact (ArithmeticBoundedWorkerBounds.second_child G W GExtend Y (unary TVar Zero) BY)|
   exact (field_cover G W P Q K L d l F T Z Y HF)].
 - apply and_intro.
   + eapply ArithmeticBoundedLiftLookups.fresh;
     [exact MW|exact (output_models G W P Q K L d l F T Z Y HF)|
      exact (syntax_cover G W P Q K L d l F T Z Y HF)|exact (worker_cover G W P Q K L d l F T Z Y HF)|exact HR].
   + apply ArithmeticRetainedLambdaMemory.variable.
Defined.
Definition at_value G O W P Q K L m D d l F T Z Y i u z
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (HE:derives G (val O Q (ArithmeticBoundedWorkerSetup.source W) m D d Z i u))
 (BZ:derives G (Le z (ArithmeticBoundedWorkerSyntax.range_bound W)))
 (HG:derives G (ArithmeticTypedEnvironmentSyntax.get K (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i) z))
 (HU:derives G (ArithmeticBoundedWorkerSyntax.shifted W Zero u z)):
 derives G (wit O Q K L m D (Succ d) (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i)).
Proof.
 pose proof (worker_models G W P Q K L d l F T Z Y HF) as MW.
 pose proof (target_models G W P Q K L d l F T Z Y HF) as MQ.
 eapply ArithmeticRetainedLambdaMemory.introduce;
 [exact (transitive _ _ _ _ BZ (field_cover G W P Q K L d l F T Z Y HF))|].
 apply and_intro;[exact HG|].
 eapply ArithmeticRetainedLambdaMemory.shifted;
 [exact MQ|exact (target_depth G W P Q K L d l F T Z Y HF)| |eapply and_right;exact HE].
 exact (ArithmeticBoundedTypedReplacement.export_shift G W Q Zero u z MW MQ
  (target_shift_cover G W P Q K L d l F T Z Y HF) HU).
Defined.
Definition value G O W P Q K L m D d l F T Z Y i u
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (HE:derives G (val O Q (ArithmeticBoundedWorkerSetup.source W) m D d Z i u)):
 derives G (wit O Q K L m D (Succ d) (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i)).
Proof.
 pose proof (renaming _ _ Datatypes.S HF) as hf;rewrite frame_rename in hf.
 pose proof (renaming _ _ Datatypes.S HE) as he;rewrite ArithmeticRetainedLambdaMemory.value_ren in he.
 eapply ex_elim.
 - eapply ArithmeticBoundedLiftLookups.construct;
   [exact (worker_models G W P Q K L d l F T Z Y HF)|exact (output_models G W P Q K L d l F T Z Y HF)|
    exact (syntax_cover G W P Q K L d l F T Z Y HF)|exact (worker_cover G W P Q K L d l F T Z Y HF)|
    exact (root G W P Q K L d l F T Z Y HF)|exact (environment_shift G W P Q K L d l F T Z Y HF)|
    eapply and_left;exact HE].
 - unfold shift_formula;rewrite ArithmeticRetainedLambdaMemory.witness_ren,
    ArithmeticLiftedEnvironmentSyntax.lifted_rename;cbn [rename_term].
   eapply (at_value _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S O)
    (ArithmeticBoundedWorkerSetup.rename_parameters Datatypes.S W)
    (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P)
    (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
    (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S K));
   [relax hf|relax he|eapply and_left;apply here|
    eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition witness G O W P Q K Lo L m D d l F T Z Y i
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (HE:derives G (wit O Q (ArithmeticBoundedWorkerSetup.source W) Lo m D d Z i)):
 derives G (wit O Q K L m D (Succ d) (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i)).
Proof.
 pose proof (push 1 Lo G _ HF) as hf;unfold raise in hf;rewrite frame_rename in hf.
 eapply (eliminate 1 Lo);[|exact HE].
 unfold raise;rewrite ArithmeticRetainedLambdaMemory.witness_ren,ArithmeticLiftedEnvironmentSyntax.lifted_rename;cbn [rename_term].
 eapply (value _ (ArithmeticHereditaryNormalSetup.up_parameters 1 O) (ArithmeticBoundedWorkerSetup.up_parameters 1 W)
  (ArithmeticTypingOffsetParameters.up_parameters 1 P) (ArithmeticTypingOffsetParameters.up_parameters 1 Q)
  (ArithmeticHereditaryNormalSetup.up_parameters 1 K));[relax hf|apply here].
Defined.
Definition from_lookup G S O W P Q K Lo L m D d k E l F A T Z Y i B
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (MR:derives G (model (ArithmeticHereditaryNormalSetup.syntax_bound S) (ArithmeticHereditaryNormalSetup.syntax_table S)
  (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G (ArithmeticRetainedLambdaMemory.entries S O Q (ArithmeticBoundedWorkerSetup.source W) Lo m D d k E Z))
 (HI:derives G (Le (Succ i) (Succ k)))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup S (binary GExtend E A) i B)):
 derives G (wit O Q K L m D (Succ d) (ArithmeticLiftedEnvironmentSyntax.lifted Y) i).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HF) as hf;unfold raise in hf;rewrite frame_rename in hf.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HE) as he;unfold raise in he;rewrite ArithmeticRetainedLambdaMemory.entries_ren in he.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HI) as hi;unfold raise in hi;cbn [rename_formula rename_term] in hi.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view G _ _ E A i B MR HL)| |].
 - eapply ArithmeticRetainedLambdaMemory.index_equal;[apply symmetry;eapply and_left;apply here|].
   eapply fresh;apply under;exact HF.
 - eapply eliminate;[|apply here].
   unfold raise;rewrite ArithmeticRetainedLambdaMemory.witness_ren,ArithmeticLiftedEnvironmentSyntax.lifted_rename;cbn [rename_term].
   eapply ArithmeticRetainedLambdaMemory.index_equal;[apply symmetry;eapply and_left;apply here|].
   eapply (witness _ (ArithmeticHereditaryNormalSetup.up_parameters 2 O)
    (ArithmeticBoundedWorkerSetup.up_parameters 2 W) (ArithmeticTypingOffsetParameters.up_parameters 2 P)
    (ArithmeticTypingOffsetParameters.up_parameters 2 Q) (ArithmeticHereditaryNormalSetup.up_parameters 2 K)).
   + apply under;refine (weaken _ _ _ _ hf);apply context_inclusion;intros Z0 HZ;right;exact HZ.
   + eapply ArithmeticRetainedLambdaMemory.use_entries.
     * apply under;refine (weaken _ _ _ _ he);apply context_inclusion;intros Z0 HZ;right;exact HZ.
     * apply ArithmeticDiscreteOrder.reflects;eapply left_equality;
       [apply ArithmeticEquality.successor;eapply and_left;apply here|].
       apply under;refine (weaken _ _ _ _ hi);apply context_inclusion;intros Z0 HZ;right;exact HZ.
     * eapply and_left;eapply and_right;apply here.
Defined.
Definition construct G S O W P Q K Lo L m D d k E l F A T Z Y
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (MR:derives G (model (ArithmeticHereditaryNormalSetup.syntax_bound S) (ArithmeticHereditaryNormalSetup.syntax_table S)
  (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G (ArithmeticRetainedLambdaMemory.entries S O Q (ArithmeticBoundedWorkerSetup.source W) Lo m D d k E Z)):
 derives G (ArithmeticRetainedLambdaMemory.entries S O Q K L m D (Succ d)
  (Succ k) (binary GExtend E A) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HF) as hf;unfold raise in hf;rewrite frame_rename in hf.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ MR) as mr;unfold raise in mr;rewrite model_rename in mr.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HE) as he;unfold raise in he;rewrite ArithmeticRetainedLambdaMemory.entries_ren in he.
 unfold ArithmeticRetainedLambdaMemory.entries;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (from_lookup _ (ArithmeticHereditaryNormalSetup.up_parameters 2 S)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 O) (ArithmeticBoundedWorkerSetup.up_parameters 2 W)
  (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 K));[relax hf|relax mr|relax he|apply under,here|apply here].
Defined.
End ArithmeticRetainedLambdaMemoryLift.
Print Assumptions ArithmeticRetainedLambdaMemoryLift.fresh.
Print Assumptions ArithmeticRetainedLambdaMemoryLift.witness.
Print Assumptions ArithmeticRetainedLambdaMemoryLift.construct.
