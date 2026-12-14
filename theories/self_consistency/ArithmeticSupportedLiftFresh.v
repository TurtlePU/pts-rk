(** The fresh supported entry follows the actual declaration replacement
    and full-lift zero lookup. Its variable head discharges classification. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticLiftedEnvironmentSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedLiftFresh ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorkerOperations
 ArithmeticBoundedWorkerBounds ArithmeticBoundedLiftLookups ArithmeticSupportedReplacement
 ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedLiftFrame ArithmeticSupportedLiftAssembly.
Module ArithmeticSupportedLiftFresh.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSupportedLiftFrame.ArithmeticSupportedLiftFrame.
Section Mode.
Variable retained:bool.
Definition construct_for G W P Q K L r m C n D d l F T Z Y a b
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced (ArithmeticBoundedWorkerSetup.source W) r l Z a T))
 (BS:derives G (Le b (ArithmeticBoundedWorkerSyntax.range_bound W)))
 (HS:derives G (ArithmeticBoundedWorkerSyntax.shifted W Zero a b)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q K L r m C n D (Succ d) (Succ l)
  (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y) Zero b).
Proof.
 pose proof (worker_models G W P Q K L d l F T Z Y HF) as MW.
 pose proof (root G W P Q K L d l F T Z Y HF) as HR.
 pose proof (ArithmeticBoundedWorkerOperations.state_bound G W l Z (ArithmeticLiftedEnvironmentSyntax.lifted Y) MW HR) as BY.
 pose proof (transitive _ _ _ _
  (ArithmeticBoundedWorkerBounds.second_child G W GExtend Y (unary TVar Zero) BY)
  (field_cover G W P Q K L d l F T Z Y HF)) as BU.
 eapply (ArithmeticSupportedLiftAssembly.from_replacement_for retained);[exact HF|exact BU| | |].
 - eapply ArithmeticBoundedLiftLookups.fresh;
   [exact MW|exact (output_models G W P Q K L d l F T Z Y HF)|
    exact (syntax_cover G W P Q K L d l F T Z Y HF)|exact (worker_cover G W P Q K L d l F T Z Y HF)|exact HR].
 - apply imp_intro,false_elim;eapply imp_elim;[apply ArithmeticTypedLiftFresh.variable_not_lambda|apply here].
 - eapply (ArithmeticSupportedReplacement.fresh_lift_for retained);
   [exact MW|exact (target_models G W P Q K L d l F T Z Y HF)|
    exact (target_shift_cover G W P Q K L d l F T Z Y HF)|exact (context_code G W P Q K L d l F T Z Y HF)|
    exact (zero_capacity G W P Q K L d l F T Z Y HF)|exact (fresh_capacity G W P Q K L d l F T Z Y HF)|
    exact BU|exact (depth_cover G W P Q K L d l F T Z Y HF)|exact HW|
    exact (normal_environment G W P Q K L d l F T Z Y HF)|
    exact (environment_shift G W P Q K L d l F T Z Y HF)|exact HR|exact BS|exact HS].
Defined.
End Mode.
Definition construct := construct_for false.
End ArithmeticSupportedLiftFresh.
Print Assumptions ArithmeticSupportedLiftFresh.construct.
