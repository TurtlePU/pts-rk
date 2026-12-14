(** Scope and normality of the same actual full binder lift. The only
    additional guards are normal-table inclusions and a polynomial scope
    query bound; neither conclusion is supplied as a premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticLiftedEnvironmentSyntax ArithmeticPolynomialEnvironmentPreservation ArithmeticWorkerRootBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticNormalEnvironmentConstructors
 ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorkerOperations ArithmeticBoundedWorkerBounds
 ArithmeticSupportedLiftFrame ArithmeticSupportedLiftAssembly.
Module ArithmeticSupportedLiftEnvironmentFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSupportedLiftFrame.ArithmeticSupportedLiftFrame.
Definition transport_syntax G W P Q K L d l F T Z Y (HF:derives G (frame W P Q K L d l F T Z Y)) :
 derives G (Le (ArithmeticBoundedWorkerSetup.transport_syntax W) (ArithmeticHereditaryNormalSetup.syntax_bound K)).
Proof. eapply transitive;[exact (ArithmeticBoundedWorkerOperations.completion_include G W
 (worker_models G W P Q K L d l F T Z Y HF))|exact (syntax_cover G W P Q K L d l F T Z Y HF)]. Defined.
Definition source_syntax G W P Q K L d l F T Z Y (HF:derives G (frame W P Q K L d l F T Z Y)) :
 derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound (ArithmeticBoundedWorkerSetup.source W))
  (ArithmeticHereditaryNormalSetup.syntax_bound K)).
Proof. eapply transitive;[exact (ArithmeticBoundedWorkerSetup.source_syntax_include G W
 (worker_models G W P Q K L d l F T Z Y HF))|exact (transport_syntax G W P Q K L d l F T Z Y HF)]. Defined.
Definition range_cover G W P Q K L d l F T Z Y (HF:derives G (frame W P Q K L d l F T Z Y)) :
 derives G (Le (ArithmeticBoundedWorkerSyntax.range_bound W) (ArithmeticHereditaryNormalSetup.worker_bound K)).
Proof. eapply transitive;[exact (ArithmeticBoundedWorkerSetup.destination_cover G W
 (worker_models G W P Q K L d l F T Z Y HF))|exact (worker_cover G W P Q K L d l F T Z Y HF)]. Defined.
Definition transport_fact G W P Q K L d l F T Z Y op xs
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (HX:derives G (fact (ArithmeticHereditaryNaturalitySetup.worker_table (ArithmeticBoundedWorkerSetup.transport W))
  (Succ (ArithmeticBoundedWorkerSyntax.range_bound W)) (ArithmeticHereditaryProgram.slot op) xs)) :
 derives G (fact (ArithmeticHereditaryNormalSetup.worker_table K) (Succ (ArithmeticHereditaryNormalSetup.worker_bound K))
  (ArithmeticHereditaryProgram.slot op) xs).
Proof.
 pose proof (worker_models G W P Q K L d l F T Z Y HF) as MW.
 eapply ArithmeticSupportedLiftAssembly.export;[exact MW|exact (output_models G W P Q K L d l F T Z Y HF)|
  exact (syntax_cover G W P Q K L d l F T Z Y HF)|exact (worker_cover G W P Q K L d l F T Z Y HF)|].
 exact (ArithmeticBoundedWorkerOperations.export_destination G W op xs MW HX).
Defined.
Definition scoped G W P Q K L d l F T Z Y k
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (HS:derives G (ArithmeticTypedEnvironmentSyntax.scoped (ArithmeticBoundedWorkerSetup.source W) l k Z))
 (HC:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope
  [ArithmeticBoundedWorkerSyntax.range_bound W;ArithmeticBoundedWorkerSyntax.range_bound W;ArithmeticBoundedWorkerSyntax.range_bound W])
  (ArithmeticHereditaryNormalSetup.worker_bound K))) :
 derives G (ArithmeticTypedEnvironmentSyntax.scoped K (Succ l) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 pose proof (worker_models G W P Q K L d l F T Z Y HF) as MW.
 pose proof (output_models G W P Q K L d l F T Z Y HF) as MK.
 pose proof (ArithmeticBoundedWorkerSetup.transport_conditions G W MW) as MT.
 pose proof (ArithmeticBoundedWorkerOperations.source_field G W ArithmeticHereditaryProgram.EnvScope [l;k;Z] 0 HS) as BL.
 pose proof (ArithmeticBoundedWorkerOperations.source_field G W ArithmeticHereditaryProgram.EnvScope [l;k;Z] 1 HS) as BK.
 pose proof (ArithmeticBoundedWorkerOperations.source_field G W ArithmeticHereditaryProgram.EnvScope [l;k;Z] 2 HS) as BZ.
 eapply ArithmeticPolynomialEnvironmentPreservation.lifted_scope;
 [exact (ArithmeticHereditaryNormalSetup.original_model G K MK)|exact (ArithmeticHereditaryNormalSetup.worker_model G K MK)| | | |].
 - eapply transitive;[exact (ArithmeticBoundedWorkerSetup.numeric_zero_cover G W MW)|exact (transport_syntax G W P Q K L d l F T Z Y HF)].
 - eapply transitive;[|eapply transitive;[exact (ArithmeticBoundedWorkerSetup.source_variable_cover G W MW)|
    exact (transport_syntax G W P Q K L d l F T Z Y HF)]].
   apply pair_monotone;[apply reflexive|apply pair_monotone;[apply successor_monotone;exact BL|apply reflexive]].
 - eapply transitive;[|exact HC].
   apply pair_monotone;[apply reflexive|apply pair_monotone;[exact (ArithmeticBoundedWorkerBounds.successor_bound G W l MW BL)|]].
   apply pair_monotone;[exact (ArithmeticBoundedWorkerBounds.successor_bound G W k MW BK)|apply pair_monotone;[|apply reflexive]].
   exact (ArithmeticBoundedWorkerOperations.state_bound G W l Z (ArithmeticLiftedEnvironmentSyntax.lifted Y) MW
    (root G W P Q K L d l F T Z Y HF)).
 - eapply transport_fact;[exact HF|].
   eapply ArithmeticPolynomialEnvironmentPreservation.shifted_scope;
   [exact (ArithmeticHereditaryNaturalitySetup.original_model G _ MT)|exact (ArithmeticHereditaryNaturalitySetup.worker_model G _ MT)| | |
    exact (ArithmeticBoundedWorkerOperations.export_source G W ArithmeticHereditaryProgram.EnvScope [l;k;Z] MW HS)|
    exact (environment_shift G W P Q K L d l F T Z Y HF)].
   + eapply transitive;[exact (ArithmeticWorkerRootBounds.original_bound G _ l k Z BL BK BZ)|exact (ArithmeticBoundedWorkerSetup.source_lift_original_cover G W MW)].
   + eapply transitive;[exact (ArithmeticWorkerRootBounds.worker_bound G _ l k Z BL BK BZ)|exact (ArithmeticBoundedWorkerSetup.source_lift_worker_cover G W MW)].
Defined.
Definition normal G W P Q K L d l F T Z Y k
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (HS:derives G (ArithmeticTypedEnvironmentSyntax.scoped (ArithmeticBoundedWorkerSetup.source W) l k Z))
 (CN:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound (ArithmeticBoundedWorkerSetup.source W))
  (ArithmeticHereditaryNormalSetup.normal_bound K)))
 (CE:derives G (Le (ArithmeticHereditaryNormalSetup.entry_bound (ArithmeticBoundedWorkerSetup.source W))
  (ArithmeticHereditaryNormalSetup.entry_bound K))) :
 derives G (ArithmeticHereditaryNormalSyntax.environment K (Succ l) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 pose proof (worker_models G W P Q K L d l F T Z Y HF) as MW.
 pose proof (output_models G W P Q K L d l F T Z Y HF) as MK.
 pose proof (range_cover G W P Q K L d l F T Z Y HF) as CW.
 eapply ArithmeticNormalEnvironmentConstructors.lifted_normal;
 [exact (ArithmeticHereditaryNormalSetup.original_model G K MK)|exact (ArithmeticHereditaryNormalSetup.normal_model G K MK)|
  exact (ArithmeticHereditaryNormalSetup.entry_model G K MK)|exact (ArithmeticHereditaryNormalSetup.worker_model G K MK)|
  exact (ArithmeticHereditaryNormalSetup.capacities G K MK)| | | |].
 - eapply transitive;[|apply extend_right];eapply transitive;[|exact CW].
   exact (ArithmeticBoundedWorkerBounds.source_field G W ArithmeticHereditaryProgram.EnvScope [l;k;Z] 0 MW HS).
 - eapply transitive;[exact (ArithmeticBoundedWorkerOperations.state_bound G W l Z (ArithmeticLiftedEnvironmentSyntax.lifted Y) MW
    (root G W P Q K L d l F T Z Y HF))|exact CW].
 - exact (ArithmeticTypedDestinationCarriers.normal_environment G (ArithmeticBoundedWorkerSetup.source W) K l Z
    (ArithmeticBoundedWorkerSetup.source_conditions G W MW) MK (source_syntax G W P Q K L d l F T Z Y HF) CN CE
    (normal_environment G W P Q K L d l F T Z Y HF)).
 - exact (transport_fact G W P Q K L d l F T Z Y ArithmeticHereditaryProgram.EnvShift [Z;Y] HF
    (environment_shift G W P Q K L d l F T Z Y HF)).
Defined.
End ArithmeticSupportedLiftEnvironmentFacts.
Print Assumptions ArithmeticSupportedLiftEnvironmentFacts.scoped.
Print Assumptions ArithmeticSupportedLiftEnvironmentFacts.normal.
