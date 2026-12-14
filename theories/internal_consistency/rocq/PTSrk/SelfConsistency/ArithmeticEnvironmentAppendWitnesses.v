(** Construct the append extension from the actual parent witness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticPairEnvelope ArithmeticCallBounds ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryCarrier ArithmeticModelCarrier ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentConstructors ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendBounds ArithmeticEnvironmentAppendSyntax ArithmeticCallCongruence ArithmeticEnvironmentAppendConstruction ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticBinaryConstructors.
Module ArithmeticEnvironmentAppendWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentAppendSetup.ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendBounds.ArithmeticEnvironmentAppendBounds ArithmeticEnvironmentAppendSyntax.ArithmeticEnvironmentAppendSyntax.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition extension G P l E n k I a (HM:derives G (conditions P)) (HE:derives G (source_scoped P n l E))
 (HK:derives G (Le (Succ k) (source_bound P))) (HI:derives G (Le (binary GExtend I a) (source_bound P)))
 (HP:derives G (certificate P l E n k I)) (HA:derives G (fact (base_table P) (Succ (base_bound P)) Scope [n;a])) :
 derives G (certificate P l E n (Succ k) (binary GExtend I a)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HE) as PE;rewrite source_scoped_rename in PE.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula rename_term] in PK.
 pose proof (renaming _ _ Datatypes.S HI) as PI;cbn [rename_formula] in PI;rewrite binary_rename in PI.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite fact_rename in PA;cbn [map] in PA.
 eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite certificate_rename;cbn [rename_term];rewrite binary_rename.
 eapply ArithmeticEnvironmentAppendConstruction.extension;[relax PM|relax PE|relax PK|relax PI| | | |relax PA].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_left;eapply and_right;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticEnvironmentAppendWitnesses.
Print Assumptions ArithmeticEnvironmentAppendWitnesses.extension.
