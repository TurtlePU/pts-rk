(** Discharge the literal full-lift setup at the chosen resource instances.
    Code and numeric guards are derived; shift/root facts are actual witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLift ArithmeticBoundedWorkerSyntax
 ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticJointWorkerHelpers
 ArithmeticTypingOffsetSetup ArithmeticTypedOffsetPrefix ArithmeticLiftedEnvironmentSyntax
 ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedLiftFrame ArithmeticSupportedLiftEnvironment
 ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftInstances ArithmeticSupportedPrefixCapacity
 ArithmeticScopeSerialization ArithmeticPolynomialWorkerScope ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters.
Module ArithmeticSupportedLiftReady.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics
 ArithmeticSupportedLiftInstances.ArithmeticSupportedLiftInstances ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Section Mode.
Variable retained:bool.
Section CoveredInstances.
Context (N:ArithmeticHereditaryNormalSetup.parameters) (L C:term)
 (P Q:ArithmeticTypingOffsetParameters.parameters) (h V D:term) (w z:nat->term).
Let W:=worker N L w.
Let K:=output N L C z.
Let U:=ArithmeticJointWorkerData.next_data N L C.
Context (G:list formula) (d l F r A T Z Y n Db:term)
 (MW:derives G (ArithmeticBoundedWorkerSetup.conditions W))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity P h V D))
 (CQ:derives G (ArithmeticSupportedPrefixCapacity.capacity Q h V D))
 (CV:derives G (Le (ArithmeticBoundedWorkerLimits.completion_limit N L) V))
 (DH:derives G (Le (Succ d) h)) (UD:derives G (Le U D))
 (FD:derives G (Le F D))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state Q n Db d F))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (HX:derives G (ArithmeticBoundedWorkerLift.envshift W Z Y))
 (HR:derives G (ArithmeticBoundedWorkerSyntax.rooted W l Z (ArithmeticLiftedEnvironmentSyntax.lifted Y))).
Definition covered (HE:derives G (ArithmeticHereditaryNormalSyntax.environment N l Z)):
 derives G (ArithmeticSupportedLiftFrame.frame W P Q K U d l F T Z Y).
Proof.
 assert (RD:derives G (Le (ArithmeticBoundedWorkerLimits.data_worker N L) D)) by
  (eapply transitive;[exact (range G N L C)|exact UD]).
 pose proof (field G N L C D r l Z A T 4 UD HW) as TD.
 pose proof (field G N L C D r l Z A T 1 UD HW) as LD.
 assert (code:derives G (fact (ArithmeticTypingOffsetParameters.out_original Q)
 (Succ (ArithmeticTypingOffsetParameters.out_bound Q)) Code [T])).
 { eapply ArithmeticScopeSerialization.scope_code.
 - exact (ArithmeticBoundedWorkerSetup.scope_model G W MW).
 - exact (ArithmeticTypingOffsetModels.target_original G Q MQ).
 - eapply ArithmeticSupportedPrefixCapacity.serialization_capacity;[exact MQ|exact CQ|].
   eapply transitive;[exact (source_bound G N L C)|exact UD].
 - eapply ArithmeticPolynomialWorkerScope.replacement;
   [exact (ArithmeticBoundedWorkerSetup.source_conditions G W MW)|exact (ArithmeticBoundedWorkerSetup.scope_model G W MW)|apply reflexive|exact HW|exact HE]. }
 unfold ArithmeticSupportedLiftFrame.frame.
 do 4 (apply and_intro;[assumption|]).
 apply and_intro;[exact (ArithmeticSupportedPrefixCapacity.raw_cover G P h V D CP _ CV)|].
 apply and_intro;[exact (ArithmeticSupportedPrefixCapacity.raw_cover G Q h V D CQ _ CV)|].
 apply and_intro;[apply ArithmeticJointWorkerHelpers.syntax_cover|].
 apply and_intro;[apply ArithmeticJointWorkerDataGuards.destination|].
 apply and_intro;[exact (ArithmeticSupportedPrefixCapacity.depth_cover G P h V D CP _ DH)|].
 apply and_intro;[exact (ArithmeticSupportedPrefixCapacity.depth_cover G Q h V D CQ _ DH)|].
 apply and_intro;[exact code|].
 apply and_intro;[eapply and_left;eapply and_right;exact PF|].
 apply and_intro;[exact (ArithmeticSupportedPrefixCapacity.zero_capacity G Q h V D MQ CQ)|].
 apply and_intro;[exact (ArithmeticSupportedPrefixCapacity.lookup_capacity G Q h V D MQ CQ F T l _ FD TD LD RD)|].
 apply and_intro;[exact (ArithmeticSupportedPrefixCapacity.lookup_capacity G Q h V D MQ CQ F T Zero _ FD TD (zero G D) RD)|].
 apply and_intro;[exact (range G N L C)|].
 apply and_intro;[exact (depth G N L C r l Z A T HW)|].
 apply and_intro;[exact HE|].
 apply and_intro;[exact HX|exact HR].
Defined.
Definition covered_environment S Lo m Cb k E
 (MS:derives G (ArithmeticCheckerFacts.model (ArithmeticHereditaryNormalSetup.syntax_bound S)
 (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q N Lo r m Cb n Db d k E l F Z)):
 derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q K U r m Cb n Db (Succ d)
 (Succ k) (ArithmeticCheckerProgram.binary StructuralCodes.GExtend E A)
 (Succ l) (ArithmeticCheckerProgram.binary StructuralCodes.GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 eapply (ArithmeticSupportedLiftEnvironment.construct_for retained).
 - apply covered;eapply and_left;eapply and_right;exact HE.
 - exact MS.
 - exact HE.
 - exact HW.
 - apply ArithmeticJointWorkerHelpers.source_normal.
 - apply ArithmeticJointWorkerHelpers.source_entry.
 - apply scope_capacity.
Defined.
End CoveredInstances.
Section FixedInstances.
Context (N:ArithmeticHereditaryNormalSetup.parameters) (L C Cs Rs Ns Ct Rt Nt h V D:term)
 (w p q z:nat->term).
Let W:=worker N L w.
Let P:=selected Cs Rs Ns h V D p.
Let Q:=selected Ct Rt Nt h V D q.
Let K:=output N L C z.
Let U:=ArithmeticJointWorkerData.next_data N L C.
Context (G:list formula) (d l F r A T Z Y n Db:term).
Context (MW:derives G (ArithmeticBoundedWorkerSetup.conditions W))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (CV:derives G (Le (ArithmeticBoundedWorkerLimits.completion_limit N L) V))
 (DH:derives G (Le (Succ d) h)) (UD:derives G (Le U D))
 (FD:derives G (Le F D))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state Q n Db d F))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (HX:derives G (ArithmeticBoundedWorkerLift.envshift W Z Y))
 (HR:derives G (ArithmeticBoundedWorkerSyntax.rooted W l Z (ArithmeticLiftedEnvironmentSyntax.lifted Y))).
Definition ready (HE:derives G (ArithmeticHereditaryNormalSyntax.environment N l Z)) :
 derives G (ArithmeticSupportedLiftFrame.frame W P Q K U d l F T Z Y).
Proof.
 exact (covered N L C P Q h V D w z G d l F r A T Z Y n Db MW MP MQ MK
 (ArithmeticSupportedPrefixCapacity.selected _ Cs Rs Ns h V D p)
 (ArithmeticSupportedPrefixCapacity.selected _ Ct Rt Nt h V D q)
 CV DH UD FD PF HW HX HR HE).
Defined.
Definition environment_for S Lo m Cb k E
 (MS:derives G (ArithmeticCheckerFacts.model (ArithmeticHereditaryNormalSetup.syntax_bound S)
 (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q N Lo r m Cb n Db d k E l F Z)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q K U r m Cb n Db (Succ d)
 (Succ k) (ArithmeticCheckerProgram.binary StructuralCodes.GExtend E A)
 (Succ l) (ArithmeticCheckerProgram.binary StructuralCodes.GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 eapply (ArithmeticSupportedLiftEnvironment.construct_for retained).
 - apply ready;eapply and_left;eapply and_right;exact HE.
 - exact MS.
 - exact HE.
 - exact HW.
 - apply ArithmeticJointWorkerHelpers.source_normal.
 - apply ArithmeticJointWorkerHelpers.source_entry.
 - apply scope_capacity.
Defined.
End FixedInstances.
End Mode.
Definition environment := environment_for false.
End ArithmeticSupportedLiftReady.
Print Assumptions ArithmeticSupportedLiftReady.ready.
Print Assumptions ArithmeticSupportedLiftReady.environment.

Print Assumptions ArithmeticSupportedLiftReady.covered.
Print Assumptions ArithmeticSupportedLiftReady.covered_environment.
