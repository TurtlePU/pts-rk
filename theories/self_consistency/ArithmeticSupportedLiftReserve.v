(** Reserve the binder setup uniformly. Prefix depth d and resource index i
    are distinct; d <= i is preserved when the binder is entered. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticMultiplicationOrder ArithmeticCallBounds ArithmeticTreeCodes ArithmeticPairEnvelope
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorkerLift
 ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticJointWorkerIteration ArithmeticJointWorkerHelpers ArithmeticJointWorkerReserve
 ArithmeticTypingOffsetSetup ArithmeticTypedOffsetPrefix ArithmeticLiftedEnvironmentSyntax ArithmeticSupportedEnvironmentSyntax
 ArithmeticSupportedLiftFrame ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftInstances ArithmeticSupportedLiftReady.
Module ArithmeticSupportedLiftReserve.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope.
Definition helper_monotone G B b h i j (HI:derives G (Le i j)) :
 derives G (Le (ArithmeticJointWorkerReserve.helper_limit B b h i) (ArithmeticJointWorkerReserve.helper_limit B b h j)).
Proof. apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone;exact HI. Defined.
Section Mode.
Variable retained:bool.
Section NumericInvariant.
Context (G:list formula) (N:ArithmeticHereditaryNormalSetup.parameters) (B b i h L C:term).
Context (HB:derives G (Le (numeral 5) b)) (HL:derives G (Le (numeral 5) L))
 (HI:derives G (Le (Succ i) h))
 (HS:derives G (envelope (ArithmeticJointWorkerIteration.budget b i) L))
 (HN:derives G (envelope L (ArithmeticHereditaryNormalSetup.worker_bound N)))
 (HC:derives G (envelope L C))
 (HH:derives G (ArithmeticJointWorkerReserve.helpers B b h i N)).
Let U:=ArithmeticJointWorkerData.next_data N L C.
Let D:=ArithmeticJointWorkerReserve.data_limit b h.
Let V:=ArithmeticJointWorkerReserve.helper_limit B b h h.
Definition data_bound : derives G (Le U D).
Proof. exact (ArithmeticJointWorkerReserve.update_limit G N b i h L C HB HL HI HS HN HC). Defined.
Definition completion_bound : derives G (Le (ArithmeticBoundedWorkerLimits.completion_limit N L) V).
Proof.
 pose proof (ArithmeticJointWorkerReserve.increment_bound G N b i h L C HB HL HI HS HN HC) as HA.
 pose proof (ArithmeticJointWorkerHelpers.syntax_reserve G N L U B
  (ArithmeticJointWorkerReserve.increment b h) i (and_left _ _ _ HH) HA) as HX.
 eapply transitive;[exact (ArithmeticJointWorkerHelpers.syntax_cover G N L U)|].
 eapply transitive;[exact HX|exact (helper_monotone G B b h (Succ i) h HI)].
Defined.
Definition input_bound E (HE:derives G (Le E C)) : derives G (Le E D).
Proof. eapply transitive;[exact HE|];eapply transitive;[exact (ArithmeticJointWorkerDataGuards.input G N L C)|exact data_bound]. Defined.
Definition extended_context r l Z A T E j (HE:derives G (Le E C))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T)) :
 derives G (Le (ArithmeticCheckerProgram.binary GExtend E (nth j [r;l;Z;A;T] Zero)) D).
Proof.
 eapply transitive;[|exact data_bound].
 apply ArithmeticJointWorkerDataGuards.context;[exact HE|].
 eapply transitive;[exact (ArithmeticSupportedLiftInstances.original_field G N r l Z A T j HW)|].
 apply forget_successor,forget_successor,ArithmeticBoundedWorkerLimits.data_cover_0.
Defined.
Context (Cs Rs Ns Ct Rt Nt:term) (w p q z:nat->term).
Let W:=ArithmeticSupportedLiftInstances.worker N L w.
Let P:=ArithmeticSupportedLiftNumerics.selected Cs Rs Ns h V D p.
Let Q:=ArithmeticSupportedLiftNumerics.selected Ct Rt Nt h V D q.
Let K:=ArithmeticSupportedLiftInstances.output N L C z.
Context (d l F r A T Z Y n Db:term)
 (MW:derives G (ArithmeticBoundedWorkerSetup.conditions W))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (DI:derives G (Le d i)) (FC:derives G (Le F C))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state Q n Db d F))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (HX:derives G (ArithmeticBoundedWorkerLift.envshift W Z Y))
 (HR:derives G (ArithmeticBoundedWorkerSyntax.rooted W l Z (ArithmeticLiftedEnvironmentSyntax.lifted Y))).
Definition prefix_depth : derives G (Le (Succ d) h).
Proof. eapply transitive;[apply successor_monotone;exact DI|exact HI]. Defined.
Definition ready (HE:derives G (ArithmeticHereditaryNormalSyntax.environment N l Z)) :
 derives G (ArithmeticSupportedLiftFrame.frame W P Q K U d l F T Z Y).
Proof.
 exact (ArithmeticSupportedLiftReady.ready N L C Cs Rs Ns Ct Rt Nt h V D w p q z G d l F r A T Z Y n Db
 MW MP MQ MK completion_bound prefix_depth data_bound (input_bound F FC) PF HW HX HR HE).
Defined.
Definition environment_for S Lo m Cb k E
 (MS:derives G (ArithmeticCheckerFacts.model (ArithmeticHereditaryNormalSetup.syntax_bound S)
 (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q N Lo r m Cb n Db d k E l F Z)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q K U r m Cb n Db (Succ d)
 (Succ k) (ArithmeticCheckerProgram.binary GExtend E A) (Succ l)
 (ArithmeticCheckerProgram.binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 exact ((ArithmeticSupportedLiftReady.environment_for retained) N L C Cs Rs Ns Ct Rt Nt h V D w p q z G d l F r A T Z Y n Db
 MW MP MQ MK completion_bound prefix_depth data_bound (input_bound F FC) PF HW HX HR S Lo m Cb k E MS HE).
Defined.
End NumericInvariant.
End Mode.
Definition environment := environment_for false.
End ArithmeticSupportedLiftReserve.
Print Assumptions ArithmeticSupportedLiftReserve.completion_bound.
Print Assumptions ArithmeticSupportedLiftReserve.extended_context.
Print Assumptions ArithmeticSupportedLiftReserve.ready.
Print Assumptions ArithmeticSupportedLiftReserve.environment.
