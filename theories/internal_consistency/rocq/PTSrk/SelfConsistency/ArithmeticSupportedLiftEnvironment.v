(** Complete preservation of supported environments across an actual full
    binder lift: scope, normality and every original source lookup. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticLiftedEnvironmentSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedLiftFrame
 ArithmeticSupportedLiftAllEntries ArithmeticSupportedLiftEnvironmentFacts.
Module ArithmeticSupportedLiftEnvironment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSupportedLiftFrame.ArithmeticSupportedLiftFrame.
Section Mode.
Variable retained:bool.
Definition construct_for G S W P Q K Lo L r m C n D d k E l F A T Z Y
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (MR:derives G (model (ArithmeticHereditaryNormalSetup.syntax_bound S) (ArithmeticHereditaryNormalSetup.syntax_table S)
  (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q (ArithmeticBoundedWorkerSetup.source W)
  Lo r m C n D d k E l F Z))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced (ArithmeticBoundedWorkerSetup.source W) r l Z A T))
 (CN:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound (ArithmeticBoundedWorkerSetup.source W))
  (ArithmeticHereditaryNormalSetup.normal_bound K)))
 (CE:derives G (Le (ArithmeticHereditaryNormalSetup.entry_bound (ArithmeticBoundedWorkerSetup.source W))
  (ArithmeticHereditaryNormalSetup.entry_bound K)))
 (HC:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope
  [ArithmeticBoundedWorkerSyntax.range_bound W;ArithmeticBoundedWorkerSyntax.range_bound W;ArithmeticBoundedWorkerSyntax.range_bound W])
  (ArithmeticHereditaryNormalSetup.worker_bound K))) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q K L r m C n D (Succ d)
  (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 pose proof (and_left _ _ _ HE) as HS.
 apply and_intro;[exact (ArithmeticSupportedLiftEnvironmentFacts.scoped G W P Q K L d l F T Z Y k HF HS HC)|].
 apply and_intro;[exact (ArithmeticSupportedLiftEnvironmentFacts.normal G W P Q K L d l F T Z Y k HF HS CN CE)|].
 exact ((ArithmeticSupportedLiftAllEntries.construct_for retained) G S W P Q K Lo L r m C n D d k E l F A T Z Y HF MR
  (and_right _ _ _ (and_right _ _ _ HE)) HW).
Defined.
End Mode.
Definition construct := construct_for false.
End ArithmeticSupportedLiftEnvironment.
Print Assumptions ArithmeticSupportedLiftEnvironment.construct.
