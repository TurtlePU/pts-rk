(** Fresh and successor entries from an arbitrary original source observation.
    Recover the exact source Shift and its data bound from the old replacement. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticLiftedEnvironmentSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticBoundedWorkerSetup ArithmeticBoundedSourceShift ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedLiftFrame
 ArithmeticSupportedLiftSuccessor ArithmeticSupportedLiftFresh.
Module ArithmeticSupportedLiftObserved.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSupportedLiftFrame.ArithmeticSupportedLiftFrame.
Section Mode.
Variable retained:bool.
Definition fresh_for G W P Q K L B R r m C n D d l F T Z Y a b
 (HF:derives G (frame W P Q K L d l F T Z Y)) (MR:derives G (model B R (Succ B)))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced (ArithmeticBoundedWorkerSetup.source W) r l Z a T))
 (HS:derives G (fact R (Succ B) Shift [Zero;a;b])) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q K L r m C n D (Succ d) (Succ l)
  (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y) Zero b).
Proof.
 pose proof (ArithmeticBoundedSourceShift.replacement G W B R r l Z a T b
  (worker_models G W P Q K L d l F T Z Y HF) MR HW HS) as HShift.
 exact ((ArithmeticSupportedLiftFresh.construct_for retained) G W P Q K L r m C n D d l F T Z Y a b HF HW
  (and_left _ _ _ HShift) (and_right _ _ _ HShift)).
Defined.
Definition value_for G W P Q K Lo L B R r m C n D d l F T Z Y i a u v b
 (HF:derives G (frame W P Q K L d l F T Z Y)) (MR:derives G (model B R (Succ B)))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.value_for retained) P Q (ArithmeticBoundedWorkerSetup.source W)
  Lo r m C n D d l F Z i a u v))
 (HS:derives G (fact R (Succ B) Shift [Zero;a;b])) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q K L r m C n D (Succ d) (Succ l)
  (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i) b).
Proof.
 pose proof (ArithmeticBoundedSourceShift.replacement G W B R r l Z a v b
  (worker_models G W P Q K L d l F T Z Y HF) MR (and_left _ _ _ (and_right _ _ _ HE)) HS) as HShift.
 exact ((ArithmeticSupportedLiftSuccessor.value_for retained) G W P Q K Lo L r m C n D d l F T Z Y i a u v b HF HE
  (and_left _ _ _ HShift) (and_right _ _ _ HShift)).
Defined.
Definition successor_for G W P Q K Lo L B R r m C n D d l F T Z Y i a b
 (HF:derives G (frame W P Q K L d l F T Z Y)) (MR:derives G (model B R (Succ B)))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q (ArithmeticBoundedWorkerSetup.source W)
  Lo r m C n D d l F Z i a))
 (HS:derives G (fact R (Succ B) Shift [Zero;a;b])) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q K L r m C n D (Succ d) (Succ l)
  (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i) b).
Proof.
 pose proof (push 2 Lo G _ HF) as PHF;unfold raise in PHF;rewrite frame_rename in PHF.
 pose proof (push 2 Lo G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (push 2 Lo G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
 eapply eliminate;[|exact HE].
 unfold raise;rewrite (ArithmeticSupportedEnvironmentSyntax.witness_rename_for retained),binary_rename,
  ArithmeticLiftedEnvironmentSyntax.lifted_rename;cbn [rename_term].
 eapply (value_for _ (ArithmeticBoundedWorkerSetup.up_parameters 2 W)
  (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
  (ArithmeticHereditaryNormalSetup.up_parameters 2 K));[relax PHF|relax PMR|apply here|relax PHS].
Defined.
End Mode.
Definition fresh := fresh_for false.
Definition value := value_for false.
Definition successor := successor_for false.
End ArithmeticSupportedLiftObserved.
Print Assumptions ArithmeticSupportedLiftObserved.fresh.
Print Assumptions ArithmeticSupportedLiftObserved.successor.
