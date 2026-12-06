(** Recover literal Normal and AtomicNormal in arbitrary destination models
    by bounded raw-code induction, preserving original annotated Scope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax
  ArithmeticAuxiliaryScopeSyntax ArithmeticTypingScopeSteps ArithmeticNormalScopeSteps.
From PTSrk.SelfConsistency Require Import ArithmeticRawNormalRecoverySyntax ArithmeticRawNormalRecoverySteps ArithmeticCallSyntax.
Module ArithmeticRawNormalRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticAuxiliaryScopeSyntax.ArithmeticAuxiliaryScopeSyntax.
Import ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticRawNormalRecoverySyntax.ArithmeticRawNormalRecoverySyntax.
Definition at_step G normal V R m T W U Z Q D t
 (MT:derives G (model V R m T (Succ V)))
 (MU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
 (MQ:derives G (model Z U (Succ W) Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HP:derives G (before (property V T W U Z Q D) t)) : derives G (at_code normal V T W U Z Q D t).
Proof.
 pose proof (push 1 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 1 V G _ MU) as PU;unfold raise in PU;rewrite ArithmeticCheckerFacts.model_rename in PU.
 pose proof (push 1 V G _ MQ) as PQ;unfold raise in PQ;rewrite model_rename in PQ.
 pose proof (push 1 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 1 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 destruct normal.
 - eapply ArithmeticRawNormalRecoverySteps.normal_step;[relax PT|relax PU|relax PQ|relax PC|relax PP|apply under,here|apply here|do 2 apply under;apply here].
 - eapply ArithmeticRawNormalRecoverySteps.atomic_step;[relax PT|relax PU|relax PQ|relax PC|relax PP|apply under,here|apply here|do 2 apply under;apply here].
Defined.
Definition all_recovered G V R m T W U Z Q D
 (MT:derives G (model V R m T (Succ V)))
 (MU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
 (MQ:derives G (model Z U (Succ W) Q (Succ Z)))
 (HC:derives G (Le (limit D) Z)) : derives G (All (property V T W U Z Q D)).
Proof.
 apply course_of_values;[apply joint_bounded|].
 pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ S MU) as PU;rewrite ArithmeticCheckerFacts.model_rename in PU.
 pose proof (renaming _ _ S MQ) as PQ;rewrite model_rename in PQ.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 apply all_intro,imp_intro.
 match goal with |-derives ?C _=>assert (HP:derives C (before
 (property (shift_term V) (shift_term T) (shift_term W) (shift_term U) (shift_term Z) (shift_term Q) (shift_term D)) (Var 0))) by
 (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V T W U Z Q D));apply here) end.
 apply and_intro;
 (eapply at_step;[relax PT|relax PU|relax PQ|relax PC|exact HP]).
Defined.
Definition recover G normal V R m T W U Z Q D n t
 (MT:derives G (model V R m T (Succ V)))
 (MU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
 (MQ:derives G (model Z U (Succ W) Q (Succ Z)))
 (HC:derives G (Le (limit D) Z))
 (HF:derives G (fact T (Succ V) (normal_op normal) [n;t]))
 (HS:derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]))
 (HB:derives G (Le (invoke Scope [n;t]) D)) : derives G (fact Q (Succ Z) (normal_op normal) [n;t]).
Proof.
 pose proof (all_elim G _ t (all_recovered G V R m T W U Z Q D MT MU MQ HC)) as HA;rewrite property_inst in HA.
 eapply use_at;[|exact HF|exact HS|exact HB].
 destruct normal;[eapply and_left;exact HA|eapply and_right;exact HA].
Defined.
Definition inputs (f:nat->term):=And (model (f 0) (f 1) (f 2) (f 3) (Succ (f 0)))
 (And (ArithmeticCheckerFacts.model (f 4) (f 5) (Succ (f 4)))
 (And (model (f 6) (f 5) (Succ (f 4)) (f 7) (Succ (f 6))) (Le (limit (f 8)) (f 6)))).
Definition conclusion normal (f:nat->term):=point normal (f 0) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 10) (f 9).
Definition construct G normal f (HI:derives G (inputs f)) : derives G (conclusion normal f).
Proof.
 unfold conclusion,point;do 3 apply imp_intro.
 eapply (recover _ normal (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10));
 [do 3 apply under;eapply and_left;exact HI|
 do 3 apply under;eapply and_left;eapply and_right;exact HI|
 do 3 apply under;eapply and_left;do 2 eapply and_right;exact HI|
 do 3 apply under;do 3 eapply and_right;exact HI|
 do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition sentence normal:=ArithmeticQuantifierBlocks.alls 11
 (Imp (inputs (fun z=>Var (10-z))) (conclusion normal (fun z=>Var (10-z)))).
Definition closed normal : derives [] (sentence normal).
Proof. unfold sentence;do 11 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticRawNormalRecovery.
Print Assumptions ArithmeticRawNormalRecovery.closed.
Print Assumptions ArithmeticRawNormalRecovery.recover.
