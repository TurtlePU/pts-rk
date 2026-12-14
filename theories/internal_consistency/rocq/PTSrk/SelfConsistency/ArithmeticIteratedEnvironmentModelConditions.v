(** The explicit acyclic bounds discharge every literal model-cover condition. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFiniteSetActions ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentModelSyntax ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticOffsetShiftProgram ArithmeticOffsetEnvironmentProgram ArithmeticVariableEnvironmentProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendShiftSyntax.
Module ArithmeticIteratedEnvironmentModelConditions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds.ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentModelSyntax.ArithmeticIteratedEnvironmentModelSyntax.
Definition from_models G B W R T A O S U M F V I
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (MA:derives G (ArithmeticCheckerFacts.model (offset_limit B) A (Succ (offset_limit B))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (offset_limit B) A (Succ (offset_limit B)) O (Succ (offset_limit B))))
 (MS:derives G (ArithmeticCheckerFacts.model (completion_limit B W) S (Succ (completion_limit B W))))
 (MU:derives G (ArithmeticHereditaryFacts.model (completion_limit B W) S (Succ (completion_limit B W)) U (Succ (completion_limit B W))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (map_limit B W) O (Succ (offset_limit B)) M (Succ (map_limit B W))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (append_limit B W) Zero Zero F (Succ (append_limit B W))))
 (MV:derives G (ArithmeticHereditaryFacts.model (target_limit B W) S (Succ (completion_limit B W)) V (Succ (target_limit B W))))
 (MI:derives G (ArithmeticVariableEnvironmentProgram.model (completion_limit B W) S (Succ (completion_limit B W)) I (Succ (completion_limit B W))))
: derives G (point B W R T A O S U M F V I).
Proof.
 unfold point,conditions.
 apply and_intro.
 - unfold ArithmeticOffsetEnvironmentSetup.conditions.
   apply and_intro.
   + unfold ArithmeticOffsetShiftCoherenceSetup.conditions.
     apply and_intro;[exact MA|].
     apply and_intro;[exact MO|].
     apply and_intro;[exact MS|apply ArithmeticIteratedEnvironmentBounds.interchange_cover].
   + apply and_intro;[exact MR|].
     apply and_intro;[exact MT|].
     apply and_intro;[exact MM|].
     apply and_intro;[exact MU|].
     apply and_intro;[apply reflexive|].
     apply and_intro;[apply ArithmeticIteratedEnvironmentBounds.scope_cover|].
     apply and_intro;[apply reflexive|apply ArithmeticIteratedEnvironmentBounds.map_cover].
 - apply and_intro;[apply ArithmeticIteratedEnvironmentBounds.map_shift_cover|].
   apply and_intro;[exact MV|].
   apply and_intro;[exact MF|].
   apply and_intro;[apply ArithmeticIteratedEnvironmentBounds.completion_cover|].
   apply and_intro;[apply reflexive|].
   apply and_intro;[apply ArithmeticIteratedEnvironmentBounds.append_cover|].
   apply and_intro;[apply ArithmeticIteratedEnvironmentBounds.append_shift_cover|].
   apply and_intro;[exact MI|apply ArithmeticIteratedEnvironmentBounds.identity_cover].
Defined.

End ArithmeticIteratedEnvironmentModelConditions.
Print Assumptions ArithmeticIteratedEnvironmentModelConditions.from_models.
