(** Only lambda-valued entries need a source classifier. Actual shifts
    reflect lambda heads; fresh prefix variables cannot have one. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedShiftLambda ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup ArithmeticPrefixVariableSyntax ArithmeticPrefixVariableOperations
 ArithmeticPrefixClassifierSyntax ArithmeticPrefixClassifierOperations.
Module ArithmeticPrefixClassifierHeads.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin.ArithmeticTypingOffsetOrigin ArithmeticPrefixClassifierSyntax.ArithmeticPrefixClassifierSyntax.
Definition advance G P B R r m C d A V u z
 (HP:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (HE:derives G (Imp (ArithmeticTypedEnvironmentSyntax.lambda u) (entry P r m C d A)))
 (HU:derives G (fact R (Succ B) Shift [Zero;u;z]))
 (HA:derives G (shifted P Zero A V)) :
 derives G (Imp (ArithmeticTypedEnvironmentSyntax.lambda z) (entry P r m C (Succ d) V)).
Proof.
 apply imp_intro;eapply ArithmeticPrefixClassifierOperations.advance;[relax HP|relax HD| |relax HA].
 eapply imp_elim;[relax HE|].
 eapply ArithmeticTypedShiftLambda.reflect;[relax MR|relax HU|apply here].
Defined.
Definition variable G P B R L r m C d A n D u V
 (HV:derives G (ArithmeticPrefixVariableSyntax.entry B R L n D u V)) :
 derives G (Imp (ArithmeticTypedEnvironmentSyntax.lambda u) (entry P r m C d A)).
Proof.
 apply imp_intro;apply false_elim;eapply imp_elim;
 [relax (ArithmeticPrefixVariableOperations.not_lambda G B R L n D u V HV)|apply here].
Defined.
End ArithmeticPrefixClassifierHeads.
Print Assumptions ArithmeticPrefixClassifierHeads.advance.
Print Assumptions ArithmeticPrefixClassifierHeads.variable.
