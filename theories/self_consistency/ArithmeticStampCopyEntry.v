(** One concrete instance of hereditary copying from the original
    argument. The input body and argument may have different redex caps. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCapWidening ArithmeticRankStampShiftSupply ArithmeticRankStampBudget ArithmeticOffsetShiftBridge ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionModels ArithmeticRankedSubstitution ArithmeticStampCopySubstitution ArithmeticStampCopyResult ArithmeticStampCopyStorage.
Module ArithmeticStampCopyEntry.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionModels.ArithmeticRankedSubstitutionModels.
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size.
Theorem entry G p P V S E w n d N t l g h k m u (CT:ArithmeticStampCopyStorage.tables G p) (F:fixed G p) (C:derives G (ArithmeticOffsetSubstitutionSetup.conditions P))
 (Room:derives G (Le (p 0) (ArithmeticOffsetSubstitutionSetup.source_bound P))) (ScopeArg:derives G (check (ArithmeticOffsetSubstitutionSetup.source_table P) (Succ (ArithmeticOffsetSubstitutionSetup.source_bound P)) Scope [n;p 17]))
 (M:derives G (model V E w S)) (A:derives G (fact S V (p 9) n (p 17) (p 11) (p 10) (p 12))) (Width:derives G (Le (size V (p 7)) (p 4)))
 (SM:derives G (model_at p)) (O:derives G (ArithmeticRankedRedexCases.entry p d N t l g h)) (Old:derives G (Le d (p 9)))
 (Select:derives G (chosen p N k t l)) (H:derives G (replaced p k (p 17) t u)) (Sc:derives G (scoped p m u)):derives G (ArithmeticStampCopyResult.output p k t l m u g h).
Proof.
 pose proof (realize G p P V S E w n F C Room ScopeArg M A Width) as R.
 eapply (ArithmeticStampCopySubstitution.substitute G (coupled p P) d N t l g h k Zero m (p 17) u);[exact SM|exact R|constructor;[exact (ArithmeticStampCopyStorage.graph CT)|exact (ArithmeticStampCopyStorage.room CT)]|exact O|].
 apply and_intro;[exact Old|apply and_intro;[apply zero|apply and_intro;[exact Select|apply and_intro;[|apply and_intro;[exact H|exact Sc]]]]].
 exact (ArithmeticOffsetShiftBridge.zero_fact G (ArithmeticOffsetSubstitutionSetup.coherence P) _ _ n Zero (p 17) (ArithmeticOffsetSubstitutionSetup.coherence_conditions G P C) (ArithmeticOffsetSubstitutionSetup.source_model G P C) (ArithmeticOffsetSubstitutionSetup.offset_capacity G P C) (zero G n) ScopeArg).
Qed.
Theorem different_caps G p P V S E w T old n d N t l g h k m u (CT:ArithmeticStampCopyStorage.tables G p) (F:fixed G p) (C:derives G (ArithmeticOffsetSubstitutionSetup.conditions P))
 (Room:derives G (Le (p 0) (ArithmeticOffsetSubstitutionSetup.source_bound P))) (ScopeArg:derives G (check (ArithmeticOffsetSubstitutionSetup.source_table P) (Succ (ArithmeticOffsetSubstitutionSetup.source_bound P)) Scope [n;p 17]))
 (M:derives G (model V E w S)) (A:derives G (fact S V old n (p 17) (p 11) (p 10) (p 12))) (ArgCap:derives G (Le old (p 9)))
 (New:derives G (model (ArithmeticRankedCapWidening.cap V (p 9)) E w T)) (Width:derives G (Le (size (ArithmeticRankedCapWidening.cap V (p 9)) (p 7)) (p 4)))
 (SM:derives G (model_at p)) (O:derives G (ArithmeticRankedRedexCases.entry p d N t l g h)) (Old:derives G (Le d (p 9)))
 (Select:derives G (chosen p N k t l)) (H:derives G (replaced p k (p 17) t u)) (Sc:derives G (scoped p m u)):derives G (ArithmeticStampCopyResult.output p k t l m u g h).
Proof.
 eapply entry;[exact CT|exact F|exact C|exact Room|exact ScopeArg|exact New| |exact Width|exact SM|exact O|exact Old|exact Select|exact H|exact Sc].
 exact (ArithmeticRankedCapWidening.widen G V S E w (ArithmeticRankedCapWidening.cap V (p 9)) T old (p 9) n (p 17) (p 11) (p 10) (p 12) M New A ArgCap (reflexive G _)).
Qed.
End ArithmeticStampCopyEntry.
Print Assumptions ArithmeticStampCopyEntry.different_caps.
