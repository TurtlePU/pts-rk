(** Reuse a flat spine's previous result in the fixed environment observer K,
    even when its typing was computed in a larger observer S. Both literal
    binder calls are reconstructed locally from the original visible fields. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticFusedSpineExtension ArithmeticFusedSpineImages ArithmeticFusedSpineTyping
 ArithmeticFusedSpineHead ArithmeticFusedSpineOrigin ArithmeticFusedRankOneEnvironmentReplay ArithmeticFusedZeroReentry ArithmeticFusedZeroVisibleBudget ArithmeticUniformRawReplacement
 ArithmeticTypingScopes ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticSupportedLiftResult.
Module ArithmeticFusedSpineReplay.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation Pi:=(binary TPi).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition resources O K S w:=let d:=Add (normal_bound O) (syntax_bound O) in And (ArithmeticFusedSpineTyping.observer K S)
 (And (conditions O) (And (Le (normal_bound K) (normal_bound S)) (And (Le (entry_bound K) (entry_bound S))
 (And (Le (ArithmeticScopeCarrier.scope_limit d) (syntax_bound S)) (And (Le (ArithmeticNormalCallBounds.both_head d d) (normal_bound S))
 (And (ArithmeticFusedZeroReentry.reserve K w) (ArithmeticFusedSpineHead.room K K w))))))).
Definition history O K S w n k C E t A y Y:=And (typing O k C t A) (And (normal O k t) (And (ArithmeticFusedSpineExtension.state K n k E)
 (And (ArithmeticFusedSpineImages.images K k E) (And (ArithmeticFusedZeroVisibleBudget.fields w n k E t A)
 (And (replaced S Zero n E t y) (replaced S Zero n E A Y)))))).
Definition rebuild G O K S w n k C E t A y Y (R:derives G (resources O K S w)) (H:derives G (history O K S w n k C E t A y Y)):
 derives G (And (replaced K Zero n E t y) (replaced K Zero n E A Y)).
Proof.
 assert (M:derives G (ArithmeticFusedSpineTyping.observer K S)) by (get R). assert (MO:derives G (conditions O)) by (get R).
 assert (MK:derives G (conditions K)) by (get M). assert (MS:derives G (conditions S)) by (get M).
 assert (EB:derives G (ArithmeticFusedSpineExtension.state K n k E)) by (get H).
 assert (B:derives G (ArithmeticFusedZeroVisibleBudget.fields w n k E t A)) by (get H).
 pose proof (ArithmeticTypingScopes.typing_scopes G (normal_bound O) (syntax_bound O) (syntax_bound S) (normal_bound S) (syntax_table O) (syntax_table S)
 (normal_table O) (normal_table S) k C t A ltac:(get R) ltac:(get R) (original_model _ _ MO) (original_model _ _ MS) (normal_model _ _ MO) (normal_model _ _ MS) ltac:(get H)) as SC.
 pose proof (ArithmeticTypedDestinationCarriers.worker G K S EnvScope [n;k;E] MK MS ltac:(get M) ltac:(get M) ltac:(get EB)) as ES.
 pose proof (ArithmeticTypedDestinationCarriers.normal_environment G K S n E MK MS ltac:(get M) ltac:(get R) ltac:(get R) ltac:(get EB)) as EN.
 apply and_intro;[eapply (ArithmeticFusedZeroReentry.recover G S K w n k E t y)|eapply (ArithmeticFusedZeroReentry.recover G S K w n k E A Y)].
 all: unfold ArithmeticFusedZeroReentry.inputs;apply and_intro;[exact MS|apply and_intro;[exact MK|apply and_intro]].
 all: first [unfold ArithmeticUniformRawReplacement.inputs;apply and_intro;[exact (original_model _ _ MS)|apply and_intro;[exact (worker_model _ _ MS)|apply and_intro;[exact ES|do 4 (apply and_intro;[first [get SC|get B]|]);get B]]]
 |do 4 (apply and_intro;[first [get H|exact EN|get R|get M]|]);get M].
Defined.
Definition discover G O K S w n k C E F t A ann v U V (R:derives G (resources O K S w)) (H:derives G (history O K S w n k C E t A (Lam ann v) (Pi U V)))
 (MAP:derives G (ArithmeticSupportedLiftResult.shifted K E F)):
 derives G (And (ArithmeticFusedSpineOrigin.result O K k C n E F t A v U V)
 (And (Le (Lam ann v) (ArithmeticUniformRawReplacement.size w)) (Le (Pi U V) (ArithmeticUniformRawReplacement.size w)))).
Proof.
 assert (M:derives G (ArithmeticFusedSpineTyping.observer K S)) by (get R). assert (MO:derives G (conditions O)) by (get R).
 assert (MK:derives G (conditions K)) by (get M). assert (MS:derives G (conditions S)) by (get M).
 assert (B:derives G (ArithmeticFusedZeroVisibleBudget.fields w n k E t A)) by (get H). assert (EB:derives G (ArithmeticFusedSpineExtension.state K n k E)) by (get H).
 pose proof (rebuild _ O K S w n k C E t A (Lam ann v) (Pi U V) R H) as OLD.
 apply and_intro.
 - eapply (ArithmeticFusedSpineOrigin.root G O K K w k C n E F t A ann v U V).
   + unfold ArithmeticFusedSpineOrigin.environment;do 6 (apply and_intro;[first [assumption|get H|get OLD]|]);get OLD.
   + get R.
   + unfold ArithmeticFusedRankOneEnvironmentReplay.inputs;do 3 (apply and_intro;[first [get EB|get B]|]);get B.
   + get H.
 - eapply (ArithmeticFusedZeroVisibleBudget.both G O K S w n k C E t A (Lam ann v) (Pi U V));unfold ArithmeticFusedZeroVisibleBudget.observed;
   do 7 (apply and_intro;[first [assumption|get H|get EB]|]);exact B.
Defined.
End ArithmeticFusedSpineReplay.
Print Assumptions ArithmeticFusedSpineReplay.discover.
