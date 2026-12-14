(** Choose finite carriers for both guarded substitutions before either
    output is opened. Scope and data bounds are recovered from source rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticScopeCarrier ArithmeticAuxiliaryScope ArithmeticSubstitutionModelRecovery
 ArithmeticWorkerBodyZeroOutputs ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticTypedSingleSetup ArithmeticFusedRankOneBeta
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFusedBetaReset ArithmeticTypedLiftSetup ArithmeticGuardedArgumentWorker.
Module ArithmeticGuardedArgumentCarriers.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation source:=ArithmeticTypedSingleSetup.source.
Local Abbreviation young:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation target:=ArithmeticTypedSingleSetup.target.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation cost:=ArithmeticFusedRankOneBeta.expense.
Local Abbreviation room:=ArithmeticFusedRankOneBeta.room.
Local Abbreviation size:=ArithmeticSubstitutionModelRecovery.size.
Local Abbreviation scope:=ArithmeticScopeCarrier.scope_limit.
Local Abbreviation data N d n t U:=(ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N)(syntax_table N) d n t U).
Definition budget H n D A t C U c:=let P:=source H in let d:=normal_bound P in ArithmeticFusedZeroSelection.sum
 [cost (young H)(target H) n D A t A C U;cost (young H)(target H) n D A C A (srt c) U;syntax_bound P;size d;scope d].
Lemma budget_ren H n D A t C U c f:rename_term f (budget H n D A t C U c)=budget (ArithmeticTypedSingleSetup.rename_parameters f H)
 (rename_term f n)(rename_term f D)(rename_term f A)(rename_term f t)(rename_term f C)(rename_term f U)(rename_term f c).
Proof. unfold budget;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite !ArithmeticFusedRankOneBeta.expense_ren,ArithmeticArgumentPruning.unary_rename,
 ArithmeticSubstitutionModelRecovery.size_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Definition reserve H N n D A t C U c:=let d:=normal_bound (source H) in And (room (young H)(target H) N n D A t A C U)
 (And (room (young H)(target H) N n D A C A (srt c) U)(And (Le (syntax_bound (source H))(syntax_bound N))
 (And (Le (size d)(syntax_bound N))(Le (scope d)(syntax_bound N))))).
Definition covered G H W R V T I n D A t C U c (L:derives G (Le (budget H n D A t C U c) W)):
 derives G (reserve H (ArithmeticTypedModelSyntax.instance W R V T I) n D A t C U c).
Proof.
 unfold reserve,room;repeat apply and_intro;first
 [eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];eapply transitive;[|exact L];unfold budget;ArithmeticFusedZeroSelection.pick
 |eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];eapply transitive;[|exact L];unfold budget;ArithmeticFusedZeroSelection.pick
 |eapply transitive;[|exact L];unfold budget;ArithmeticFusedZeroSelection.pick].
Qed.
Definition data_from_source G P N n t U (M:derives G (conditions P))(O:derives G (conditions N))
 (Old:derives G (Le (syntax_bound P)(syntax_bound N)))(Z:derives G (Le (size (normal_bound P))(syntax_bound N)))
 (S0:derives G (Le (scope (normal_bound P))(syntax_bound N)))(F:derives G (nf P (Succ n) t))(E:derives G (nf P n U)):
 derives G (data N (normal_bound P) n t U).
Proof.
 pose proof (ArithmeticCheckerFacts.field_bound G (normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Succ n;t] 0 F) as d.
 pose proof (ArithmeticCheckerFacts.field_bound G (normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Succ n;t] 1 F) as dt.
 pose proof (ArithmeticCheckerFacts.field_bound G (normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;U] 0 E) as a.
 pose proof (ArithmeticCheckerFacts.field_bound G (normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;U] 1 E) as du.
 apply ArithmeticDiscreteOrder.reflects in d,dt,a,du.
 apply and_intro;[exact Z|apply and_intro;[|apply and_intro;[|apply and_intro;[exact a|apply and_intro;assumption]]]].
 - eapply (ArithmeticAuxiliaryScope.normal_scope G true (normal_bound P)(syntax_bound P)(syntax_bound N)(syntax_table P)(normal_table P)(syntax_table N));[exact Old|exact (original_model _ _ M)|exact (original_model _ _ O)|exact (normal_model _ _ M)|exact F|eapply ArithmeticScopeCarrier.head_bound;[exact S0|exact d|exact dt]].
 - eapply (ArithmeticAuxiliaryScope.normal_scope G true (normal_bound P)(syntax_bound P)(syntax_bound N)(syntax_table P)(normal_table P)(syntax_table N));[exact Old|exact (original_model _ _ M)|exact (original_model _ _ O)|exact (normal_model _ _ M)|exact E|eapply ArithmeticScopeCarrier.head_bound;[exact S0|exact a|exact du]].
Qed.
End ArithmeticGuardedArgumentCarriers.
Print Assumptions ArithmeticGuardedArgumentCarriers.covered.
Print Assumptions ArithmeticGuardedArgumentCarriers.data_from_source.
