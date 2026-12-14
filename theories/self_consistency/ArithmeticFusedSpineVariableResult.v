(** Downward recovery for a computed argument whose final value is a
    variable. Invert the actual typing at the later observer, complete
    its lookup in the earlier observer, and install both judgments there. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalModelExistence
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedWorkerRow ArithmeticFusedCompactVariableOrigin
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingInversion ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticFusedDataEnvironment ArithmeticFusedContextRecovery
 ArithmeticScopeCarrier ArithmeticWellFormedScope ArithmeticFusedZeroSelection ArithmeticFusedZeroFrameWitnesses ArithmeticContextLookupRecovery ArithmeticContextLookupModelSyntax
 ArithmeticNaturalHeadRecovery ArithmeticNumericRecovery ArithmeticScopeConstructors ArithmeticNormalCallBounds ArithmeticTypingLocalConstructors ArithmeticNormalConstructors.
Module ArithmeticFusedSpineVariableResult.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation var:=(unary TVar).
Local Abbreviation orig K op xs:=(ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) op xs).
Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation compact:=ArithmeticFusedDataEnvironment.context_limit.
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition wide K n D:=ArithmeticFusedZeroSelection.sum [syntax_bound K;ArithmeticScopeCarrier.scope_limit (normal_bound K);invoke Context [n;D]].
Lemma wide_ren K n D f:rename_term f (wide K n D)=wide (rename_parameters f K) (rename_term f n) (rename_term f D).
Proof. unfold wide;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition original G W A (step:forall L g,ArithmeticFusedZeroFrameWitnesses.move G L g->forall R,
 derives L (model (rename_term g W) R (Succ (rename_term g W)))->derives L (rename_formula g A)):derives G A.
Proof. eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G W (Succ W))|].
 apply (step _ Datatypes.S ltac:(intros X H;apply under;exact (renaming _ _ Datatypes.S H)) (Var 0));eapply and_right;apply here.
Defined.
Definition compact_context G K n D J (M:derives G (conditions K)) (F:derives G (wf K n D))
 (MJ:derives G (model (compact n D) J (Succ (compact n D)))):
 derives G (ArithmeticCheckerFacts.fact J (Succ (compact n D)) Context [n;D]).
Proof.
 apply (original G (wide K n D));intros L g mv U MU. rewrite ArithmeticCheckerFacts.fact_rename;cbn [rename_term];rewrite ArithmeticFusedDataEnvironment.context_limit_rename.
 pose proof (mv _ MJ) as PJ;rewrite ArithmeticCheckerFacts.model_rename in PJ;cbn [rename_term] in PJ;rewrite !ArithmeticFusedDataEnvironment.context_limit_rename in PJ.
 pose proof (mv _ M) as PM;rewrite conditions_rename in PM. pose proof (mv _ F) as PF;unfold wf in PF;rewrite ArithmeticCheckerFacts.fact_rename in PF.
 rewrite wide_ren in MU. eapply ArithmeticFusedContextRecovery.recover;[exact MU|exact PJ|apply reflexive| |apply reflexive].
 eapply (ArithmeticWellFormedScope.context_scope _ (normal_bound (rename_parameters g K)) (syntax_bound (rename_parameters g K)));
 [unfold wide;ArithmeticFusedZeroSelection.pick|unfold wide;ArithmeticFusedZeroSelection.pick|exact (original_model _ _ PM)|exact MU|exact (normal_model _ _ PM)|exact PF|
 unfold wide;ArithmeticFusedZeroSelection.pick].
Defined.
Definition room K S n D a A:=And (conditions K) (And (conditions S) (And (Le (syntax_bound K) (syntax_bound S))
 (And (Le (ArithmeticContextLookupModelSyntax.completion_limit (compact n D)) (syntax_bound K))
 (And (Le (invoke Natural [a;n]) (syntax_bound K)) (And (Le (invoke Scope [n;var a]) (syntax_bound K))
 (And (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;var a;A]) (normal_bound K))
 (Le (ArithmeticNormalCallBounds.both_head n (var a)) (normal_bound K)))))))).
Lemma room_ren K S n D a A g:rename_formula g (room K S n D a A)=room (rename_parameters g K) (rename_parameters g S) (rename_term g n) (rename_term g D) (rename_term g a) (rename_term g A).
Proof. unfold room,ArithmeticNormalizedProgram.query;cbn [rename_formula];rewrite !conditions_rename,ArithmeticContextLookupModelSyntax.completion_limit_rename,ArithmeticFusedDataEnvironment.context_limit_rename,
 !ArithmeticCallSyntax.invoke_rename,ArithmeticNormalCallBounds.both_rename;cbn [map];rewrite !ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition at_index G K S n D a A i J (M:derives G (room K S n D a A)) (F:derives G (wf K n D))
 (MJ:derives G (model (compact n D) J (Succ (compact n D)))) (NF:derives G (orig S Natural [a;i]))
 (BI:derives G (Le (Succ i) n)) (LK:derives G (orig S Lookup [D;i;A])):derives G (typed K n D (var a) A).
Proof.
 assert (MK:derives G (conditions K)) by (get M). assert (MS:derives G (conditions S)) by (get M).
 assert (BK:derives G (orig K Natural [a;i])).
 { eapply ArithmeticNaturalHeadRecovery.recover;[exact (original_model _ _ MS)|exact (original_model _ _ MK)|exact NF|].
   eapply transitive;[apply ArithmeticNumericRecovery.head_monotone;[apply reflexive|apply ArithmeticCallBounds.forget_successor;exact BI]|get M]. }
 assert (SC:derives G (orig K Scope [n;var a])) by (eapply (ArithmeticScopeConstructors.leaf _ true);[exact (original_model _ _ MK)|exact BK|exact BI|get M]).
 assert (LK0:derives G (orig K Lookup [D;i;A])).
 { eapply (ArithmeticContextLookupRecovery.recover _ _ J _ _ _ _ n);[exact MJ|exact (original_model _ _ MK)|exact (original_model _ _ MS)|get M|get M|
 exact (compact_context _ _ _ _ _ MK F MJ)|exact BI|exact LK]. }
 apply and_intro.
 - eapply ArithmeticTypingLocalConstructors.variable;[exact (normal_model _ _ MK)|exact F|exact BK|exact LK0|exact BI|get M].
 - eapply ArithmeticNormalConstructors.atomic;[exact (normal_model _ _ MK)| |eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ true n (var a))|get M]].
   eapply (ArithmeticNormalConstructors.leaf _ true);[exact (normal_model _ _ MK)|exact SC|eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ false n (var a))|get M]].
Defined.
Definition variable G K S n D a A (M:derives G (room K S n D a A)) (F:derives G (wf K n D)) (TY:derives G (typing S n D (var a) A)):derives G (typed K n D (var a) A).
Proof.
 apply (original G (compact n D));intros L g mv J MJ.
 rewrite ArithmeticFusedDataEnvironment.context_limit_rename in MJ.
 rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof (mv _ M) as PM;rewrite room_ren in PM. pose proof (mv _ F) as PF;unfold wf in PF;rewrite ArithmeticCheckerFacts.fact_rename in PF.
 pose proof (mv _ TY) as PT;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in PT.
 pose (N:=rename_parameters g S). pose (V:=normal_bound N). pose (R:=syntax_table N). pose (d:=Succ (syntax_bound N)). pose (T:=normal_table N).
 pose (k:=rename_term g n). pose (C:=rename_term g D). pose (u:=rename_term g a). pose (X:=rename_term g A).
 pose proof (push 5 V L _ PM) as P;unfold raise in P;rewrite room_ren in P.
 pose proof (push 5 V L _ PF) as W;unfold raise in W;rewrite ArithmeticCheckerFacts.fact_rename in W.
 pose proof (push 5 V L _ MJ) as O;unfold raise in O;rewrite ArithmeticCheckerFacts.model_rename in O;cbn [rename_term] in O;rewrite !ArithmeticFusedDataEnvironment.context_limit_rename in O.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert L TVar V R d T (Succ V) k C u X (normal_model L N ltac:(get PM)) PT)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename.
 match goal with |-derives ?Z _=>let rule:=constr:(ArithmeticNormalizedProgram.typing_variable) in let op:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
 let xs:=constr:([k;C;var u;X]) in let a:=constr:(ArithmeticRelativeHornArguments.argument Z rule R d T (Succ V) op [Var 0;Var 1;var (Var 2);Var 4] xs) in
 let q:=constr:(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing xs) in
 pose proof (a 0 eq_refl (here _ _)) as en;pose proof (a 1 eq_refl (here _ _)) as ec;pose proof (a 2 eq_refl (here _ _)) as ea;pose proof (a 3 eq_refl (here _ _)) as et;
 pose proof (ArithmeticRelativeHornArguments.external_premise Z rule R d T (Succ V) q 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as natf;
 pose proof (ArithmeticRelativeHornArguments.external_premise Z rule R d T (Succ V) q 1 Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as lk;
 pose proof (ArithmeticRelativeHornArguments.tests Z rule R d T (Succ V) q (here _ _)) as test end.
 cbn [nth] in ea;unfold up in ea;rewrite ArithmeticArgumentPruning.unary_rename in ea.
 eapply (at_index _ (up_parameters 5 (rename_parameters g K)) (up_parameters 5 N) _ _ _ _ (Var 3) (up 5 J));[apply under;exact P|apply under;exact W|apply under;exact O| | |].
 - eapply ArithmeticFactTransport.transport;[|exact natf];split;[eapply ArithmeticTreeDeductions.unary_injective;exact ea|split;[apply eq_reflexivity|exact tt]].
 - eapply right_equality;[exact en|eapply and_left;exact test].
 - eapply ArithmeticFactTransport.transport;[|exact lk];split;[exact ec|split;[apply eq_reflexivity|split;[exact et|exact tt]]].
Defined.
End ArithmeticFusedSpineVariableResult.
Print Assumptions ArithmeticFusedSpineVariableResult.compact_context.
Print Assumptions ArithmeticFusedSpineVariableResult.variable.
