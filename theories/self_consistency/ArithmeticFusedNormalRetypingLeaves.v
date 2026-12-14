(** The fixed retyping budget covers every variable and sort in the original
    root, including contexts extended under its products. A numeral code of
    bounded value is recovered in a new model independent of the source. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedNormalRetyping ArithmeticFusedNormalRetypingProduct
 ArithmeticFusedSpineLength ArithmeticFusedSpineProductGrades ArithmeticFusedSpineVariableResult ArithmeticFusedSpineSortResult ArithmeticFusedDataEnvironment
 ArithmeticContextLookupModelSyntax ArithmeticTypedSourcePackets ArithmeticPairDeductions ArithmeticParallelPassBudget ArithmeticNaturalModelRecovery ArithmeticNumericEnvelopes
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedWorkerRow ArithmeticNormalizedProgram ArithmeticNormalCallBounds ArithmeticCallBounds ArithmeticCallSyntax
 ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticArgumentPruning ArithmeticNumericConstructors.
Module ArithmeticFusedNormalRetypingLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation var:=(unary TVar).
Local Abbreviation s0:=(srt (nc 0)).
Local Abbreviation lim:=ArithmeticFusedSpineLength.limit.
Local Abbreviation cap:=ArithmeticFusedSpineProductGrades.capacity.
Local Abbreviation q:=ArithmeticNormalizedProgram.query.
Local Abbreviation compact:=ArithmeticFusedDataEnvironment.context_limit.
Local Abbreviation lookup:=ArithmeticContextLookupModelSyntax.completion_limit.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation input:=ArithmeticFusedNormalRetyping.input.
Local Abbreviation natf:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation prodroom:=ArithmeticFusedNormalRetypingProduct.room.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Local Ltac fields:=repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Definition room S K w root r:=And (prodroom S K w root r) (And (Le (syntax_bound K) (syntax_bound S))
 (And (Le (lookup (compact root (lim w root))) (syntax_bound K)) (And (Le (invoke Natural [root;root]) (syntax_bound K))
 (And (Le (invoke Scope [root;root]) (syntax_bound K)) (Le (q ArithmeticNormalizedProgram.Typing [root;lim w root;root;s0]) (normal_bound K)))))).
Lemma room_ren S K w root r f:rename_formula f (room S K w root r)=room (rename_parameters f S) (rename_parameters f K) (rename_term f w) (rename_term f root) (rename_term f r).
Proof. unfold room,q;cbn [rename_formula];rewrite ArithmeticFusedNormalRetypingProduct.room_ren,ArithmeticContextLookupModelSyntax.completion_limit_rename,
 ArithmeticFusedDataEnvironment.context_limit_rename,!ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite !ArithmeticFusedNormalRetypingProduct.lim_ren;reflexivity. Qed.
Definition context_bound G n D m C (H:derives G (Le n m)) (F:derives G (Le D C)):derives G (Le (lookup (compact n D)) (lookup (compact m C))).
Proof. pose (v:=fun (i:nat)=>match i with 0=>n|_=>D end);pose (u:=fun (i:nat)=>match i with 0=>m|_=>C end).
 pose proof (ArithmeticParallelPassBudget.expression_monotone (lookup (compact (Var 0) (Var 1))) G v u ltac:(intros [|i];assumption)) as E.
 rewrite !ArithmeticContextLookupModelSyntax.completion_limit_subst,!ArithmeticFusedDataEnvironment.context_limit_subst in E;exact E. Defined.
Definition grade_code G S a av r (M:derives G (conditions S)) (N:derives G (natf S a av)) (H:derives G (Le av r)):derives G (Le a (cap r)).
Proof.
 apply (ArithmeticFusedSpineVariableResult.original G (cap r));intros L g mv R MR. cbn [rename_formula];rewrite ArithmeticFusedSpineProductGrades.capacity_ren in *.
 pose proof (mv _ M) as PM;rewrite conditions_rename in PM. pose proof (mv _ H) as PH;pose proof (mv _ N) as PN;unfold natf in PN;rewrite ArithmeticCheckerFacts.fact_rename in PN.
 eapply ArithmeticDiscreteOrder.reflects. eapply (ArithmeticCheckerFacts.field_bound _ R _ Natural [rename_term g a;rename_term g av] 0).
 eapply ArithmeticNaturalModelRecovery.recover;[exact (original_model _ _ PM)|exact MR| |exact PN].
 eapply transitive;[apply ArithmeticNumericEnvelopes.head_monotone;exact PH|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition leaves G (variable:bool) S K w root r n D a c cv (M:derives G (room S K w root r))
 (H:derives G (input S K w root r (unary (if variable then TVar else TSort) a) n D c cv)):
 derives G (typed K n D (unary (if variable then TVar else TSort) a) (srt c)).
Proof.
 pose (t:=unary (if variable then TVar else TSort) a). pose proof (and_left _ _ _ M) as P.
 pose proof (ArithmeticFusedNormalRetyping.bounds _ _ _ _ _ _ (and_left _ _ _ H)) as B.
 assert (BN:derives G (Le n root)) by (get B). assert (BT:derives G (Le t root)) by (get B).
 assert (BD:derives G (Le D (lim w root))) by (get B).
 assert (BA:derives G (Le a root)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact BT]).
 assert (BC:derives G (Le c (cap r))) by (eapply (grade_code _ S _ cv);[get P|get H|get H]).
 assert (SC:derives G (Le (invoke Scope [n;t]) (syntax_bound K))) by
 (eapply transitive with (t:=invoke Scope [root;root]);[unfold invoke;fields|get M]).
 assert (NN:derives G (Le (ArithmeticNormalCallBounds.both_head n t) (normal_bound K))) by
 (eapply transitive with (t:=ArithmeticNormalCallBounds.both_head root root);[unfold ArithmeticNormalCallBounds.both_head,q,invoke;apply ArithmeticAdditionOrder.monotone;fields|get P]).
 destruct variable;unfold t in *.
 - eapply (ArithmeticFusedSpineVariableResult.variable _ K S);[|get H|get H];unfold ArithmeticFusedSpineVariableResult.room.
   apply and_intro;[get P|apply and_intro;[get P|apply and_intro;[get M|]]].
   apply and_intro;[eapply transitive;[exact (context_bound _ _ _ _ _ BN BD)|get M]|].
   apply and_intro;[eapply transitive with (t:=invoke Natural [root;root]);[unfold invoke;fields|get M]|].
   apply and_intro;[exact SC|apply and_intro;[|exact NN]].
   eapply transitive with (t:=q ArithmeticNormalizedProgram.Typing [root;lim w root;root;srt (cap r)]);[unfold q,invoke,srt,unary;fields|get P].
 - eapply (ArithmeticFusedSpineSortResult.sort _ K S);[|get H|get H];unfold ArithmeticFusedSpineSortResult.room.
   apply and_intro;[get P|apply and_intro;[get P|]].
   apply and_intro;[eapply transitive with (t:=invoke Natural [root;root]);[unfold invoke;fields|get M]|].
   apply and_intro;[exact SC|apply and_intro;[|exact NN]].
   eapply transitive with (t:=q ArithmeticNormalizedProgram.Typing [root;lim w root;root;s0]);[unfold q,invoke;fields|get M].
Defined.
End ArithmeticFusedNormalRetypingLeaves.
Print Assumptions ArithmeticFusedNormalRetypingLeaves.grade_code.
Print Assumptions ArithmeticFusedNormalRetypingLeaves.leaves.
