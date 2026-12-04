(** Exact source sort and variable packets, with the finite model bounds on their newly emitted queries. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSortRule ArithmeticTypingLocalConstructors ArithmeticNormalConstructors ArithmeticReadbackConstructors ArithmeticNumericConstructors ArithmeticNormalEnvironmentBounds.
Module ArithmeticTypedSourceLeafPackets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Fixpoint fits W (xs:list term) : formula:=match xs with []=>Eq Zero Zero|x::ys=>And (Le x W) (fits W ys) end.
Inductive position (q:term):list term->Set:=
| first ys:position q (q::ys)
| later x ys:position q ys->position q (x::ys).
Definition field G W q xs (H:derives G (fits W xs)) (I:position q xs) : derives G (Le q W).
Proof. induction I;[exact (and_left _ _ _ H)|exact (IHI (and_right _ _ _ H))]. Defined.
Ltac head_bound H:=eapply field;[exact H|solve [repeat first [apply first|apply later]]].
Definition tag (variable:bool):=if variable then TVar else TSort.
Definition script variable:=unary CVar (atom (tag variable)).
Definition leaf_heads variable n a:=let t:=unary (tag variable) a in
 [query ReadA [n;t;atom (tag variable);t];query ReadN [n;t;script variable;t];
  query AtomicNormal [n;t];query Normal [n;t]].
Definition leaf_body G P variable n D a S
 (M:derives G (conditions P))
 (SC:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary (tag variable) a]))
 (TY:derives G (typing P n D (unary (tag variable) a) S))
 (HQ:derives G (fits (normal_bound P) (leaf_heads variable n a))):
 derives G (body P n D (unary (tag variable) a) S (unary (tag variable) a) (script variable) (script variable)).
Proof.
 pose proof (normal_model _ _ M) as MN.
 assert (R:derives G (read P n (unary (tag variable) a) (script variable) (unary (tag variable) a))).
 { eapply ArithmeticReadbackConstructors.atomic;[exact MN|eapply (ArithmeticReadbackConstructors.leaf _ variable);[exact MN|exact SC|head_bound HQ]|head_bound HQ]. }
 assert (N:derives G (normal P n (unary (tag variable) a))).
 { eapply ArithmeticNormalConstructors.atomic;[exact MN|eapply (ArithmeticNormalConstructors.leaf _ variable);[exact MN|exact SC|head_bound HQ]|head_bound HQ]. }
 unfold body;apply and_intro;[exact TY|apply and_intro;[exact R|apply and_intro;[exact TY|apply and_intro;[exact N|exact R]]]].
Defined.
Definition wf P n D:=ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) Wf [n;D].
Definition sort_body G P n D a v (M:derives G (conditions P)) (WF:derives G (wf P n D))
 (NV:derives G (nat_value P a v)) (QS:derives G (Le (invoke Scope [n;sort a]) (syntax_bound P)))
 (QT:derives G (Le (query Typing [n;D;sort a;sort (nc 0)]) (normal_bound P)))
 (QR:derives G (fits (normal_bound P) (leaf_heads false n a))):
 derives G (body P n D (sort a) (sort (nc 0)) (sort a) (script false) (script false)).
Proof.
 eapply (leaf_body _ _ false);[exact M| | |exact QR].
 - eapply (ArithmeticScopeConstructors.leaf _ false);[exact (original_model _ _ M)|exact NV|apply eq_reflexivity|exact QS].
 - eapply ArithmeticTypedSortRule.sort;[exact (original_model _ _ M)|exact (normal_model _ _ M)|exact WF|exact NV|exact QT].
Defined.
Definition zero_value G P (M:derives G (conditions P)) : derives G (nat_value P (nc 0) Zero).
Proof. eapply ArithmeticNumericConstructors.zero;[exact (original_model _ _ M)|eapply and_left;exact (capacities _ _ M)]. Defined.
Definition sort_point G P n D a v (M:derives G (conditions P)) (WF:derives G (wf P n D))
 (NV:derives G (nat_value P a v))
 (QS:derives G (fits (syntax_bound P) [invoke Scope [n;sort a];invoke Scope [n;sort (nc 0)]]))
 (QT:derives G (fits (normal_bound P) [query Typing [n;D;sort a;sort (nc 0)];query Typing [n;D;sort (nc 0);sort (nc 0)]]))
 (QA:derives G (fits (normal_bound P) (leaf_heads false n a)))
 (QZ:derives G (fits (normal_bound P) (leaf_heads false n (nc 0)))):
 derives G (point P n D (sort a) (sort (nc 0)) (sort a) (sort (nc 0)) (script false) (script false)
   (script false) (script false) (nc 0) Zero).
Proof.
 pose proof (zero_value _ _ M) as Z. apply and_intro;[exact Z|apply and_intro];
 eapply sort_body;[exact M|exact WF|exact NV|head_bound QS|head_bound QT|exact QA|
                   exact M|exact WF|exact Z|head_bound QS|head_bound QT|exact QZ].
Defined.
Definition variable_point G P n D a i A T d j g v
 (M:derives G (conditions P)) (WF:derives G (wf P n D))
 (NV:derives G (nat_value P a i)) (GI:derives G (Le (Succ i) n))
 (LK:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Lookup [D;i;T]))
 (SG:derives G (nat_value P g v)) (CA:derives G (body P n D A (sort g) T d j))
 (QS:derives G (Le (invoke Scope [n;unary TVar a]) (syntax_bound P)))
 (QT:derives G (Le (query Typing [n;D;unary TVar a;T]) (normal_bound P)))
 (QR:derives G (fits (normal_bound P) (leaf_heads true n a))):
 derives G (point P n D (unary TVar a) A (unary TVar a) T (script true) (script true) d j g v).
Proof.
 apply and_intro;[exact SG|apply and_intro;[|exact CA]].
 eapply (leaf_body _ _ true);[exact M| | |exact QR].
 - eapply (ArithmeticScopeConstructors.leaf _ true);[exact (original_model _ _ M)|exact NV|exact GI|exact QS].
 - eapply ArithmeticTypingLocalConstructors.variable;[exact (normal_model _ _ M)|exact WF|exact NV|exact LK|exact GI|exact QT].
Defined.
End ArithmeticTypedSourceLeafPackets.
Print Assumptions ArithmeticTypedSourceLeafPackets.sort_point.
Print Assumptions ArithmeticTypedSourceLeafPackets.variable_point.
