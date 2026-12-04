(** Mutually usable source packet constructors for annotated products and lambdas at normalized context prefixes. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets.
Module ArithmeticTypedSourceBinderPackets.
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
Import ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Definition pi:=binary TPi.
Definition lam:=binary TLam.
Definition ext:=binary GExtend.
Definition pi_script a b:=unary CVar (binary TPi a b).
Definition lam_script:=binary CAbstraction.
Definition pi_heads n D A B U V da db ia ib c:=
 [query Typing [n;D;pi A B;sort c];query Typing [n;D;pi U V;sort c];
  query ReadA [n;pi A B;binary TPi da db;pi U V];query ReadN [n;pi A B;pi_script da db;pi U V];
  query ReadA [n;pi U V;binary TPi ia ib;pi U V];query ReadN [n;pi U V;pi_script ia ib;pi U V];
  query AtomicNormal [n;pi U V];query Normal [n;pi U V]].
Definition lam_heads n D A t U V u da dt ia it:=
 [query Typing [n;D;lam A t;pi U V];query Typing [n;D;lam U u;pi U V];
  query ReadN [n;lam A t;lam_script da dt;lam U u];query ReadN [n;lam U u;lam_script ia it;lam U u];
  query Normal [n;lam U u]].
Definition product_body G P n D A B U V da ia db ib a av b bv c cv
 (M:derives G (conditions P)) (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (NC:derives G (nat_value P c cv)) (MX:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Maximum [Succ av;bv;cv]))
 (HA:derives G (body P n D A (sort a) U da ia))
 (HB:derives G (body P (Succ n) (ext D U) B (sort b) V db ib))
 (HQ:derives G (fits (normal_bound P) (pi_heads n D A B U V da db ia ib c))):
 derives G (body P n D (pi A B) (sort c) (pi U V) (pi_script da db) (pi_script ia ib)).
Proof.
 pose proof (normal_model _ _ M) as MN. pose proof (original_model _ _ M) as MO.
 pose proof (raw_typed _ _ _ _ _ _ _ _ _ HA) as TA. pose proof (raw_typed _ _ _ _ _ _ _ _ _ HB) as TB.
 pose proof (normal_typed _ _ _ _ _ _ _ _ _ HA) as TU. pose proof (normal_typed _ _ _ _ _ _ _ _ _ HB) as TV.
 pose proof (raw_read _ _ _ _ _ _ _ _ _ HA) as RA. pose proof (raw_read _ _ _ _ _ _ _ _ _ HB) as RB.
 pose proof (self_read _ _ _ _ _ _ _ _ _ HA) as RU. pose proof (self_read _ _ _ _ _ _ _ _ _ HB) as RV.
 pose proof (normal_value _ _ _ _ _ _ _ _ _ HA) as NU. pose proof (normal_value _ _ _ _ _ _ _ _ _ HB) as NV.
 unfold body;apply and_intro.
 - eapply ArithmeticTypingLocalConstructors.product;[exact MN|exact MO|exact TA|exact RA|exact TB|exact NA|exact NB|exact NC|exact MX|head_bound HQ].
 - apply and_intro.
   + eapply ArithmeticReadbackConstructors.atomic;[exact MN| |head_bound HQ].
     eapply (ArithmeticReadbackConstructors.node _ PiNode);[exact MN|exact RA|exact RB|head_bound HQ].
   + apply and_intro.
     * eapply ArithmeticTypingLocalConstructors.product;[exact MN|exact MO|exact TU|exact RU|exact TV|exact NA|exact NB|exact NC|exact MX|head_bound HQ].
     * apply and_intro.
       -- eapply ArithmeticNormalConstructors.atomic;[exact MN| |head_bound HQ].
          eapply (ArithmeticNormalConstructors.node _ PiNode);[exact MN|exact NU|exact NV|head_bound HQ].
       -- eapply ArithmeticReadbackConstructors.atomic;[exact MN| |head_bound HQ].
          eapply (ArithmeticReadbackConstructors.node _ PiNode);[exact MN|exact RU|exact RV|head_bound HQ].
Defined.
Definition lambda_body G P n D A B t U V u da ia db ib dt it a av b bv
 (M:derives G (conditions P)) (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (HA:derives G (body P n D A (sort a) U da ia))
 (HB:derives G (body P (Succ n) (ext D U) B (sort b) V db ib))
 (HT:derives G (body P (Succ n) (ext D U) t V u dt it))
 (HQ:derives G (fits (normal_bound P) (lam_heads n D A t U V u da dt ia it))):
 derives G (body P n D (lam A t) (pi U V) (lam U u) (lam_script da dt) (lam_script ia it)).
Proof.
 pose proof (normal_model _ _ M) as MN. pose proof (original_model _ _ M) as MO.
 pose proof (raw_typed _ _ _ _ _ _ _ _ _ HA) as TA. pose proof (normal_typed _ _ _ _ _ _ _ _ _ HA) as TU.
 pose proof (normal_typed _ _ _ _ _ _ _ _ _ HB) as TV. pose proof (normal_value _ _ _ _ _ _ _ _ _ HB) as NV.
 pose proof (raw_typed _ _ _ _ _ _ _ _ _ HT) as TT. pose proof (normal_typed _ _ _ _ _ _ _ _ _ HT) as Tu.
 pose proof (raw_read _ _ _ _ _ _ _ _ _ HA) as RA. pose proof (raw_read _ _ _ _ _ _ _ _ _ HT) as RT.
 pose proof (self_read _ _ _ _ _ _ _ _ _ HA) as RU. pose proof (self_read _ _ _ _ _ _ _ _ _ HT) as Ru.
 pose proof (normal_value _ _ _ _ _ _ _ _ _ HA) as NU. pose proof (normal_value _ _ _ _ _ _ _ _ _ HT) as Nu.
 unfold body;apply and_intro.
 - eapply ArithmeticTypingLocalConstructors.lambda;[exact MN|exact MO|exact TA|exact RA|exact TU|exact TV|exact NV|exact TT|exact NA|exact NB|head_bound HQ].
 - apply and_intro.
   + eapply (ArithmeticReadbackConstructors.node _ LamNode);[exact MN|exact RA|exact RT|head_bound HQ].
   + apply and_intro.
     * eapply ArithmeticTypingLocalConstructors.lambda;[exact MN|exact MO|exact TU|exact RU|exact TU|exact TV|exact NV|exact Tu|exact NA|exact NB|head_bound HQ].
     * apply and_intro.
       -- eapply (ArithmeticNormalConstructors.node _ LamNode);[exact MN|exact NU|exact Nu|head_bound HQ].
       -- eapply (ArithmeticReadbackConstructors.node _ LamNode);[exact MN|exact RU|exact Ru|head_bound HQ].
Defined.
Definition body_at_classifier G P n D t B u K V dt it e j h hv b db ib
 (M:derives G (conditions P)) (T:derives G (point P n D t B u K dt it e j h hv))
 (Bdy:derives G (body P n D B (sort b) V db ib)):
 derives G (body P n D t V u dt it).
Proof.
 eapply reclassify;[|eapply subject;exact T]. eapply unique;[exact M|eapply raw_read;eapply classifier;exact T|eapply raw_read;exact Bdy].
Defined.
Definition lambda_point G P n D A B t U V u da ia db ib dt it K e j h hv a av b bv c cv
 (M:derives G (conditions P)) (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (NC:derives G (nat_value P c cv)) (MX:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Maximum [Succ av;bv;cv]))
 (HA:derives G (body P n D A (sort a) U da ia))
 (HB:derives G (body P (Succ n) (ext D U) B (sort b) V db ib))
 (HT:derives G (point P (Succ n) (ext D U) t B u K dt it e j h hv))
 (QL:derives G (fits (normal_bound P) (lam_heads n D A t U V u da dt ia it)))
 (QP:derives G (fits (normal_bound P) (pi_heads n D A B U V da db ia ib c))):
 derives G (point P n D (lam A t) (pi A B) (lam U u) (pi U V)
   (lam_script da dt) (lam_script ia it) (pi_script da db) (pi_script ia ib) c cv).
Proof.
 apply and_intro;[exact NC|apply and_intro].
 - eapply lambda_body;[exact M|exact NA|exact NB|exact HA|exact HB| |exact QL].
   eapply body_at_classifier;[exact M|exact HT|exact HB].
 - eapply product_body;[exact M|exact NA|exact NB|exact NC|exact MX|exact HA|exact HB|exact QP].
Defined.
Definition product_point G P n D A B U V da ia db ib a av b bv c cv
 (M:derives G (conditions P)) (WF:derives G (wf P n D))
 (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (NC:derives G (nat_value P c cv)) (MX:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Maximum [Succ av;bv;cv]))
 (HA:derives G (body P n D A (sort a) U da ia)) (HB:derives G (body P (Succ n) (ext D U) B (sort b) V db ib))
 (QP:derives G (fits (normal_bound P) (pi_heads n D A B U V da db ia ib c)))
 (QS:derives G (Le (invoke Scope [n;sort c]) (syntax_bound P)))
 (QT:derives G (Le (query Typing [n;D;sort c;sort (nc 0)]) (normal_bound P)))
 (QR:derives G (fits (normal_bound P) (leaf_heads false n c))):
 derives G (point P n D (pi A B) (sort c) (pi U V) (sort c) (pi_script da db) (pi_script ia ib)
   (script false) (script false) (nc 0) Zero).
Proof.
 apply and_intro;[exact (zero_value _ _ M)|apply and_intro].
 - eapply product_body;[exact M|exact NA|exact NB|exact NC|exact MX|exact HA|exact HB|exact QP].
 - eapply sort_body;[exact M|exact WF|exact NC|exact QS|exact QT|exact QR].
Defined.
End ArithmeticTypedSourceBinderPackets.
Print Assumptions ArithmeticTypedSourceBinderPackets.lambda_point.
Print Assumptions ArithmeticTypedSourceBinderPackets.product_point.
