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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImages ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceLambda ArithmeticTypedSourceProductGrade.
Module ArithmeticTypedSourceImageBinders.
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
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import I.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
Import ArithmeticTypedSourceLambda.ArithmeticTypedSourceLambda.
Import I.
Definition variable_point G P n D a i A T d j g v
 (M:derives G (conditions P)) (WF:derives G (wf P n D))
 (NV:derives G (nat_value P a i)) (GI:derives G (Le (Succ i) n))
 (LK:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Lookup [D;i;T]))
 (SG:derives G (nat_value P g v)) (CA:derives G (image P n D A (sort g) T d j))
 (QS:derives G (Le (invoke Scope [n;unary TVar a]) (syntax_bound P)))
 (QT:derives G (Le (query Typing [n;D;unary TVar a;T]) (normal_bound P)))
 (QR:derives G (fits (normal_bound P) (leaf_heads true n a))):
 derives G (point P n D (unary TVar a) A (unary TVar a) T (script true) (script true) d j g v).
Proof.
 apply and_intro;[exact SG|apply and_intro;[|exact CA]].
 apply of_body;eapply (leaf_body _ _ true);[exact M| | |exact QR].
 - eapply (ArithmeticScopeConstructors.leaf _ true);[exact (original_model _ _ M)|exact NV|exact GI|exact QS].
 - eapply ArithmeticTypingLocalConstructors.variable;[exact (normal_model _ _ M)|exact WF|exact NV|exact LK|exact GI|exact QT].
Defined.
Definition product_body G P n D A B U V da ia db ib a av b bv c cv
 (M:derives G (conditions P)) (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (NC:derives G (nat_value P c cv)) (MX:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Maximum [Succ av;bv;cv]))
 (HA:derives G (image P n D A (sort a) U da ia))
 (HB:derives G (image P (Succ n) (ext D U) B (sort b) V db ib))
 (HQ:derives G (fits (normal_bound P) (pi_heads n D A B U V da db ia ib c))):
 derives G (image P n D (pi A B) (sort c) (pi U V) (pi_script da db) (pi_script ia ib)).
Proof.
 pose proof (normal_model _ _ M) as MN. pose proof (original_model _ _ M) as MO.

 pose proof (typed _ _ _ _ _ _ _ _ _ HA) as TU. pose proof (typed _ _ _ _ _ _ _ _ _ HB) as TV.
 pose proof (reading _ _ _ _ _ _ _ _ _ HA) as RA. pose proof (reading _ _ _ _ _ _ _ _ _ HB) as RB.
 pose proof (self _ _ _ _ _ _ _ _ _ HA) as RU. pose proof (self _ _ _ _ _ _ _ _ _ HB) as RV.
 pose proof (normal_value _ _ _ _ _ _ _ _ _ HA) as NU. pose proof (normal_value _ _ _ _ _ _ _ _ _ HB) as NV.
 unfold image;apply and_intro.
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
 (HA:derives G (image P n D A (sort a) U da ia))
 (HB:derives G (image P (Succ n) (ext D U) B (sort b) V db ib))
 (HT:derives G (image P (Succ n) (ext D U) t V u dt it))
 (HQ:derives G (fits (normal_bound P) (lam_heads n D A t U V u da dt ia it))):
 derives G (image P n D (lam A t) (pi U V) (lam U u) (lam_script da dt) (lam_script ia it)).
Proof.
 pose proof (normal_model _ _ M) as MN. pose proof (original_model _ _ M) as MO.
 pose proof (typed _ _ _ _ _ _ _ _ _ HA) as TU.
 pose proof (typed _ _ _ _ _ _ _ _ _ HB) as TV. pose proof (normal_value _ _ _ _ _ _ _ _ _ HB) as NV.
 pose proof (typed _ _ _ _ _ _ _ _ _ HT) as Tu.
 pose proof (reading _ _ _ _ _ _ _ _ _ HA) as RA. pose proof (reading _ _ _ _ _ _ _ _ _ HT) as RT.
 pose proof (self _ _ _ _ _ _ _ _ _ HA) as RU. pose proof (self _ _ _ _ _ _ _ _ _ HT) as Ru.
 pose proof (normal_value _ _ _ _ _ _ _ _ _ HA) as NU. pose proof (normal_value _ _ _ _ _ _ _ _ _ HT) as Nu.
 unfold image;apply and_intro.
   + eapply (ArithmeticReadbackConstructors.node _ LamNode);[exact MN|exact RA|exact RT|head_bound HQ].
   + apply and_intro.
     * eapply ArithmeticTypingLocalConstructors.lambda;[exact MN|exact MO|exact TU|exact RU|exact TU|exact TV|exact NV|exact Tu|exact NA|exact NB|head_bound HQ].
     * apply and_intro.
       -- eapply (ArithmeticNormalConstructors.node _ LamNode);[exact MN|exact NU|exact Nu|head_bound HQ].
       -- eapply (ArithmeticReadbackConstructors.node _ LamNode);[exact MN|exact RU|exact Ru|head_bound HQ].
Defined.
Definition body_at_classifier G P n D t B u K V dt it e j h hv b db ib
 (M:derives G (conditions P)) (T:derives G (point P n D t B u K dt it e j h hv))
 (Bdy:derives G (image P n D B (sort b) V db ib)):
 derives G (image P n D t V u dt it).
Proof.
 eapply reclassify;[|eapply subject;exact T]. eapply unique;[exact M|eapply reading;eapply classifier;exact T|eapply reading;exact Bdy].
Defined.
Definition lambda_point G P n D A B t U V u da ia db ib dt it K e j h hv a av b bv c cv
 (M:derives G (conditions P)) (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (NC:derives G (nat_value P c cv)) (MX:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Maximum [Succ av;bv;cv]))
 (HA:derives G (image P n D A (sort a) U da ia))
 (HB:derives G (image P (Succ n) (ext D U) B (sort b) V db ib))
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
 (HA:derives G (image P n D A (sort a) U da ia)) (HB:derives G (image P (Succ n) (ext D U) B (sort b) V db ib))
 (QP:derives G (fits (normal_bound P) (pi_heads n D A B U V da db ia ib c)))
 (QS:derives G (Le (invoke Scope [n;sort c]) (syntax_bound P)))
 (QT:derives G (Le (query Typing [n;D;sort c;sort (nc 0)]) (normal_bound P)))
 (QR:derives G (fits (normal_bound P) (leaf_heads false n c))):
 derives G (point P n D (pi A B) (sort c) (pi U V) (sort c) (pi_script da db) (pi_script ia ib)
   (script false) (script false) (nc 0) Zero).
Proof.
 apply and_intro;[exact (zero_value _ _ M)|apply and_intro].
 - eapply product_body;[exact M|exact NA|exact NB|exact NC|exact MX|exact HA|exact HB|exact QP].
 - apply of_body;eapply sort_body;[exact M|exact WF|exact NC|exact QS|exact QT|exact QR].
Defined.
Definition assembled G P n D A B t U V u da ia db ib dt it K e j h hv a av b bv
 (M:derives G (conditions P)) (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (HA:derives G (image P n D A (sort a) U da ia))
 (HB:derives G (image P (Succ n) (ext D U) B (sort b) V db ib))
 (HT:derives G (point P (Succ n) (ext D U) t B u K dt it e j h hv))
 (QL:derives G (fits (normal_bound P) (lam_heads n D A t U V u da dt ia it)))
 (QP:derives G (fits (normal_bound P) (pi_heads n D A B U V da db ia ib (ArithmeticTypedSourceProductGrade.ceiling a b))))
 (GR:derives G (ArithmeticTypedSourceProductGrade.grade (syntax_bound P) (syntax_table P) av bv (ArithmeticTypedSourceProductGrade.ceiling a b))):
 derives G (packet P n D (lam A t) (pi A B)).
Proof.
 pose proof (push 2 (syntax_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (syntax_bound P) G _ NA) as PNA;unfold raise in PNA;unfold nat_value in PNA;rewrite fact_rename in PNA;cbn [map rename_term] in PNA.
 pose proof (push 2 (syntax_bound P) G _ NB) as PNB;unfold raise in PNB;unfold nat_value in PNB;rewrite fact_rename in PNB;cbn [map rename_term] in PNB.
 pose proof (push 2 (syntax_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite image_rename in PHA;unfold sort in PHA;rewrite ArithmeticArgumentPruning.unary_rename in PHA.
 pose proof (push 2 (syntax_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite image_rename in PHB;unfold ext in PHB;rewrite binary_rename in PHB;cbn [rename_term] in PHB.
 pose proof (push 2 (syntax_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite point_rename in PHT;unfold ext in PHT;rewrite binary_rename in PHT;cbn [rename_term] in PHT.
 pose proof (push 2 (syntax_bound P) G _ QL) as PQL;unfold raise in PQL;rewrite fits_rename,lam_heads_rename in PQL.
 pose proof (push 2 (syntax_bound P) G _ QP) as PQP;unfold raise in PQP;rewrite fits_rename,pi_heads_rename,ArithmeticTypedSourceProductGrade.ceiling_rename in PQP.

 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact GR]. unfold raise;rewrite packet_rename;unfold lam,pi;rewrite !binary_rename.
 eapply pack;eapply (lambda_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Var 1) (Var 0));
 [relax PM|relax PNA|relax PNB|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|
 relax PHA| |relax PHT|relax PQL|eapply lower_pi;[eapply and_left;apply here|relax PQP]].
 unfold sort in PHB;rewrite ArithmeticArgumentPruning.unary_rename in PHB;relax PHB.
Defined.

Theorem construct G P n D A B t U V u da ia db ib dt it K e j h hv a av b bv
 (M:derives G (conditions P)) (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (HA:derives G (image P n D A (sort a) U da ia))
 (HB:derives G (image P (Succ n) (ext D U) B (sort b) V db ib))
 (HT:derives G (point P (Succ n) (ext D U) t B u K dt it e j h hv))
 (QL:derives G (fits (normal_bound P) (lam_heads n D A t U V u da dt ia it)))
 (QP:derives G (fits (normal_bound P) (pi_heads n D A B U V da db ia ib (ArithmeticTypedSourceProductGrade.ceiling a b))))
 (QN:derives G (Le (head_limit (Succ av)) (syntax_bound P)))
 (QM:derives G (fits (syntax_bound P) [invoke Maximum [Succ av;bv;Succ av];invoke Maximum [Succ av;bv;bv]])):
 derives G (packet P n D (lam A t) (pi A B)).
Proof.
 eapply assembled;[exact M|exact NA|exact NB|exact HA|exact HB|exact HT|exact QL|exact QP|].
 eapply ArithmeticTypedSourceProductGrade.construct;[exact (original_model _ _ M)|exact NA|exact NB|exact QN|head_bound QM|head_bound QM].
Qed.
End ArithmeticTypedSourceImageBinders.
Print Assumptions ArithmeticTypedSourceImageBinders.construct.
Print Assumptions ArithmeticTypedSourceImageBinders.product_point.
