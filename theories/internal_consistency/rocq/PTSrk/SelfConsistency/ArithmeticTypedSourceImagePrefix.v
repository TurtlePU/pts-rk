(** Original-to-normalized context prefixes. Entries retain the complete typed readback of each original de Bruijn lookup. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceProductGrade.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLambda ArithmeticNormalLookupValues ArithmeticNaturalHeadRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImages ArithmeticTypedSourceImageBinders ArithmeticTypedSourcePrefix.
Module ArithmeticTypedSourceImagePrefix.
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
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.

Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import I.
Import ArithmeticTypedSourceImageBinders.ArithmeticTypedSourceImageBinders.
Import I.
Definition declaration P n D i A U d j g v:=And (lookup P D i U)
 (And (nat_value P g v) (image P n D A (sort g) U d j)).
Definition selected P n D i A:=ArithmeticBoundedQuantifierBlocks.exists_block 5 (bound P)
 (declaration (up_parameters 5 P) (up 5 n) (up 5 D) (up 5 i) (up 5 A) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition maps W R P n C D i A:=Imp (fact R (Succ W) Lookup [C;i;A]) (selected P n D i A).
Definition prefix W R P n C D:=And (wf P n D) (ArithmeticBoundedQuantifierBlocks.alls 2 W
 (maps (up 2 W) (up 2 R) (up_parameters 2 P) (up 2 n) (up 2 C) (up 2 D) (Var 1) (Var 0))).
Lemma declaration_rename P n D i A U d j g v f : rename_formula f (declaration P n D i A U d j g v)=declaration (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f i) (rename_term f A) (rename_term f U) (rename_term f d) (rename_term f j) (rename_term f g) (rename_term f v).
Proof. unfold declaration,nat_value,sort;cbn [rename_formula];rewrite lookup_rename,fact_rename,image_rename;rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma declaration_subst P n D i A U d j g v f : subst_formula f (declaration P n D i A U d j g v)=declaration (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f i) (subst_term f A) (subst_term f U) (subst_term f d) (subst_term f j) (subst_term f g) (subst_term f v).
Proof. unfold declaration,nat_value,sort;cbn [subst_formula];rewrite lookup_subst,fact_subst,image_subst;reflexivity. Qed.
Lemma selected_rename P n D i A f : rename_formula f (selected P n D i A)=selected (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f i) (rename_term f A).
Proof. unfold selected;rewrite block_rename,declaration_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma selected_subst P n D i A f : subst_formula f (selected P n D i A)=selected (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f i) (subst_term f A).
Proof. unfold selected;rewrite ArithmeticGroundHornSyntax.block_subst,declaration_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma maps_rename W R P n C D i A f : rename_formula f (maps W R P n C D i A)=maps (rename_term f W) (rename_term f R) (rename_parameters f P) (rename_term f n) (rename_term f C) (rename_term f D) (rename_term f i) (rename_term f A).
Proof. unfold maps;cbn [rename_formula];rewrite fact_rename,selected_rename;reflexivity. Qed.
Lemma maps_subst W R P n C D i A f : subst_formula f (maps W R P n C D i A)=maps (subst_term f W) (subst_term f R) (subst_parameters f P) (subst_term f n) (subst_term f C) (subst_term f D) (subst_term f i) (subst_term f A).
Proof. unfold maps;cbn [subst_formula];rewrite fact_subst,selected_subst;reflexivity. Qed.
Lemma prefix_rename W R P n C D f : rename_formula f (prefix W R P n C D)=prefix (rename_term f W) (rename_term f R) (rename_parameters f P) (rename_term f n) (rename_term f C) (rename_term f D).
Proof. unfold prefix,wf;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename,ArithmeticBoundedClauseSyntax.all_block_rename,maps_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma prefix_subst W R P n C D f : subst_formula f (prefix W R P n C D)=prefix (subst_term f W) (subst_term f R) (subst_parameters f P) (subst_term f n) (subst_term f C) (subst_term f D).
Proof. unfold prefix,wf,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite fact_subst,ArithmeticUniversalBlocks.block_subst,maps_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.

Lemma prefix_bounded W R P n C D : bounded (prefix W R P n C D).
Proof. apply bounded_and;[apply ArithmeticNormalizedFacts.fact_bounded|].
 apply alls_bounded,bounded_imp;[apply fact_bounded|apply exists_bounded].
 unfold declaration,image,nat_value,read,lookup,normal,typing;repeat first [apply fact_bounded|apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_and].
Qed.
Definition select_at G W R P n C D i A (H:derives G (prefix W R P n C D))
 (LK:derives G (fact R (Succ W) Lookup [C;i;A])) : derives G (selected P n D i A).
Proof.
 pose proof (and_right _ _ _ H) as HM.
 assert (B:forall z,z<2->derives G (Le (match z with 0=>A|_=>i end) W)).
 { intros [|[|z]] Hz;try lia;apply reflects;[exact (field_bound _ _ _ _ _ 2 LK)|exact (field_bound _ _ _ _ _ 1 LK)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G W _ _ B HM) as J. rewrite maps_subst,parameters_assign,!assign_up in J;exact (imp_elim _ _ _ J LK).
Defined.
Definition introduce G P n D i A U d j g v (L:derives G (lookup P D i U))
 (N:derives G (nat_value P g v)) (H:derives G (image P n D A (sort g) U d j)): derives G (selected P n D i A).
Proof.
 pose proof (reading _ _ _ _ _ _ _ _ _ H) as RD;pose proof (self _ _ _ _ _ _ _ _ _ H) as RJ.
 eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun z=>match z with 0=>v|1=>g|2=>j|3=>d|_=>U end)).
 - intros [|[|[|[|[|z]]]]] Hz;try lia.
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 N)|apply extend_left].
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 N)|apply extend_left].
   + exact (read_bound _ _ _ _ _ _ 2 RJ).
   + exact (read_bound _ _ _ _ _ _ 2 RD).
   + exact (read_bound _ _ _ _ _ _ 3 RD).
 - rewrite declaration_subst,parameters_assign,!assign_up;apply and_intro;[exact L|apply and_intro;assumption].
Defined.
Definition empty G W R P (MR:derives G (model W R (Succ W))) (M:derives G (conditions P))
 (Q:derives G (Le (query Wf [Zero;atom GEmpty]) (normal_bound P))):
 derives G (prefix W R P Zero (atom GEmpty) (atom GEmpty)).
Proof.
 apply and_intro;[eapply ArithmeticTypingLocalConstructors.wf_empty;[exact (normal_model _ _ M)|exact Q]|].
 pose proof (push 2 W G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
 eapply ArithmeticNormalLookupValues.empty_lookup;[relax PM|apply here].
Defined.
Definition extend_wf G P n D A U d j g v (M:derives G (conditions P)) (N:derives G (nat_value P g v))
 (H:derives G (image P n D A (sort g) U d j)) (Q:derives G (Le (query Wf [Succ n;ext D U]) (normal_bound P))):
 derives G (wf P (Succ n) (ext D U)).
Proof. eapply ArithmeticTypingLocalConstructors.wf_extension;[exact (normal_model _ _ M)|exact (original_model _ _ M)|
 eapply typed;exact H|eapply normal_value;exact H|exact N|exact Q]. Defined.
Lemma leaf_heads_rename v n a f : map (rename_term f) (leaf_heads v n a)=leaf_heads v (rename_term f n) (rename_term f a).
Proof. unfold leaf_heads,script;cbn [map];rewrite !ArithmeticTypedSourceLambda.qt_rename;cbn [map];rewrite ?ArithmeticArgumentPruning.unary_rename;unfold atom;rewrite ?ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Definition variable G W R P n C D a i A (MR:derives G (model W R (Succ W))) (M:derives G (conditions P))
 (PFX:derives G (prefix W R P n C D)) (NV:derives G (fact R (Succ W) Natural [a;i]))
 (GI:derives G (Le (Succ i) n)) (LK:derives G (fact R (Succ W) Lookup [C;i;A]))
 (QN:derives G (Le (invoke Natural [a;i]) (syntax_bound P)))
 (QS:derives G (Le (invoke Scope [n;unary TVar a]) (syntax_bound P)))
 (QT:derives G (Le (query Typing [n;D;unary TVar a;syntax_bound P]) (normal_bound P)))
 (QR:derives G (fits (normal_bound P) (leaf_heads true n a))):
 derives G (packet P n D (unary TVar a) A).
Proof.
 pose proof (and_left _ _ _ PFX) as WF.
 pose proof (ArithmeticNaturalHeadRecovery.recover G W R (syntax_bound P) (syntax_table P) a i MR (original_model _ _ M) NV QN) as N.
 pose proof (push 5 (bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM;cbn [map rename_term] in PM;try rewrite ArithmeticArgumentPruning.unary_rename in PM.
 pose proof (push 5 (bound P) G _ WF) as PWF;unfold raise in PWF;unfold wf in PWF;rewrite ArithmeticNormalizedFacts.fact_rename in PWF;cbn [map rename_term] in PWF;try rewrite ArithmeticArgumentPruning.unary_rename in PWF.
 pose proof (push 5 (bound P) G _ N) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN;try rewrite ArithmeticArgumentPruning.unary_rename in PN.
 pose proof (push 5 (bound P) G _ GI) as PGI;unfold raise in PGI;cbn [rename_formula rename_term] in PGI;cbn [map rename_term] in PGI;try rewrite ArithmeticArgumentPruning.unary_rename in PGI.
 pose proof (push 5 (bound P) G _ QS) as PQS;unfold raise in PQS;cbn [rename_formula rename_term] in PQS;rewrite invoke_rename in PQS;cbn [map rename_term] in PQS;try rewrite ArithmeticArgumentPruning.unary_rename in PQS.
 pose proof (push 5 (bound P) G _ QT) as PQT;unfold raise in PQT;cbn [rename_formula rename_term] in PQT;rewrite ArithmeticTypedSourceLambda.qt_rename in PQT;cbn [map rename_term] in PQT;try rewrite ArithmeticArgumentPruning.unary_rename in PQT.
 pose proof (push 5 (bound P) G _ QR) as PQR;unfold raise in PQR;rewrite ArithmeticTypedSourceLambda.fits_rename,leaf_heads_rename in PQR;cbn [map rename_term] in PQR;try rewrite ArithmeticArgumentPruning.unary_rename in PQR.

 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (select_at _ _ _ _ _ _ _ _ _ PFX LK)].
 unfold raise;rewrite packet_rename,ArithmeticArgumentPruning.unary_rename.
 eapply pack;eapply variable_point;[relax PM|relax PWF|relax PN|relax PGI|eapply and_left;apply here|
   eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|relax PQS| |relax PQR].
 eapply transitive;[|relax PQT]. repeat first [apply reflexive|solve [apply reflects;exact (field_bound _ _ _ _ _ 2 (and_left _ _ _ (here _ _)))]|apply pair_monotone].
Defined.
End ArithmeticTypedSourceImagePrefix.
Print Assumptions ArithmeticTypedSourceImagePrefix.empty.
Print Assumptions ArithmeticTypedSourceImagePrefix.variable.
