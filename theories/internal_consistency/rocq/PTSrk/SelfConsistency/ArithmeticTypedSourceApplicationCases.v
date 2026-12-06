(** Bounded case packages for the original application and congruence rules. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackLambdaCases ArithmeticNormalizedInversion ArithmeticRelativeHornActions ArithmeticNormalizedFacts.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductRead ArithmeticTypingInversion ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNaturalFunctionality ArithmeticMaximumFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductTyping.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticTypedSourceImageApplication.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationChildren ArithmeticTypedSourceHeadCases ArithmeticWorkerTransportNeutral.
Module ArithmeticTypedSourceApplicationCases.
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
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
Module X:=ArithmeticTypedSourceImageApplication.ArithmeticTypedSourceImageApplication.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module E:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Module C:=ArithmeticTypedSourceApplicationChildren.ArithmeticTypedSourceApplicationChildren.
Module H:=ArithmeticTypedSourceHeadCases.ArithmeticTypedSourceHeadCases.
Module W:=ArithmeticWorkerTransportNeutral.ArithmeticWorkerTransportNeutral.
Local Abbreviation fs:= (nat->term).
Definition act f (a:fs) i:=rename_term f (a i).
Definition lifts0 k (a:fs) i:=up k (a i).
Definition node (q:option W.kind) a b:=match q with None=>lam a b|Some h=>W.head_term h a b end.
Lemma node_rename q a b f:rename_term f (node q a b)=node q (rename_term f a) (rename_term f b).
Proof. destruct q as [[| | |]|];unfold node,W.head_term,lam;first [apply ArithmeticArgumentPruning.unary_rename|apply binary_rename]. Qed.
Lemma node_subst q a b f:subst_term f (node q a b)=node q (subst_term f a) (subst_term f b).
Proof. destruct q as [[| | |]|];reflexivity. Qed.
(** The ambient tuple stores depth, context, both functions, both arguments,
    the original domain, and the original codomain, in that order. *)
Definition data P (p:fs) q (w:fs):=And
 (X.values P (p 0) (p 1) (p 2) (p 4) (p 6) (p 7) (node q (w 0) (w 1)) (w 2)
  (w 3) (w 4) (w 5) (w 6) (w 7) (w 10) (w 11) (w 12) (w 13) (w 14) (w 15) (w 16) (w 17))
 (And (read P (p 0) (p 3) (w 8) (node q (w 0) (w 1))) (read P (p 0) (p 5) (w 9) (w 2))).
Definition variant P p q:=ArithmeticBoundedQuantifierBlocks.exists_block 18 (bound P)
 (data (up_parameters 18 P) (lifts0 18 p) q Var).
Definition alternatives P p:=Or (variant P p None) (Or (variant P p (Some W.SortHead))
 (Or (variant P p (Some W.VariableHead)) (Or (variant P p (Some W.ProductHead)) (variant P p (Some W.ApplicationHead))))).
Lemma data_rename P p q w f:rename_formula f (data P p q w)=data (rename_parameters f P) (act f p) q (act f w).
Proof. unfold data,act;cbn [rename_formula];rewrite X.values_rename,!read_rename,!node_rename;reflexivity. Qed.
Lemma data_subst P p q w f:subst_formula f (data P p q w)=data (subst_parameters f P) (fun i=>subst_term f (p i)) q (fun i=>subst_term f (w i)).
Proof. unfold data;cbn [subst_formula];rewrite X.values_subst,!read_subst,!node_subst;reflexivity. Qed.
Lemma variant_rename P p q f:rename_formula f (variant P p q)=variant (rename_parameters f P) (act f p) q.
Proof. unfold variant;rewrite block_rename,data_rename,up_parameters_rename;unfold data,act,lifts0;rewrite !up_rename;reflexivity. Qed.
Lemma alternatives_rename P p f:rename_formula f (alternatives P p)=alternatives (rename_parameters f P) (act f p).
Proof. unfold alternatives;cbn [rename_formula];rewrite !variant_rename;reflexivity. Qed.
Definition inject G P p q (H0:derives G (variant P p q)):derives G (alternatives P p).
Proof. destruct q as [[| | |]|];unfold alternatives;first [apply or_left;exact H0|apply or_right,or_left;exact H0|
 apply or_right,or_right,or_left;exact H0|apply or_right,or_right,or_right,or_left;exact H0|apply or_right,or_right,or_right,or_right;exact H0]. Defined.
Definition close G P (p:fs) q F a b (v k:fs)
 (HX:derives G (X.values P (p 0) (p 1) (p 2) (p 4) (p 6) (p 7) F (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
 (k 7) (k 6) (k 5) (k 4) (k 3) (k 2) (k 1) (k 0)))
 (RF:derives G (read P (p 0) (p 3) (v 7) F)) (RU:derives G (read P (p 0) (p 5) (v 8) (v 1)))
 (EQ:derives G (Eq F (node q a b))) (BA:derives G (Le a F)) (BB:derives G (Le b F)):derives G (alternatives P p).
Proof.
 pose proof (and_left _ _ _ HX) as DA;pose proof (and_right _ _ _ HX) as HC;pose proof (and_left _ _ _ HC) as DC.
 apply and_right in HC;pose proof (and_left _ _ _ HC) as IF;apply and_right in HC;pose proof (and_left _ _ _ HC) as IU;apply and_right in HC.
 pose proof (I.reading _ _ _ _ _ _ _ _ _ IF) as LF;pose proof (I.self _ _ _ _ _ _ _ _ _ IF) as LI.
 pose proof (I.reading _ _ _ _ _ _ _ _ _ IU) as LU;pose proof (I.self _ _ _ _ _ _ _ _ _ IU) as LJ.
 pose proof (and_left _ _ _ HC) as AN;pose proof (and_left _ _ _ (and_right _ _ _ HC)) as BN.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HC))) as MX.
 eapply (inject _ _ _ q);eapply (ArithmeticWitnessAssignments.witnesses _ 18 _ _ (fun i=>match i with
 0=>a|1=>b|2=>v 1|3=>v 2|4=>v 3|5=>v 4|6=>v 5|7=>v 6|8=>v 7|9=>v 8|10=>k 7|11=>k 6|12=>k 5|13=>k 4|14=>k 3|15=>k 2|16=>k 1|_=>k 0 end)).
 - intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]]] B0;try lia.
   + eapply transitive;[exact BA|exact (read_bound _ _ _ _ _ _ 3 LF)].
   + eapply transitive;[exact BB|exact (read_bound _ _ _ _ _ _ 3 LF)].
   + exact (read_bound _ _ _ _ _ _ 3 LU).
   + exact (read_bound _ _ _ _ _ _ 2 LF).
   + exact (read_bound _ _ _ _ _ _ 2 LI).
   + exact (read_bound _ _ _ _ _ _ 2 LU).
   + exact (read_bound _ _ _ _ _ _ 2 LJ).
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 2 MX)|apply extend_left].
   + exact (read_bound _ _ _ _ _ _ 2 RF).
   + exact (read_bound _ _ _ _ _ _ 2 RU).
   + exact (read_bound _ _ _ _ _ _ 3 DA).
   + exact (read_bound _ _ _ _ _ _ 3 DC).
   + exact (read_bound _ _ _ _ _ _ 2 DA).
   + exact (read_bound _ _ _ _ _ _ 2 DC).
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 AN)|apply extend_left].
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 AN)|apply extend_left].
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 BN)|apply extend_left].
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 BN)|apply extend_left].
 - rewrite data_subst,parameters_assign;unfold data,lifts0;rewrite !assign_up;cbn [subst_term].
   apply and_intro;[apply and_intro;[exact DA|apply and_intro;[exact DC|apply and_intro;[|apply and_intro;[exact IU|exact HC]]]]|].
   + eapply E.change_result;[exact EQ|exact IF].
   + apply and_intro;[|exact RU];eapply ArithmeticFactTransport.transport;[|exact RF].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|exact tt]]]].
Defined.
Definition loose P (p v k:fs):=And (X.values P (p 0) (p 1) (p 2) (p 4) (p 6) (p 7) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
 (k 7) (k 6) (k 5) (k 4) (k 3) (k 2) (k 1) (k 0))
 (And (read P (p 0) (p 3) (v 7) (v 0)) (read P (p 0) (p 5) (v 8) (v 1))).
Lemma loose_rename P p v k f:rename_formula f (loose P p v k)=loose (rename_parameters f P) (act f p) (act f v) (act f k).
Proof. unfold loose,act;cbn [rename_formula];rewrite X.values_rename,!read_rename;reflexivity. Qed.
Definition witnessed q F:=match q with None=>lambda F|Some k=>H.witnessed k F end.
Definition branch G P p v k q (H0:derives G (loose P p v k)) (HC:derives G (witnessed q (v 0))):derives G (alternatives P p).
Proof.
 pose proof (push 2 (v 0) G _ H0) as PH;unfold raise in PH;rewrite loose_rename in PH.
 destruct q as [mode|];eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HC| |exact HC];
 unfold raise;rewrite alternatives_rename.
 - eapply (close _ _ _ (Some mode) _ (Var 1) (Var 0) (act (fun i=>2+i) v) (act (fun i=>2+i) k)).
   + apply under;eapply and_left;exact PH.
   + apply under;eapply and_left;eapply and_right;exact PH.
   + apply under;do 2 eapply and_right;exact PH.
   + apply here.
   + apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (v 0) G 1 ltac:(lia)).
   + apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (v 0) G 0 ltac:(lia)).
 - eapply (close _ _ _ None _ (Var 1) (Var 0) (act (fun i=>2+i) v) (act (fun i=>2+i) k)).
   + apply under;eapply and_left;exact PH.
   + apply under;eapply and_left;eapply and_right;exact PH.
   + apply under;do 2 eapply and_right;exact PH.
   + apply here.
   + apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (v 0) G 1 ltac:(lia)).
   + apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (v 0) G 0 ltac:(lia)).
Defined.
Definition exposed G P p v k (HM:derives G (conditions P)) (H0:derives G (loose P p v k)):derives G (alternatives P p).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ H0)))) as IF.
 pose proof (H.classify G P (p 0) (v 0) HM (I.normal_value _ _ _ _ _ _ _ _ _ IF)) as CASE.
 eapply or_elim;[exact CASE|eapply (branch _ _ _ _ _ None);[apply under;exact H0|apply here]|].
 eapply or_elim;[apply here|eapply (branch _ _ _ _ _ (Some W.SortHead));[do 2 apply under;exact H0|apply here]|].
 eapply or_elim;[apply here|eapply (branch _ _ _ _ _ (Some W.VariableHead));[do 3 apply under;exact H0|apply here]|].
 eapply or_elim;[apply here|eapply (branch _ _ _ _ _ (Some W.ProductHead));[do 4 apply under;exact H0|apply here]|
 eapply (branch _ _ _ _ _ (Some W.ApplicationHead));[do 4 apply under;exact H0|apply here]].
Defined.
Definition children G P (p v:fs) (HM:derives G (conditions P))
 (H0:derives G (C.points P (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) v)):
 derives G (alternatives P p).
Proof.
 pose proof (push 8 (bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 8 (bound P) G _ (and_right _ _ _ H0)) as PR;unfold raise in PR;cbn [rename_formula] in PR;rewrite !read_rename in PR.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|eapply and_left;exact H0];unfold raise;rewrite alternatives_rename.
 eapply (exposed _ _ _ (act (fun i=>8+i) v) Var);[apply under;exact PM|apply and_intro;[apply here|apply under;exact PR]].
Defined.
Theorem split G P (p:fs) (HM:derives G (conditions P))
 (H0:derives G (C.prepared P (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7))):derives G (alternatives P p).
Proof.
 pose proof (push 9 (bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H0];unfold raise;rewrite alternatives_rename.
 eapply (children _ _ _ Var);[apply under;exact PM|apply here].
Qed.
End ArithmeticTypedSourceApplicationCases.
Print Assumptions ArithmeticTypedSourceApplicationCases.split.
