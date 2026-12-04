(** A finite literal-support model and its companion list of supported
    environment entries, over an independent actual hereditary worker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementProgram ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortEnvironment ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticInvariantLookup.
Module ArithmeticWorkerBodySortSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Record parameters:=SupportParameters { syntax_bound:term; syntax_table:term; worker_bound:term; support_bound:term; support_table:term; list_bound:term; list_table:term; literal_bound:term }.
Definition map_parameters (f:term->term) P:=SupportParameters (f (syntax_bound P)) (f (syntax_table P)) (f (worker_bound P)) (f (support_bound P)) (f (support_table P)) (f (list_bound P)) (f (list_table P)) (f (literal_bound P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn;rewrite !H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.

Definition listed P E:=ArithmeticEnvironmentInvariantProgram.fact (list_table P) (Succ (list_bound P)) (literal_bound P) E.
Definition entry P t:=ArithmeticWorkerBodySortSupport.fact (support_bound P) (support_table P) (literal_bound P) t.
Definition worker P H:=ArithmeticHereditaryFacts.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) H (Succ (worker_bound P)).
Definition env P:=ArithmeticEnvironmentInvariantProgram.model Context (list_bound P) (support_table P) (Succ (support_bound P)) (list_table P) (Succ (list_bound P)).
Definition room P:=ArithmeticWorkerBodySortEnvironment.bounds (syntax_bound P) (support_bound P) (worker_bound P) (list_bound P) (literal_bound P).
Definition conditions P:=And (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P)))
 (And (ArithmeticWorkerBodySortSupport.model (support_bound P) (support_table P)) (And (env P) (room P))).
Lemma worker_rename P H f : rename_formula f (worker P H)=worker (rename_parameters f P) (rename_term f H).
Proof. unfold worker;rewrite ArithmeticHereditaryFacts.model_rename;reflexivity. Qed.
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions,env,room;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticWorkerBodySortSupport.model_rename,ArithmeticEnvironmentInvariantProgram.model_rename,ArithmeticWorkerBodySortEnvironment.bounds_rename;reflexivity. Qed.
Lemma listed_rename P E f : rename_formula f (listed P E)=listed (rename_parameters f P) (rename_term f E).
Proof. unfold listed;rewrite ArithmeticEnvironmentInvariantProgram.fact_rename;reflexivity. Qed.
Lemma listed_subst P E f : subst_formula f (listed P E)=listed (subst_parameters f P) (subst_term f E).
Proof. unfold listed;rewrite ArithmeticEnvironmentInvariantProgram.fact_subst;reflexivity. Qed.
Lemma entry_rename P t f : rename_formula f (entry P t)=entry (rename_parameters f P) (rename_term f t).
Proof. unfold entry;rewrite ArithmeticWorkerBodySortSupport.fact_rename;reflexivity. Qed.
Lemma entry_subst P t f : subst_formula f (entry P t)=entry (subst_parameters f P) (subst_term f t).
Proof. unfold entry;rewrite ArithmeticWorkerBodySortSupport.fact_subst;reflexivity. Qed.
Definition listed_equal G P E F (EQ:derives G (Eq E F)) (HE:derives G (listed P E)) : derives G (listed P F).
Proof. eapply ArithmeticFactTransport.transport;[|exact HE];split;[apply eq_reflexivity|split;[exact EQ|exact tt]]. Defined.
Definition entry_equal G P t u (EQ:derives G (Eq t u)) (HE:derives G (entry P t)) : derives G (entry P u).
Proof. eapply ArithmeticFactTransport.transport;[|exact HE];split;[apply eq_reflexivity|split;[exact EQ|exact tt]]. Defined.
Definition syntax_model G P (M:derives G (conditions P)):=and_left _ _ _ M.
Definition support_model G P (M:derives G (conditions P)):=and_left _ _ _ (and_right _ _ _ M).
Definition list_model G P (M:derives G (conditions P)):=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)).
Definition limits G P (M:derives G (conditions P)):=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)).
Definition term_head G P t (M:derives G (conditions P)) (B:derives G (Le t (worker_bound P))) :
 derives G (Le (ArithmeticWorkerBodySortSupport.query (literal_bound P) t) (support_bound P)).
Proof. eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|exact B]|eapply and_left;exact (limits _ _ M)]. Defined.
Definition list_head G P t (M:derives G (conditions P)) (B:derives G (Le t (worker_bound P))) :
 derives G (Le (ArithmeticEnvironmentInvariantProgram.query (literal_bound P) t) (list_bound P)).
Proof. eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|exact B]|eapply and_right;exact (limits _ _ M)]. Defined.
Definition lift G P H E F (M:derives G (conditions P)) (MW:derives G (worker P H))
 (L:derives G (listed P E)) (S:derives G (ArithmeticHereditaryFacts.fact H (Succ (worker_bound P)) ArithmeticHereditaryProgram.EnvShift [E;F]))
 (B:derives G (Le (binary GExtend F (unary TVar (nc 0))) (worker_bound P))) :
 derives G (listed P (binary GExtend F (unary TVar (nc 0)))).
Proof.
 eapply ArithmeticEnvironmentInvariantConstructors.extension;[exact (list_model _ _ M)| | |exact (list_head _ _ _ M B)].
 - eapply ArithmeticWorkerBodySortEnvironment.shift_entries;[exact (syntax_model _ _ M)|exact (support_model _ _ M)|exact (list_model _ _ M)|exact MW|exact (limits _ _ M)|exact L|exact S].
 - eapply (ArithmeticWorkerBodySortSupport.leaf _ _ _ true);[exact (support_model _ _ M)|apply eq_reflexivity|].
   eapply term_head;[exact M|eapply transitive;[apply forget_successor,second_bound|exact B]].
Defined.
End ArithmeticWorkerBodySortSetup.
