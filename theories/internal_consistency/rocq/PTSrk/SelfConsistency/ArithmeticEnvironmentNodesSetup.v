(** Fixed models and derived head capacities for raw environment node bounds. *)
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
Module ArithmeticEnvironmentNodesSetup.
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

Record parameters:=EnvironmentNodeParameters { syntax_bound:term; syntax_table:term; raw_bound:term; raw_table:term; node_bound:term; node_table:term; list_bound:term; list_table:term; entry_bound:term }.
Definition map_parameters (f:term->term) P:=EnvironmentNodeParameters (f (syntax_bound P)) (f (syntax_table P)) (f (raw_bound P)) (f (raw_table P)) (f (node_bound P)) (f (node_table P)) (f (list_bound P)) (f (list_table P)) (f (entry_bound P)).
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

Definition listed P E:=ArithmeticEnvironmentNodesProgram.fact (list_bound P) (list_table P) (entry_bound P) E.
Definition entry P t:=ArithmeticBoundedTermNodes.entry (node_bound P) (node_table P) (entry_bound P) t.
Definition lookup P E i v:=ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Get [E;i;v].
Definition mapped P E F:=ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Map [E;F].
Definition shifted P t u:=ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Shift [Zero;t;u].
Lemma listed_rename P E f : rename_formula f (listed P E)=listed (rename_parameters f P) (rename_term f E).
Proof. unfold listed;rewrite ArithmeticEnvironmentNodesProgram.fact_rename;reflexivity. Qed.
Lemma listed_subst P E f : subst_formula f (listed P E)=listed (subst_parameters f P) (subst_term f E).
Proof. unfold listed;rewrite ArithmeticEnvironmentNodesProgram.fact_subst;reflexivity. Qed.
Lemma entry_rename P t f : rename_formula f (entry P t)=entry (rename_parameters f P) (rename_term f t).
Proof. unfold entry;rewrite ArithmeticBoundedTermNodes.entry_rename;reflexivity. Qed.
Lemma entry_subst P t f : subst_formula f (entry P t)=entry (subst_parameters f P) (subst_term f t).
Proof. unfold entry;rewrite ArithmeticBoundedTermNodes.entry_subst;reflexivity. Qed.
Lemma lookup_rename P E i v f : rename_formula f (lookup P E i v)=lookup (rename_parameters f P) (rename_term f E) (rename_term f i) (rename_term f v).
Proof. unfold lookup;rewrite ArithmeticRawReplacementProgram.fact_rename;reflexivity. Qed.
Lemma lookup_subst P E i v f : subst_formula f (lookup P E i v)=lookup (subst_parameters f P) (subst_term f E) (subst_term f i) (subst_term f v).
Proof. unfold lookup;rewrite ArithmeticRawReplacementProgram.fact_subst;reflexivity. Qed.
Lemma mapped_rename P E F f : rename_formula f (mapped P E F)=mapped (rename_parameters f P) (rename_term f E) (rename_term f F).
Proof. unfold mapped;rewrite ArithmeticRawReplacementProgram.fact_rename;reflexivity. Qed.
Lemma mapped_subst P E F f : subst_formula f (mapped P E F)=mapped (subst_parameters f P) (subst_term f E) (subst_term f F).
Proof. unfold mapped;rewrite ArithmeticRawReplacementProgram.fact_subst;reflexivity. Qed.
Lemma shifted_rename P t u f : rename_formula f (shifted P t u)=shifted (rename_parameters f P) (rename_term f t) (rename_term f u).
Proof. unfold shifted;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma shifted_subst P t u f : subst_formula f (shifted P t u)=shifted (subst_parameters f P) (subst_term f t) (subst_term f u).
Proof. unfold shifted;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition conditions P:=And (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))) (And (ArithmeticRawReplacementProgram.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))) (And (ArithmeticTermNodesProgram.model (node_bound P) (node_table P)) (And (ArithmeticEnvironmentNodesProgram.model (list_bound P) (node_bound P) (node_table P) (list_table P)) (And (Le (ArithmeticEnvironmentNodesProgram.query (entry_bound P) (raw_bound P)) (list_bound P)) (And (Le (ArithmeticTermNodesProgram.query (Add (syntax_bound P) (raw_bound P)) (entry_bound P)) (node_bound P)) (Le (Succ Zero) (entry_bound P))))))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticRawReplacementProgram.model_rename,ArithmeticTermNodesProgram.model_rename,ArithmeticEnvironmentNodesProgram.model_rename,ArithmeticEnvironmentNodesProgram.query_rename;unfold ArithmeticTermNodesProgram.query;rewrite invoke_rename;reflexivity. Qed.
Definition syntax_model G P (HM:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. eapply and_left;exact HM. Defined.
Definition raw_model G P (HM:derives G (conditions P)) : derives G (ArithmeticRawReplacementProgram.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition node_model G P (HM:derives G (conditions P)) : derives G (ArithmeticTermNodesProgram.model (node_bound P) (node_table P)).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition list_model G P (HM:derives G (conditions P)) : derives G (ArithmeticEnvironmentNodesProgram.model (list_bound P) (node_bound P) (node_table P) (list_table P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition list_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticEnvironmentNodesProgram.query (entry_bound P) (raw_bound P)) (list_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition node_capacity G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticTermNodesProgram.query (Add (syntax_bound P) (raw_bound P)) (entry_bound P)) (node_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition entry_positive G P (HM:derives G (conditions P)) : derives G (Le (Succ Zero) (entry_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition listed_equal G P E F (EQ:derives G (Eq E F)) (HE:derives G (listed P E)) : derives G (listed P F).
Proof. exact (ArithmeticEnvironmentNodes.fact_equal G _ _ _ E F EQ HE). Defined.
Definition entry_equal G P t u (EQ:derives G (Eq t u)) (HE:derives G (entry P t)) : derives G (entry P u).
Proof. exact (ArithmeticBoundedTermNodes.transport G _ _ _ t u EQ HE). Defined.
Definition list_head G P E (HM:derives G (conditions P)) (HE:derives G (Le E (raw_bound P))) :
 derives G (Le (ArithmeticEnvironmentNodesProgram.query (entry_bound P) E) (list_bound P)).
Proof.
 eapply transitive;[|exact (list_capacity G P HM)].
 apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|exact HE].
Defined.
Definition count_head G P t s (HM:derives G (conditions P))
 (HT:derives G (Le t (Add (syntax_bound P) (raw_bound P)))) (HS:derives G (Le s (entry_bound P))) :
 derives G (Le (ArithmeticTermNodesProgram.query t s) (node_bound P)).
Proof. eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[exact HT|exact HS]|exact (node_capacity G P HM)]. Defined.
Definition shift_entry G P t u (HM:derives G (conditions P))
 (HF:derives G (shifted P t u)) (HE:derives G (entry P t)) : derives G (entry P u).
Proof.
 eapply ArithmeticBoundedTermNodes.shift;[exact (syntax_model G P HM)|exact (node_model G P HM)| |exact HF|exact HE].
 apply count_head;[exact HM|apply extend_right|apply reflexive].
Defined.
Definition fresh_entry G P (HM:derives G (conditions P))
 (HB:derives G (Le (unary TVar (nc 0)) (raw_bound P))) : derives G (entry P (unary TVar (nc 0))).
Proof.
 apply (ArithmeticBoundedTermNodes.leaf _ _ _ _ true);[exact (node_model G P HM)|exact (entry_positive G P HM)|].
 apply count_head;[exact HM|eapply transitive;[exact HB|apply extend_left]|exact (entry_positive G P HM)].
Defined.
End ArithmeticEnvironmentNodesSetup.
