(** Invert a literal typing-rule certificate while retaining the complete original generating clause. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticHornOperatorActions ArithmeticClauseAssignments ArithmeticSubstitutionComposition ArithmeticFormulaSubstitution ArithmeticDigitSubstitution ArithmeticBoundedBlockSubstitution ArithmeticBoundedHornOperator ArithmeticCheckerInversion.
Module ArithmeticTypedSourceGenerationRules.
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
Import ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews ArithmeticCheckerRules.ArithmeticCheckerRules.
Definition constructors:=[rule_sort;rule_variable;rule_product;rule_lambda;rule_application].
Definition genuine V R k D t T r js:=program_at constructors V R (Succ V) (invoke Rule [r;tj k D t T;js]).
Lemma genuine_bounded V R k D t T r js : bounded (genuine V R k D t T r js).
Proof. apply ArithmeticFiniteSetActions.substitution_bounded,ArithmeticPositiveSyntax.formula_bounded,ArithmeticBoundedHornOperator.operator_bounded. Qed.
Lemma genuine_rename V R k D t T r js f : rename_formula f (genuine V R k D t T r js)=genuine
 (rename_term f V) (rename_term f R) (rename_term f k) (rename_term f D) (rename_term f t) (rename_term f T) (rename_term f r) (rename_term f js).
Proof. unfold genuine,program_at;rewrite renamed_instance,ArithmeticPositiveSyntax.formula_rename,ArithmeticHornOperatorActions.operator_rename,!rename_shift,invoke_rename;cbn [map];rewrite tj_rename;reflexivity. Qed.
Lemma subst_inst A t f : subst_formula f (inst t A)=inst (subst_term f t) (subst_formula (lift_subst f) A).
Proof. rewrite ArithmeticBoundedBlockSubstitution.body_inst;unfold inst;rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext;intros [|i];reflexivity. Qed.
Lemma genuine_subst V R k D t T r js f : subst_formula f (genuine V R k D t T r js)=genuine
 (subst_term f V) (subst_term f R) (subst_term f k) (subst_term f D) (subst_term f t) (subst_term f T) (subst_term f r) (subst_term f js).
Proof. unfold genuine,program_at;rewrite subst_inst,ArithmeticPositiveSyntax.formula_subst,ArithmeticHornModelSubstitution.original_operator_subst,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Definition conversion k D t T js A s:=Eq (codes [tj k D t A;ej k D A T (unary TSort s)]) js.
Definition converted V k D t T js:=ArithmeticBoundedQuantifierBlocks.exists_block 2 V (conversion (up 2 k) (up 2 D) (up 2 t) (up 2 T) (up 2 js) (Var 1) (Var 0)).
Lemma conversion_rename k D t T js A s f : rename_formula f (conversion k D t T js A s)=
 conversion (rename_term f k) (rename_term f D) (rename_term f t) (rename_term f T) (rename_term f js) (rename_term f A) (rename_term f s).
Proof. unfold conversion;cbn [rename_formula];rewrite ArithmeticTypedSourceApplicationRules.codes_rename;cbn [map];rewrite tj_rename,ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma conversion_subst k D t T js A s f : subst_formula f (conversion k D t T js A s)=
 conversion (subst_term f k) (subst_term f D) (subst_term f t) (subst_term f T) (subst_term f js) (subst_term f A) (subst_term f s).
Proof. reflexivity. Qed.
Lemma converted_rename V k D t T js f : rename_formula f (converted V k D t T js)=
 converted (rename_term f V) (rename_term f k) (rename_term f D) (rename_term f t) (rename_term f T) (rename_term f js).
Proof. unfold converted;rewrite block_rename,conversion_rename,!up_rename;reflexivity. Qed.
Definition convert G V R k D t T r js : branch rule_conversion G V R (Succ V) (invoke Rule [r;tj k D t T;js]) (converted V k D t T js).
Proof.
 unfold branch;change (local_count rule_conversion) with 9;unfold raise;rewrite converted_rename.
 let args:=eval cbv [head rule_conversion make] in (head rule_conversion) in lazymatch args with invoke Rule ?args=>
 match goal with |-derives ?C _=>
 pose proof (argument C rule_conversion R (Succ V) Rule args [r;tj k D t T;js] 1 eq_refl (here _ _)) as J;
 pose proof (argument C rule_conversion R (Succ V) Rule args [r;tj k D t T;js] 2 eq_refl (here _ _)) as K end end.
 cbn [nth] in J,K;change (local_count rule_conversion) with 9 in J,K;unfold up in J;rewrite tj_rename in J.
 destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ J) as [EK [ED [ET ER]]].
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>Var 7|_=>Var 5 end)).
 - intros [|[|i]] H;try lia;apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - rewrite conversion_subst,!assign_up;unfold conversion.
   eapply ArithmeticEquality.transitivity;[|exact K];cbn [codes];apply ArithmeticCallCongruence.pair_equal.
   + apply ArithmeticTypedSourceApplicationRules.tj_equal;[apply symmetry;exact EK|apply symmetry;exact ED|apply symmetry;exact ET|apply eq_reflexivity].
   + apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticTypedSourceApplicationRules.ej_equal;[apply symmetry;exact EK|apply symmetry;exact ED|apply eq_reflexivity|apply symmetry;exact ER|apply eq_reflexivity]|apply eq_reflexivity].
Defined.
Definition reject G V R k D t T r js c tag x args
 (HC:head c=invoke Rule args) (HJ:nth 1 args Zero=unary tag x) (NE:tag_number tag<>tag_number CVar) :
 branch c G V R (Succ V) (invoke Rule [r;tj k D t T;js]) Bot.
Proof.
 unfold branch;match goal with |-derives ?S _=>pose proof (argument S c R (Succ V) Rule args [r;tj k D t T;js] 1 HC (here _ _)) as E end;
 cbn [nth] in E;unfold up in E;rewrite HJ,tj_rename in E.
 eapply ArithmeticTreeDeductions.unary_distinct;[exact NE|exact E].
Defined.
Definition separate G P : forall Q V R b q,derives G (program_at (P++Q) V R b q)->derives G (Or (program_at P V R b q) (program_at Q V R b q)).
Proof.
 revert G;induction P as [|c P IH];intros G Q V R b q H;cbn [List.app] in H.
 - apply or_right;exact H.
 - rewrite program_cons in H|-*;eapply or_elim;[exact H|apply or_left,or_left,here|].
   eapply or_elim;[eapply IH;apply here|apply or_left,or_right,here|apply or_right,here].
Defined.
Theorem view G V R k D t T r js (M:derives G (model V R (Succ V)))
 (H:derives G (fact R (Succ V) Rule [r;tj k D t T;js])) : derives G (Or (genuine V R k D t T r js) (converted V k D t T js)).
Proof.
 pose (q:=invoke Rule [r;tj k D t T;js]).
 pose proof (ArithmeticCheckerInversion.invert G Rule V R (Succ V) [r;tj k D t T;js] M (and_left _ _ _ H) (and_right _ _ _ H)) as I.
 change (derives G (program_at (rule_empty::rule_extend::constructors++[rule_conversion;rule_reflexivity;rule_symmetry;rule_transitivity;rule_beta;rule_product_equality;rule_lambda_equality;rule_application_equality;rule_equality_conversion]) V R (Succ V) q)) in I.
 rewrite program_cons in I;eapply or_elim;[exact I| |].
 - apply false_elim;eapply run_branch;[eapply (reject _ _ _ _ _ _ _ _ _ rule_empty GEmpty);[reflexivity|reflexivity|discriminate]|apply here].
 - match goal with |-derives (?A::_) _=>let P:=fresh in pose proof (here G A) as P;rewrite program_cons in P;eapply or_elim;[exact P| |] end.
   + apply false_elim;eapply run_branch;[eapply (reject _ _ _ _ _ _ _ _ _ rule_extend GEmpty);[reflexivity|reflexivity|discriminate]|apply here].
   + eapply or_elim;[eapply (separate _ constructors);apply here|apply or_left,here|].
     eapply run;[|apply here]. split;[|].
     * unfold branch,raise;cbn [rename_formula];apply or_right;exact (convert _ _ _ _ _ _ _ _ _).
     * repeat (split;[unfold branch;apply false_elim;eapply (reject _ _ _ _ _ _ _ _ _ _ ERefl);[reflexivity|reflexivity|discriminate]|]);exact tt.
Qed.
End ArithmeticTypedSourceGenerationRules.
Print Assumptions ArithmeticTypedSourceGenerationRules.view.
