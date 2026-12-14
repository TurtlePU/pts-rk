(** Structural induction on the literal proof code. Each rule premise carries its own strictly smaller accepted child and its bounded induction result. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticHornOperatorActions ArithmeticClauseAssignments ArithmeticSubstitutionComposition ArithmeticFormulaSubstitution ArithmeticDigitSubstitution ArithmeticBoundedBlockSubstitution ArithmeticBoundedHornOperator ArithmeticCheckerInversion.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGenerationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionComposition ArithmeticFormulaSubstitution ArithmeticFiniteSetActions.
Module ArithmeticSourcePremiseInduction.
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
Import ArithmeticTypedSourceGenerationRules.ArithmeticTypedSourceGenerationRules.
Definition args (e:nat->term) c j i:=match i with 0=>j|1=>c|S (S i)=>e i end.
Definition result I e c j:=subst_formula (args e c j) I.
Definition acted (f:nat->nat) (e:nat->term) i:=rename_term f (e i).
Definition replaced (s:nat->term) (e:nat->term) i:=subst_term s (e i).
Lemma result_ext I e f c j (E:forall z,e z=f z) : result I e c j=result I f c j.
Proof. unfold result;apply ArithmeticFormulaSubstitution.subst_formula_ext;intros [|[|i]];try reflexivity;apply E. Qed.
Lemma result_rename I e c j f : rename_formula f (result I e c j)=result I (acted f e) (rename_term f c) (rename_term f j).
Proof. unfold result;rewrite rename_subst_formula;apply ArithmeticFormulaSubstitution.subst_formula_ext;intros [|[|i]];reflexivity. Qed.
Lemma result_subst I e c j s : subst_formula s (result I e c j)=result I (replaced s e) (subst_term s c) (subst_term s j).
Proof. unfold result;rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext;intros [|[|i]];reflexivity. Qed.
Definition source e c j:=fact (e 1) (Succ (e 0)) Tree [c;j].
Definition row I e c:=BAll (e 0) (Imp (source (acted S e) (shift_term c) (Var 0))
 (result I (acted S e) (shift_term c) (Var 0))).
Definition property I e:=row I (acted S e) (Var 0).
Lemma source_rename e c j f : rename_formula f (source e c j)=source (acted f e) (rename_term f c) (rename_term f j).
Proof. unfold source;rewrite fact_rename;reflexivity. Qed.
Lemma source_subst e c j s : subst_formula s (source e c j)=source (replaced s e) (subst_term s c) (subst_term s j).
Proof. unfold source;rewrite fact_subst;reflexivity. Qed.
Local Ltac ext_terms := apply result_ext;intro i; unfold acted,replaced; rewrite ?rename_shift,?ArithmeticDigitSubstitution.lift_shift,?ArithmeticEquality.instantiate_shift_term; reflexivity.
Lemma row_rename I e c f : rename_formula f (row I e c)=row I (acted f e) (rename_term f c).
Proof.
 unfold row,BAll;cbn [rename_formula rename_term];rewrite source_rename,result_rename,!rename_shift.
 f_equal;f_equal;f_equal.
 - unfold source,acted;rewrite !rename_shift;reflexivity.
 - ext_terms.
Qed.
Lemma row_subst I e c s : subst_formula s (row I e c)=row I (replaced s e) (subst_term s c).
Proof.
 unfold row,BAll;cbn [subst_formula subst_term];rewrite source_subst,result_subst,!ArithmeticDigitSubstitution.lift_shift.
 f_equal;f_equal;f_equal.
 - unfold source,acted,replaced;rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity.
 - ext_terms.
Qed.
Lemma property_rename I e f : rename_formula (lift_rename f) (property I e)=property I (acted f e).
Proof. unfold property;rewrite row_rename;unfold row,source,acted,BAll;rewrite !rename_shift;f_equal;f_equal;f_equal;apply result_ext;intro i;rewrite rename_shift;reflexivity. Qed.
Lemma property_inst I e c : inst c (property I e)=row I e c.
Proof.
 unfold property,inst;rewrite row_subst;unfold row,source,replaced,acted,BAll;rewrite !ArithmeticEquality.instantiate_shift_term.
 f_equal;f_equal;f_equal;apply result_ext;intro i;rewrite ArithmeticEquality.instantiate_shift_term;reflexivity.
Qed.
Lemma row_at I e c j : inst j (Imp (source (acted S e) (shift_term c) (Var 0))
 (result I (acted S e) (shift_term c) (Var 0)))=Imp (source e c j) (result I e c j).
Proof. unfold inst;cbn [subst_formula];rewrite source_subst,result_subst,!ArithmeticEquality.instantiate_shift_term.
 f_equal;[unfold source,replaced,acted;rewrite !ArithmeticEquality.instantiate_shift_term;reflexivity|ext_terms]. Qed.
Lemma property_bounded I e : bounded I -> bounded (property I e).
Proof. intro HI;apply bounded_all,bounded_imp;[apply fact_bounded|apply ArithmeticFiniteSetActions.substitution_bounded,HI]. Qed.
Definition at_row G I e c j (H:derives G (row I e c)) (F:derives G (source e c j)) : derives G (result I e c j).
Proof.
 pose proof (all_elim G _ j H) as E;change (derives G (Imp (Le j (subst_term (replace_zero j) (shift_term (e 0)))) (inst j (Imp (source (acted S e) (shift_term c) (Var 0)) (result I (acted S e) (shift_term c) (Var 0)))))) in E.
 rewrite ArithmeticEquality.instantiate_shift_term,row_at in E;eapply imp_elim;[eapply imp_elim;[exact E|apply reflects;exact (field_bound _ _ _ _ _ 1 F)]|exact F].
Defined.
Definition prior G I e c x j (H:derives G (before (property I e) c)) (L:derives G (Le (Succ x) c))
 (F:derives G (source e x j)) : derives G (result I e x j).
Proof. pose proof (use_row _ _ _ _ H L) as P;rewrite property_inst in P;eapply at_row;[exact P|exact F]. Defined.
Definition child I e c j:=BEx c (And (Le (Succ (Var 0)) (shift_term c))
 (And (source (acted S e) (Var 0) (shift_term j)) (result I (acted S e) (Var 0) (shift_term j)))).
Lemma child_rename I e c j f : rename_formula f (child I e c j)=child I (acted f e) (rename_term f c) (rename_term f j).
Proof. unfold child,BEx;cbn [rename_formula rename_term];rewrite source_rename,result_rename,!rename_shift.
 f_equal;f_equal;f_equal;f_equal;[unfold source,acted;rewrite !rename_shift;reflexivity|ext_terms]. Qed.
Definition install G I e c x j (L:derives G (Le (Succ x) c)) (F:derives G (source e x j)) (Y:derives G (result I e x j)) :
 derives G (child I e c j).
Proof.
 apply (ex_intro _ _ x);unfold inst;cbn [subst_formula subst_term];rewrite source_subst,result_subst,!ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[apply ArithmeticCallBounds.forget_successor,L|apply and_intro;[exact L|apply and_intro]].
 - unfold source,acted,replaced;rewrite !ArithmeticEquality.instantiate_shift_term;exact F.
 - rewrite (result_ext _ _ e);[exact Y|intro i;apply ArithmeticEquality.instantiate_shift_term].
Defined.
Fixpoint forest I e c js:=match js with nil=>Eq Zero Zero|j::js=>And (child I e c j) (forest I e c js) end.
Lemma forest_rename I e c js f : rename_formula f (forest I e c js)=forest I (acted f e) (rename_term f c) (map (rename_term f) js).
Proof. induction js;[reflexivity|cbn [forest map rename_formula];rewrite child_rename,IHjs;reflexivity]. Qed.
Definition from_children k : forall G I e c cs js, length js=k ->
 derives G (model (e 0) (e 1) (Succ (e 0))) -> derives G (before (property I e) c) ->
 derives G (Le cs c) -> derives G (fact (e 1) (Succ (e 0)) Children [cs;codes js]) -> derives G (forest I e c js).
Proof.
 induction k as [|k IH];intros G I e c cs [|j js] E M P L F;try discriminate;[apply eq_reflexivity|].
 pose proof (push 2 (e 0) G _ M) as K;unfold raise in K;rewrite model_rename in K.
 pose proof (push 2 (e 0) G _ P) as HP;unfold raise in HP;rewrite before_rename,property_rename in HP.
 pose proof (push 2 (e 0) G _ L) as B.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (unpack_head G (e 0) (e 1) cs j (codes js) M F)].
 unfold raise;rewrite forest_rename;cbn [map forest].
 match goal with |-derives (?F::?C) _=> pose proof (and_left _ _ _ (here C F)) as HC;
 pose proof (and_left _ _ _ (and_right _ _ _ (here C F))) as HT;
 pose proof (and_right _ _ _ (and_right _ _ _ (here C F))) as HR end.
 assert (DL:derives _ (Le (Succ (Var 1)) (up 2 c))) by (eapply transitive;[|apply under;exact B];eapply right_equality;[exact HC|apply ArithmeticPairDeductions.left_bound]).
 apply and_intro.
 - eapply install;[exact DL|exact HT|eapply prior;[apply under;exact HP|exact DL|exact HT]].
 - eapply IH with (cs:=Var 0);[rewrite length_map;cbn in E;lia|apply under;exact K|apply under;exact HP| |].
   + eapply transitive;[|apply under;exact B];eapply right_equality;[exact HC|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
   + rewrite <-ArithmeticTypedSourceApplicationRules.codes_rename;exact HR.
Defined.
End ArithmeticSourcePremiseInduction.
Print Assumptions ArithmeticSourcePremiseInduction.prior.
Print Assumptions ArithmeticSourcePremiseInduction.from_children.
