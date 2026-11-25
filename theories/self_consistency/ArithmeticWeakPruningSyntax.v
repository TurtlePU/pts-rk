(** Bounded pruning witnesses and the source-code induction interface.
+    The destination may be smaller than the source normalized carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticHeadReadbackEnvelope ArithmeticNeutralReadbackEnvelope ArithmeticQuoteSlack ArithmeticNumeralExponent ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticExponentLaws ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticWeakReadbackConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticWeakPruningBounds.
Module ArithmeticWeakPruningSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticWeakPruningBounds.ArithmeticWeakPruningBounds.
Definition weak V T n t d u:=ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [n;t;d;u].
Lemma weak_rename V T n t d u rho : rename_formula rho (weak V T n t d u)=weak
 (rename_term rho V) (rename_term rho T) (rename_term rho n) (rename_term rho t) (rename_term rho d) (rename_term rho u).
Proof. unfold weak;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma weak_subst V T n t d u sigma : subst_formula sigma (weak V T n t d u)=weak
 (subst_term sigma V) (subst_term sigma T) (subst_term sigma n) (subst_term sigma t) (subst_term sigma d) (subst_term sigma u).
Proof. unfold weak,ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition fields A n t u:=And (Le n A) (And (Le t A) (Le u A)).
Definition witness Z Q n t u w:=And (envelope (exponent t) w) (weak Z Q n t w u).
Definition result Z Q A n t u:=BEx (data A)
 (witness (shift_term Z) (shift_term Q) (shift_term n) (shift_term t) (shift_term u) (Var 0)).
Lemma fields_rename A n t u rho : rename_formula rho (fields A n t u)=fields
 (rename_term rho A) (rename_term rho n) (rename_term rho t) (rename_term rho u).
Proof. reflexivity. Qed.
Lemma fields_subst A n t u sigma : subst_formula sigma (fields A n t u)=fields
 (subst_term sigma A) (subst_term sigma n) (subst_term sigma t) (subst_term sigma u).
Proof. reflexivity. Qed.
Lemma witness_rename Z Q n t u w rho : rename_formula rho (witness Z Q n t u w)=witness
 (rename_term rho Z) (rename_term rho Q) (rename_term rho n) (rename_term rho t) (rename_term rho u) (rename_term rho w).
Proof. unfold witness;cbn [rename_formula];rewrite envelope_rename,exponent_rename,weak_rename;reflexivity. Qed.
Lemma witness_subst Z Q n t u w sigma : subst_formula sigma (witness Z Q n t u w)=witness
 (subst_term sigma Z) (subst_term sigma Q) (subst_term sigma n) (subst_term sigma t) (subst_term sigma u) (subst_term sigma w).
Proof. unfold witness,envelope;cbn [subst_formula subst_term];rewrite exponent_subst,numeral_subst,weak_subst;reflexivity. Qed.
Lemma result_rename Z Q A n t u rho : rename_formula rho (result Z Q A n t u)=result
 (rename_term rho Z) (rename_term rho Q) (rename_term rho A) (rename_term rho n) (rename_term rho t) (rename_term rho u).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite witness_rename,!rename_shift,data_rename;reflexivity. Qed.
Lemma result_subst Z Q A n t u sigma : subst_formula sigma (result Z Q A n t u)=result
 (subst_term sigma Z) (subst_term sigma Q) (subst_term sigma A) (subst_term sigma n) (subst_term sigma t) (subst_term sigma u).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite witness_subst,!lift_shift,data_subst;reflexivity. Qed.
Lemma result_bounded Z Q A n t u : bounded (result Z Q A n t u).
Proof. apply bounded_ex,bounded_and;[constructor|apply ArithmeticNormalizedFacts.fact_bounded]. Qed.
Definition introduce G Z Q A n t u w (HT:derives G (Le t A))
 (HE:derives G (envelope (exponent t) w)) (HF:derives G (weak Z Q n t w u)) : derives G (result Z Q A n t u).
Proof.
 apply (ex_intro _ _ w);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite witness_subst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[eapply code_bound;[exact HT|exact HE]|apply and_intro;[exact HE|exact HF]].
Defined.
Definition equal_n G Z Q A n t u v (HE:derives G (Eq n v))
 (HR:derives G (result Z Q A n t u)) : derives G (result Z Q A v t u).
Proof. pose proof (eq_subst G n v (result (shift_term Z) (shift_term Q) (shift_term A) (Var 0) (shift_term t) (shift_term u))) as HX.
 unfold inst in HX;rewrite !result_subst,!instantiate_shift_term in HX;cbn [subst_term replace_zero] in HX;exact (HX HE HR). Defined.
Definition equal_t G Z Q A n t u v (HE:derives G (Eq t v))
 (HR:derives G (result Z Q A n t u)) : derives G (result Z Q A n v u).
Proof. pose proof (eq_subst G t v (result (shift_term Z) (shift_term Q) (shift_term A) (shift_term n) (Var 0) (shift_term u))) as HX.
 unfold inst in HX;rewrite !result_subst,!instantiate_shift_term in HX;cbn [subst_term replace_zero] in HX;exact (HX HE HR). Defined.
Definition equal_u G Z Q A n t u v (HE:derives G (Eq u v))
 (HR:derives G (result Z Q A n t u)) : derives G (result Z Q A n t v).
Proof. pose proof (eq_subst G u v (result (shift_term Z) (shift_term Q) (shift_term A) (shift_term n) (shift_term t) (Var 0))) as HX.
 unfold inst in HX;rewrite !result_subst,!instantiate_shift_term in HX;cbn [subst_term replace_zero] in HX;exact (HX HE HR). Defined.
Definition point N T Z Q A t n d u:=Imp (weak N T n t d u) (Imp (fields A n t u) (result Z Q A n t u)).
Definition at_code N T Z Q A t:=ArithmeticBoundedQuantifierBlocks.alls 3 N
 (point (up 3 N) (up 3 T) (up 3 Z) (up 3 Q) (up 3 A) (up 3 t) (Var 2) (Var 1) (Var 0)).
Definition property N T Z Q A:=at_code (shift_term N) (shift_term T) (shift_term Z) (shift_term Q) (shift_term A) (Var 0).
Lemma point_bounded N T Z Q A t n d u : bounded (point N T Z Q A t n d u).
Proof. apply bounded_imp;[apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_imp;[repeat constructor|apply result_bounded]]. Qed.
Lemma at_bounded N T Z Q A t : bounded (at_code N T Z Q A t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename N T Z Q A t n d u rho : rename_formula rho (point N T Z Q A t n d u)=
 point (rename_term rho N) (rename_term rho T) (rename_term rho Z) (rename_term rho Q) (rename_term rho A) (rename_term rho t) (rename_term rho n) (rename_term rho d) (rename_term rho u).
Proof. unfold point;cbn [rename_formula];rewrite weak_rename,fields_rename,result_rename;reflexivity. Qed.
Lemma at_rename N T Z Q A t rho : rename_formula rho (at_code N T Z Q A t)=at_code (rename_term rho N) (rename_term rho T) (rename_term rho Z) (rename_term rho Q) (rename_term rho A) (rename_term rho t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma point_subst N T Z Q A t n d u sigma : subst_formula sigma (point N T Z Q A t n d u)=
 point (subst_term sigma N) (subst_term sigma T) (subst_term sigma Z) (subst_term sigma Q) (subst_term sigma A) (subst_term sigma t) (subst_term sigma n) (subst_term sigma d) (subst_term sigma u).
Proof. unfold point;cbn [subst_formula];rewrite weak_subst,fields_subst,result_subst;reflexivity. Qed.
Lemma at_subst N T Z Q A t sigma : subst_formula sigma (at_code N T Z Q A t)=at_code (subst_term sigma N) (subst_term sigma T) (subst_term sigma Z) (subst_term sigma Q) (subst_term sigma A) (subst_term sigma t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst N T Z Q A t : inst t (property N T Z Q A)=at_code N T Z Q A t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename N T Z Q A rho : rename_formula (lift_rename rho) (property N T Z Q A)=
 property (rename_term rho N) (rename_term rho T) (rename_term rho Z) (rename_term rho Q) (rename_term rho A).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property N T Z Q A : past (property N T Z Q A)=
 before (property (shift_term N) (shift_term T) (shift_term Z) (shift_term Q) (shift_term A)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G N T Z Q A t n d u (HA:derives G (at_code N T Z Q A t))
 (HF:derives G (weak N T n t d u)) (HB:derives G (fields A n t u)) : derives G (result Z Q A n t u).
Proof.
 pose (a:=fun i=>match i with 0=>u|1=>d|_=>n end).
 assert (BN:forall i,i<3->derives G (Le (a i) N)).
 { intros [|[|[|i]]] Hi;try lia;unfold a;apply reflects;
 [exact (field_bound G T (Succ N) (slot WeakTarget) [n;t;d;u] 3 HF)|
 exact (field_bound G T (Succ N) (slot WeakTarget) [n;t;d;u] 2 HF)|
 exact (field_bound G T (Succ N) (slot WeakTarget) [n;t;d;u] 0 HF)]. }
 pose proof (assigned 3 G N _ a BN HA) as HX;rewrite point_subst,!assign_up in HX.
 exact (imp_elim _ _ _ (imp_elim _ _ _ HX HF) HB).
Defined.
Definition prior G N T Z Q A t f n d u (HP:derives G (before (property N T Z Q A) t))
 (HL:derives G (Le (Succ f) t)) (HF:derives G (weak N T n f d u))
 (HB:derives G (fields A n f u)) : derives G (result Z Q A n f u).
Proof. pose proof (use_row G _ t f HP HL) as HX;rewrite property_inst in HX;exact (use_at G N T Z Q A f n d u HX HF HB). Defined.
End ArithmeticWeakPruningSyntax.
Print Assumptions ArithmeticWeakPruningSyntax.introduce.
Print Assumptions ArithmeticWeakPruningSyntax.use_at.
