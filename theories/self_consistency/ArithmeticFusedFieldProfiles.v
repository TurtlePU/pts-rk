(** The two hereditary outputs have separate code profiles. Thus a large
    hidden codomain in the sorting derivation of a binder cannot inflate the
    allowance for the binder's subject. Structural depth costs an ordinary
    exponential in the code, independently of the depth of the type. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDomainDeductions ArithmeticExponentLaws ArithmeticTreeCodes
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticNumericEnvelopes ArithmeticAffineIterationEnvelope
 ArithmeticReplacementCodeBudget ArithmeticStandardCodeEnvelope ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryFunctionality ArithmeticTypedReplacementSyntax
 ArithmeticFusedBinderAssembly ArithmeticFusedWorkerRow ArithmeticHereditaryNormalSyntax ArithmeticFusedDomainQuotation
 ArithmeticLiftedEnvironmentSyntax ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryConstructors ArithmeticFusedWorkerLeaves
 ArithmeticTypedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticTypedSort ArithmeticHereditaryNormalOperations
 ArithmeticPolynomialWorkerScope ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticClauseAssignments
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticHereditaryProgram ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticWitnessAssignments.
Module ArithmeticFusedFieldProfiles.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedBinderAssembly.ArithmeticFusedBinderAssembly.
Definition exponent M t:=ArithmeticAffineIterationEnvelope.value (numeral 3) (ArithmeticNumericEnvelopes.ambient M) t.
Definition limit M t:=Exp (exponent M t).
Definition field M t u:=envelope (exponent M t) u.
Definition wide M:=Add (binary TPi (limit M M) (limit M M)) (binary TLam (limit M M) (limit M M)).
Definition tracked P N M r k C n D E t A u V:=And (point P N r k C n D E t A u V)
 (And (field M t u) (field M A V)).
Definition tracked_result P N M B r k C n D E t A:=
 ArithmeticBoundedQuantifierBlocks.exists_block 2 B (tracked (up_parameters 2 P) (up_parameters 2 N)
 (ArithmeticClauseFormula.up 2 M) (ArithmeticClauseFormula.up 2 r) (ArithmeticClauseFormula.up 2 k)
 (ArithmeticClauseFormula.up 2 C) (ArithmeticClauseFormula.up 2 n) (ArithmeticClauseFormula.up 2 D)
 (ArithmeticClauseFormula.up 2 E) (ArithmeticClauseFormula.up 2 t) (ArithmeticClauseFormula.up 2 A) (Var 1) (Var 0)).
Lemma field_rename M t u f : rename_formula f (field M t u)=field (rename_term f M) (rename_term f t) (rename_term f u).
Proof. unfold field,exponent;rewrite envelope_rename,ArithmeticAffineIterationEnvelope.value_rename,
 ArithmeticNaturalTotality.ambient_rename;reflexivity. Qed.
Definition base G M t u (H:derives G (Le u M)) : derives G (field M t u).
Proof. eapply enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|].
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact H|apply ArithmeticNumericEnvelopes.value_envelope]. Defined.
Definition extent G M t u s (H:derives G (field M t u)) (HS:derives G (Le t s)) : derives G (Le u (limit M s)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply enlarge;[apply ArithmeticAffineIterationEnvelope.monotone;exact HS|exact H]. Defined.
Definition step G q M t u v w (HA:derives G (field M t v)) (HB:derives G (field M u w)) :
 derives G (field M (binary (tag q) t u) (binary (tag q) v w)).
Proof.
 assert (node:forall C i,derives C (envelope (exponent M i) v)->derives C (envelope (exponent M i) w)->
   derives C (envelope (exponent M (Succ i)) (binary (tag q) v w))).
 { intros C i X Y;eapply enlarge;[apply ArithmeticStandardCodeEnvelope.pair_allowance,reflexive|].
   apply pair_envelope;[|apply pair_envelope;assumption].
   eapply enlarge;[apply next_increases|];apply small_literal;[destruct q;cbn [tag tag_number];lia|].
   eapply transitive;[apply ArithmeticNumericEnvelopes.ambient_small|apply ArithmeticReplacementCodeBudget.input_lower]. }
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G t u)| |].
 - eapply enlarge;[apply ArithmeticAffineIterationEnvelope.monotone,second_bound|].
   apply node;[eapply enlarge;[apply ArithmeticAffineIterationEnvelope.monotone,here|apply under;exact HA]|apply under;exact HB].
 - eapply enlarge;[apply ArithmeticAffineIterationEnvelope.monotone,first_bound|].
   apply node;[apply under;exact HA|eapply enlarge;[apply ArithmeticAffineIterationEnvelope.monotone,ArithmeticCallBounds.forget_successor,here|apply under;exact HB]].
Defined.
Definition product_cover G M : derives G (Le (binary TPi (limit M M) (limit M M)) (wide M)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition lambda_cover G M : derives G (Le (binary TLam (limit M M) (limit M M)) (wide M)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition field_equal G M t x y (HE:derives G (Eq x y)) (BX:derives G (field M t x)):
 derives G (field M t y).
Proof. eapply left_equality;[apply addition_left;exact HE|exact BX]. Defined.
Definition attach G P N M B r k C n D E t A u V (MN:derives G (conditions N))
 (RE:derives G (result P N B r k C n D E t A))
 (RU:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r n E t u))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r n E A V))
 (BU:derives G (field M t u)) (BV:derives G (field M A V)):
 derives G (tracked_result P N M B r k C n D E t A).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 B G _ MN) as PM;
 unfold ArithmeticQuantifierBlocks.raise in PM;rewrite conditions_rename in PM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 B G _ RU) as PU;
 unfold ArithmeticQuantifierBlocks.raise in PU;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PU.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 B G _ RV) as PV;
 unfold ArithmeticQuantifierBlocks.raise in PV;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PV.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 B G _ BU) as HU;
 unfold ArithmeticQuantifierBlocks.raise in HU;rewrite field_rename in HU.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 B G _ BV) as HV;
 unfold ArithmeticQuantifierBlocks.raise in HV;rewrite field_rename in HV.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact RE].
 apply and_intro;[apply here|apply and_intro].
 - eapply field_equal;[eapply (ArithmeticHereditaryFunctionality.replace_unique _ (worker (up_parameters 2 N)));
   [apply functional;apply under;exact PM|apply under;exact PU|eapply and_left;apply here]|apply under;exact HU].
 - eapply field_equal;[eapply (ArithmeticHereditaryFunctionality.replace_unique _ (worker (up_parameters 2 N)));
   [apply functional;apply under;exact PM|apply under;exact PV|eapply and_left;eapply and_right;apply here]|apply under;exact HV].
Defined.
Definition field_limit G M t u (HS:derives G (Le t M)) (HU:derives G (field M t u)) :
 derives G (Le u (limit M M)).
Proof. exact (extent _ _ _ _ _ HU HS). Defined.
Definition product G P N M r k C n D E A T X V U K Y a av b bv c cv
 (MN:derives G (conditions N)) (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (SH:derives G (ArithmeticSupportedLiftResult.shifted N E Y))
 (HA:derives G (tracked P N M r k C n D E A (unary TSort a) X V))
 (HT:derives G (tracked P N M r (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) T (unary TSort b) U K))
 (NA:derives G (grade N a av)) (NB:derives G (grade N b bv)) (NC:derives G (grade N c cv))
 (MX:derives G (maximum N av bv cv)) (BS:derives G (Le (binary TPi A T) M))
 (BT:derives G (Le (unary TSort c) M)) (BN:derives G (Le n (limit M M)))
 (CS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity (limit M M)) (syntax_bound N)))
 (CR:derives G (Le (ArithmeticFusedDomainQuotation.capacity (limit M M)) (normal_bound N)))
 (HR:derives G (ArithmeticFusedWorkerRow.room N (wide M) r n D E (binary TPi A T) (unary TSort c))) :
 derives G (tracked_result P N M (wide M) r k C n D E (binary TPi A T) (unary TSort c)).
Proof.
 pose proof (and_left _ _ _ HA) as PA. pose proof (and_left _ _ _ HT) as PT.
 pose proof (and_left _ _ _ (and_right _ _ _ HA)) as FX. pose proof (and_left _ _ _ (and_right _ _ _ HT)) as FU.
 assert (BX:derives G (Le X (limit M M))) by (eapply field_limit;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact BS]|exact FX]).
 assert (BU:derives G (Le U (limit M M))) by (eapply field_limit;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact BS]|exact FU]).
 pose proof (product_cover G M) as SP.
 pose proof (node_bound _ TPi _ _ _ _ BX BU SP) as BP.
 pose proof (and_left _ _ _ (and_right _ _ _ HR)) as BC.
 pose proof (ArithmeticFusedWorkerLeaves.replace_fit G N _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HR))) BP) as QP.
 pose proof (ArithmeticFusedWorkerLeaves.replace_fit G N _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HR)))) BC) as QC.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G N ArithmeticHereditaryProgram.Replace
 [r;n;E;binary TPi A T;binary TPi X U] 1 QP) as BW.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G N ArithmeticHereditaryProgram.Replace
 [r;n;E;unary TSort c;unary TSort c] 4 QC) as BCW.
 eapply (attach _ _ _ _ _ _ _ _ _ _ _ _ _ (binary TPi X U) (unary TSort c));[exact MN| | | | |].
 - exact (ArithmeticFusedBinderAssembly.product G P N (limit M M) (wide M) r k C n D E A T X V U K Y a av b bv c cv
   MN NE SH PA PT NA NB NC MX BX BU SP BN CS CR HR).
 - eapply ArithmeticHereditaryConstructors.replace_product;[exact (worker_model G N MN)|eapply and_left;exact PA|exact SH|eapply and_left;exact PT|exact QP].
 - eapply ArithmeticHereditaryConstructors.replace_sort;[exact (worker_model G N MN)|exact (ArithmeticTypedSort.scope_sort G N n c cv MN NC BW BCW)|exact QC].
 - exact (step _ PiNode M _ _ _ _ FX FU).
 - exact (base _ _ _ _ BT).
Defined.
Definition abstraction G P N M r k C n D E A T t X V U K u W Y a av b bv
 (MN:derives G (conditions N)) (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (SH:derives G (ArithmeticSupportedLiftResult.shifted N E Y))
 (HA:derives G (tracked P N M r k C n D E A (unary TSort a) X V))
 (HT:derives G (tracked P N M r (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) T (unary TSort b) U K))
 (Hu:derives G (tracked P N M r (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) t T u W))
 (NA:derives G (grade N a av)) (NB:derives G (grade N b bv))
 (BS:derives G (Le (binary TLam A t) M)) (BT:derives G (Le (binary TPi A T) M))
 (BN:derives G (Le n (limit M M)))
 (CS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity (limit M M)) (syntax_bound N)))
 (CR:derives G (Le (ArithmeticFusedDomainQuotation.capacity (limit M M)) (normal_bound N)))
 (HR:derives G (ArithmeticFusedWorkerRow.room N (wide M) r n D E (binary TLam A t) (binary TPi A T))) :
 derives G (tracked_result P N M (wide M) r k C n D E (binary TLam A t) (binary TPi A T)).
Proof.
 pose proof (and_left _ _ _ HA) as PA. pose proof (and_left _ _ _ HT) as PT. pose proof (and_left _ _ _ Hu) as Pu.
 pose proof (and_left _ _ _ (and_right _ _ _ HA)) as FX. pose proof (and_left _ _ _ (and_right _ _ _ HT)) as FU.
 pose proof (and_left _ _ _ (and_right _ _ _ Hu)) as Fu.
 assert (BX:derives G (Le X (limit M M))) by (eapply field_limit;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact BT]|exact FX]).
 assert (BU:derives G (Le U (limit M M))) by (eapply field_limit;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact BT]|exact FU]).
 assert (Bu:derives G (Le u (limit M M))) by (eapply field_limit;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact BS]|exact Fu]).
 pose proof (product_cover G M) as SP. pose proof (lambda_cover G M) as SL.
 pose proof (node_bound _ TPi _ _ _ _ BX BU SP) as BP.
 pose proof (node_bound _ TLam _ _ _ _ BX Bu SL) as BL.
 pose proof (ArithmeticFusedWorkerLeaves.replace_fit G N _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HR))) BL) as QL.
 pose proof (ArithmeticFusedWorkerLeaves.replace_fit G N _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HR)))) BP) as QP.
 eapply (attach _ _ _ _ _ _ _ _ _ _ _ _ _ (binary TLam X u) (binary TPi X U));[exact MN| | | | |].
 - exact (ArithmeticFusedBinderAssembly.lambda G P N (limit M M) (wide M) r k C n D E A T t X V U K u W Y a av b bv
   MN NE SH PA PT Pu NA NB BX BU Bu SP SL BN CS CR HR).
 - eapply ArithmeticHereditaryConstructors.replace_lambda;[exact (worker_model G N MN)|eapply and_left;exact PA|exact SH|eapply and_left;exact Pu|exact QL].
 - eapply ArithmeticHereditaryConstructors.replace_product;[exact (worker_model G N MN)|eapply and_left;exact PA|exact SH|eapply and_left;exact PT|exact QP].
 - exact (step _ LamNode M _ _ _ _ FX Fu).
 - exact (step _ PiNode M _ _ _ _ FX FU).
Defined.
End ArithmeticFusedFieldProfiles.
Print Assumptions ArithmeticFusedFieldProfiles.abstraction.
Print Assumptions ArithmeticFusedFieldProfiles.product.
Print Assumptions ArithmeticFusedFieldProfiles.step.
