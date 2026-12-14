(** The lower-rank codomain computed at a rank-one contraction is literally
    the original substitution, and its normal quote aligns it with the
    hereditary image of the original classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticAdditionOrder ArithmeticClauseFormula
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport
 ArithmeticModelCarrier ArithmeticJointApplicationBounds ArithmeticJointApplicationAssembly ArithmeticElementaryTypeAlignment ArithmeticElementaryTypingApplication
 ArithmeticElementaryNormalTypeNaturality ArithmeticElementaryNaturalityResult ArithmeticWorkerBodyRankOneOrigin ArithmeticWorkerBodyZeroOutputs
 ArithmeticSubstitutionModelRecovery ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticQuoteOutputSyntax ArithmeticReadbackWitness
 ArithmeticRawInterchangeSyntax.
Module ArithmeticFusedRankOneClassifierAlignment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition fields Q (f:nat->term) i:=match i with 12|13|14=>Succ Zero|15=>syntax_bound Q|16=>syntax_table Q|17=>normal_bound Q|18=>normal_table Q|_=>f i end.
Definition natural N Q f:=ArithmeticElementaryNormalTypeNaturality.inputs N (fields Q f).
Definition limits N Q w:=And (Le (ArithmeticSubstitutionModelRecovery.size w) (syntax_bound N))
 (And (Le (ArithmeticPolynomialWorkerScope.capacity w) (syntax_bound Q)) (Le (ArithmeticFusedDomainQuotation.capacity w) (normal_bound Q))).
Lemma natural_ren N Q f g:rename_formula g (natural N Q f)=natural (rename_parameters g N) (rename_parameters g Q) (fun i=>rename_term g (f i)).
Proof. unfold natural;rewrite ArithmeticElementaryNormalTypeNaturality.inputs_rename;reflexivity. Qed.
Lemma limits_ren N Q w f:rename_formula f (limits N Q w)=limits (rename_parameters f N) (rename_parameters f Q) (rename_term f w).
Proof. unfold limits;cbn [rename_formula];rewrite ArithmeticSubstitutionModelRecovery.size_rename,ArithmeticPolynomialWorkerScope.capacity_rename,
 ArithmeticFusedDomainQuotation.capacity_rename;reflexivity. Qed.
Definition agreement G Q n U C V X (MQ:derives G (conditions Q))
 (SUB:derives G (ArithmeticCheckerFacts.fact (syntax_table Q) (Succ (syntax_bound Q)) Substitute [Zero;U;C;V]))
 (QT:derives G (ArithmeticQuoteOutputSyntax.certificate true (normal_bound Q) (normal_table Q) n V))
 (OUT:derives G (ArithmeticElementaryNaturalityResult.result (syntax_bound Q) (syntax_table Q) (normal_bound Q) (normal_table Q) n U C X)):
 derives G (Eq V X).
Proof.
 pose proof (renaming _ _ Datatypes.S MQ) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S SUB) as PS;rewrite ArithmeticCheckerFacts.fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (renaming _ _ Datatypes.S OUT) as PO;rewrite ArithmeticElementaryNaturalityResult.result_rename in PO.
 eapply ex_elim;[exact QT|];unfold shift_formula;cbn [rename_formula].
 pose (p:=fun i=>match i with 0=>shift_term n|8=>shift_term C|9=>shift_term U|10=>shift_term X
 |15=>shift_term (syntax_bound Q)|16=>shift_term (syntax_table Q)|17=>shift_term (normal_bound Q)|18=>shift_term (normal_table Q)
 |19=>shift_term V|20=>Var 0|21=>shift_term V|_=>Zero end).
 eapply (ArithmeticElementaryTypeAlignment.from_result _ p).
 - apply and_intro;[exact (original_model _ _ (under _ _ _ PM))|exact (normal_model _ _ (under _ _ _ PM))].
 - apply and_intro;[apply under;exact PS|do 2 eapply and_right;apply here].
 - apply under;exact PO.
Defined.
Definition align G N Q f w V (MQ:derives G (conditions Q)) (H:derives G (natural N Q f)) (L:derives G (limits N Q w))
 (CS:derives G (Le (syntax_bound N) (syntax_bound Q))) (CN:derives G (Le (normal_bound N) (normal_bound Q)))
 (BN:derives G (Le (f 0) w)) (BC:derives G (Le (f 8) w)) (BU:derives G (Le (f 9) w)) (BV:derives G (Le V w))
 (SF:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) SubstituteForm [Zero;Zero;f 0;f 8;f 9;V])):
 derives G (Eq V (f 10)).
Proof.
 pose (p:=fields Q f). pose proof (ArithmeticElementaryNormalTypeNaturality.ready _ _ p H) as MN.
 pose proof (ArithmeticElementaryNormalTypeNaturality.replace_body _ _ p H) as RC.
 pose proof (ArithmeticElementaryNormalTypeNaturality.replace_argument _ _ p H) as RU.
 pose proof (ArithmeticHereditaryNormal.replace_normal _ N (Succ Zero) (f 0) (f 2) (f 5) (f 9) MN RU
 (ArithmeticElementaryNormalTypeNaturality.environment_normal _ _ p H)) as NU.
 pose proof (ArithmeticHereditaryNormal.replace_normal _ N (Succ Zero) (Succ (f 0)) (ArithmeticRawInterchangeSyntax.lifted (f 3)) (f 4) (f 8) MN RC
 (ArithmeticElementaryNormalTypeNaturality.lifted_normal _ _ p H)) as NC.
 pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped _ N (f 0) (f 9) MN (ArithmeticJointApplicationBounds.worker_field _ N Replace [Succ Zero;f 0;f 2;f 5;f 9] 1 RU)
 (ArithmeticJointApplicationBounds.worker_field _ N Replace [Succ Zero;f 0;f 2;f 5;f 9] 4 RU) NU) as SU.
 pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped _ N (Succ (f 0)) (f 8) MN
 (ArithmeticJointApplicationBounds.worker_field _ N Replace [Succ Zero;Succ (f 0);ArithmeticRawInterchangeSyntax.lifted (f 3);f 4;f 8] 1 RC)
 (ArithmeticJointApplicationBounds.worker_field _ N Replace [Succ Zero;Succ (f 0);ArithmeticRawInterchangeSyntax.lifted (f 3);f 4;f 8] 4 RC) NC) as SC.
 pose proof (ArithmeticHereditaryNormal.substitute_normal _ N Zero Zero _ _ _ _ MN SF NU) as NV.
 assert (VQ:derives G (ArithmeticHereditaryNormalSyntax.normal Q (f 0) V)).
 { eapply (ArithmeticJointApplicationAssembly.normal_fact _ N Q ArithmeticNormalizedProgram.Normal);[exact MN|exact MQ|exact CS|exact CN|].
   eapply ArithmeticFactTransport.transport;[|exact NV];split;[apply ArithmeticAdditionOrder.left_zero|split;[apply eq_reflexivity|exact tt]]. }
 eapply (agreement G Q (f 0) (f 9) (f 8) V (f 10) MQ).
 - eapply (ArithmeticModelCarrier.original_fact _ _ _ _ _ Substitute);[exact CS|exact (original_model _ _ MN)|exact (original_model _ _ MQ)|].
   eapply (ArithmeticWorkerBodyZeroOutputs.original_fact _ _ _ _ _ w (f 0) (f 8) (f 9) V);
   [apply and_intro;[exact (original_model _ _ MN)|exact (worker_model _ _ MN)]| |exact SF].
   apply and_intro;[eapply and_left;exact L|apply and_intro;[exact SC|apply and_intro;[exact SU|apply and_intro;[exact BN|apply and_intro;assumption]]]].
 - eapply (ArithmeticFusedDomainQuotation.quote _ Q w);[exact MQ|eapply and_left;eapply and_right;exact L|do 2 eapply and_right;exact L|exact BN|exact BV|exact VQ].
 - exact (ArithmeticElementaryNaturalityResult.construct _ _ p H).
Defined.
End ArithmeticFusedRankOneClassifierAlignment.
Print Assumptions ArithmeticFusedRankOneClassifierAlignment.align.
