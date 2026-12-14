(** Derive both actual prefix extensions. Source declarations use the fixed
    original typing model; destination scope and normality come from the
    actual replacement. No extended-prefix hypothesis is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerLimits
 ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetLimits
 ArithmeticTypedOffsetPrefix ArithmeticOffsetContextData ArithmeticPolynomialWorkerScope ArithmeticSerializationBounds
 ArithmeticSerializationCarrier ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftInstances ArithmeticSupportedLiftPrefix
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticOriginalModelExistence ArithmeticFormulaActions ArithmeticBoundedWorkerLimitActions ArithmeticJointWorkerDataGuards
 ArithmeticFactTransport ArithmeticEquality ArithmeticSupportedLiftActions ArithmeticTypedLiftModelActions ArithmeticSupportedPrefixCapacity.
Module ArithmeticBinderPrefixConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSupportedLiftActions.ArithmeticSupportedLiftActions.
Definition typed P n E t a:=fact (ArithmeticTypingOffsetParameters.out_aux P)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;E;t;unary TSort a].
Lemma typed_rename P n E t a f : rename_formula f (typed P n E t a)=typed
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f a).
Proof. unfold typed;rewrite fact_rename;cbn [map rename_term];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition numeric P a v:=fact (ArithmeticTypingOffsetParameters.out_original P)
 (Succ (ArithmeticTypingOffsetParameters.out_bound P)) Natural [a;v].
Lemma numeric_rename P a v f : rename_formula f (numeric P a v)=numeric
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_term f a) (rename_term f v).
Proof. unfold numeric;rewrite fact_rename;reflexivity. Qed.
Definition from_scope_model_covered G N L C (P:ArithmeticTypingOffsetParameters.parameters) h V D Rscope n Db d F r Z A T a av
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity P h V D))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (MR:derives G (model (ArithmeticPolynomialWorkerScope.capacity (ArithmeticHereditaryNormalSetup.worker_bound N)) Rscope (Succ (ArithmeticPolynomialWorkerScope.capacity (ArithmeticHereditaryNormalSetup.worker_bound N)))))
 (DH:derives G (Le (Succ d) h)) (FC:derives G (Le F C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (SB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound N) V))
 (NB:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound N) V))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r (Add n d) Z A T))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N (Add n d) Z))
 (SC:derives G (fact (ArithmeticTypingOffsetParameters.scope_table P)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound P)) Context [n;Db]))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n Db d F))
 (TA:derives G (fact (ArithmeticTypingOffsetParameters.out_aux P)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Add n d;F;T;unary TSort a]))
 (NV:derives G (fact (ArithmeticTypingOffsetParameters.out_original P)
 (Succ (ArithmeticTypingOffsetParameters.out_bound P)) Natural [a;av])) :
 derives G (ArithmeticTypedOffsetPrefix.state P n Db (Succ d) (binary GExtend F T)).
Proof.
 assert (XD:derives G (Le (ArithmeticHereditaryNormalSetup.worker_bound N) D)).
 { eapply transitive;[exact (ArithmeticSupportedLiftInstances.source_bound G N L C)|exact UD]. }
 eapply ArithmeticTypedOffsetPrefix.extension;
 [exact MQ|exact (ArithmeticSupportedPrefixCapacity.depth_cover G P h V D CP (Succ d) DH)|
 exact SC|exact PF|
 exact MR|
 exact (ArithmeticSupportedPrefixCapacity.scope_context G P h V D MQ CP (ArithmeticHereditaryNormalSetup.worker_bound N) XD)|
 |exact TA| |exact NV|].
 - eapply ArithmeticPolynomialWorkerScope.replacement;
   [exact MN|exact MR|
    apply reflexive|exact HW|exact NE].
 - eapply ArithmeticRelativeModelCarrier.two_model_fact;
   [| |exact (ArithmeticHereditaryNormalSetup.original_model G N MN)|
    exact (ArithmeticTypingOffsetModels.target_original G _ MQ)|exact (ArithmeticHereditaryNormalSetup.normal_model G N MN)|
    exact (ArithmeticTypingOffsetSetup.target_auxiliary G _ MQ)|
    exact (ArithmeticHereditaryNormal.replace_normal G N r (Add n d) Z A T MN HW NE)].
   + eapply transitive;[exact NB|].
     eapply transitive;[exact (ArithmeticSupportedPrefixCapacity.helper_original G P h V D MQ CP)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity G _ MQ)].
   + eapply transitive;[exact SB|exact (ArithmeticSupportedPrefixCapacity.helper_original G P h V D MQ CP)].
 - eapply transitive;[exact (ArithmeticSupportedLiftPrefix.extended_bound G N L C D F r (Add n d) Z A T 4 FC UD HW)|exact (ArithmeticSupportedPrefixCapacity.data_seed G P h V D CP)].
Defined.

Definition from_scope_model_scoped G N L C C0 R0 N0 h V D q Rscope n Db d F r Z A T a av
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected C0 R0 N0 h V D q)))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (MR:derives G (model (ArithmeticPolynomialWorkerScope.capacity (ArithmeticHereditaryNormalSetup.worker_bound N)) Rscope (Succ (ArithmeticPolynomialWorkerScope.capacity (ArithmeticHereditaryNormalSetup.worker_bound N)))))
 (DH:derives G (Le (Succ d) h)) (FC:derives G (Le F C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (SB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound N) V))
 (NB:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound N) V))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r (Add n d) Z A T))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N (Add n d) Z))
 (SC:derives G (fact (ArithmeticTypingOffsetParameters.scope_table (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.scope_bound (selected C0 R0 N0 h V D q))) Context [n;Db]))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db d F))
 (TA:derives G (fact (ArithmeticTypingOffsetParameters.out_aux (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound (selected C0 R0 N0 h V D q)))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Add n d;F;T;unary TSort a]))
 (NV:derives G (fact (ArithmeticTypingOffsetParameters.out_original (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.out_bound (selected C0 R0 N0 h V D q))) Natural [a;av])) :
 derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db (Succ d) (binary GExtend F T)).
Proof. exact (from_scope_model_covered G N L C (selected C0 R0 N0 h V D q) h V D Rscope n Db d F r Z A T a av MQ
 (ArithmeticSupportedPrefixCapacity.selected _ C0 R0 N0 h V D q) MN MR DH FC UD SB NB HW NE SC PF TA NV). Defined.
Definition from_scope_model G N L C C0 R0 N0 h V D q Rscope n Db d F r Z A T a av
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected C0 R0 N0 h V D q)))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (MR:derives G (model (ArithmeticPolynomialWorkerScope.capacity (ArithmeticHereditaryNormalSetup.worker_bound N)) Rscope (Succ (ArithmeticPolynomialWorkerScope.capacity (ArithmeticHereditaryNormalSetup.worker_bound N)))))
 (DH:derives G (Le (Succ d) h)) (FC:derives G (Le F C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (SB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound N) V))
 (NB:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound N) V))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r (Add n d) Z A T))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N (Add n d) Z))
 (WB:derives G (fact N0 (Succ C0) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db]))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db d F))
 (TA:derives G (fact (ArithmeticTypingOffsetParameters.out_aux (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound (selected C0 R0 N0 h V D q)))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Add n d;F;T;unary TSort a]))
 (NV:derives G (fact (ArithmeticTypingOffsetParameters.out_original (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.out_bound (selected C0 R0 N0 h V D q))) Natural [a;av])) :
 derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db (Succ d) (binary GExtend F T)).
Proof. exact (from_scope_model_scoped G N L C C0 R0 N0 h V D q Rscope n Db d F r Z A T a av
 MQ MN MR DH FC UD SB NB HW NE (ArithmeticTypingOffsetCarrier.wf_scope G _ n Db MQ WB) PF TA NV). Defined.
Definition construct_covered G N L C (P:ArithmeticTypingOffsetParameters.parameters) h V D n Db d F r Z A T a av
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity P h V D))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (DH:derives G (Le (Succ d) h)) (FC:derives G (Le F C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (SB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound N) V))
 (NB:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound N) V))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r (Add n d) Z A T))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N (Add n d) Z))
 (SC:derives G (fact (ArithmeticTypingOffsetParameters.scope_table P)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound P)) Context [n;Db]))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n Db d F))
 (TA:derives G (fact (ArithmeticTypingOffsetParameters.out_aux P)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Add n d;F;T;unary TSort a]))
 (NV:derives G (fact (ArithmeticTypingOffsetParameters.out_original P)
 (Succ (ArithmeticTypingOffsetParameters.out_bound P)) Natural [a;av])) :
 derives G (ArithmeticTypedOffsetPrefix.state P n Db (Succ d) (binary GExtend F T)).
Proof.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PMQ.
 pose proof (renaming _ _ Datatypes.S CP) as PCP;rewrite ArithmeticSupportedPrefixCapacity.capacity_ren in PCP.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PMN.
 pose proof (renaming _ _ Datatypes.S DH) as PDH;cbn [rename_formula rename_term] in PDH.
 pose proof (renaming _ _ Datatypes.S FC) as PFC;cbn [rename_formula rename_term] in PFC.
 pose proof (renaming _ _ Datatypes.S UD) as PUD;cbn [rename_formula rename_term] in PUD.
 rewrite ArithmeticJointWorkerDataGuards.next_data_rename in PUD.
 pose proof (renaming _ _ Datatypes.S SB) as PSB;cbn [rename_formula rename_term] in PSB.
 pose proof (renaming _ _ Datatypes.S NB) as PNB;cbn [rename_formula rename_term] in PNB.
 pose proof (renaming _ _ Datatypes.S HW) as PHW;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PHW.
 pose proof (renaming _ _ Datatypes.S NE) as PNE;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in PNE.
 pose proof (renaming _ _ Datatypes.S SC) as PSC;rewrite fact_rename in PSC;cbn [map rename_term] in PSC.
 pose proof (renaming _ _ Datatypes.S PF) as PPF;rewrite ArithmeticTypedOffsetPrefix.state_rename in PPF.
 change (derives G (typed P (Add n d) F T a)) in TA.
 pose proof (renaming _ _ Datatypes.S TA) as PTA;rewrite typed_rename in PTA;cbn [rename_term] in PTA.
 change (derives G (numeric P a av)) in NV.
 pose proof (renaming _ _ Datatypes.S NV) as PNV;rewrite numeric_rename in PNV.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (ArithmeticPolynomialWorkerScope.capacity (ArithmeticHereditaryNormalSetup.worker_bound N)) (Succ (ArithmeticPolynomialWorkerScope.capacity (ArithmeticHereditaryNormalSetup.worker_bound N))))|].
 unfold shift_formula;rewrite ArithmeticTypedOffsetPrefix.state_rename,ArithmeticBoundedWorkerLimitActions.binary_rename;cbn [rename_term].
 eapply (from_scope_model_covered _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S N) (shift_term L) (shift_term C) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (shift_term h) (shift_term V) (shift_term D) (Var 0) (shift_term n) (shift_term Db) (shift_term d) (shift_term F) (shift_term r) (shift_term Z) (shift_term A) (shift_term T) (shift_term a) (shift_term av)).
 - apply under;exact PMQ.
 - apply under;exact PCP.
 - apply under;exact PMN.
 - cbn [ArithmeticHereditaryNormalSetup.rename_parameters ArithmeticHereditaryNormalSetup.map_parameters ArithmeticHereditaryNormalSetup.worker_bound];rewrite <-(ArithmeticPolynomialWorkerScope.capacity_rename (ArithmeticHereditaryNormalSetup.worker_bound N) Datatypes.S);eapply and_right;apply here.
 - apply under;exact PDH.
 - apply under;exact PFC.
 - apply under;exact PUD.
 - apply under;exact PSB.
 - apply under;exact PNB.
 - apply under;exact PHW.
 - apply under;exact PNE.
 - apply under;exact PSC.
 - apply under;exact PPF.
 - apply under;exact PTA.
 - apply under;exact PNV.
Defined.

Definition construct_scoped G N L C C0 R0 N0 h V D q n Db d F r Z A T a av
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected C0 R0 N0 h V D q)))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (DH:derives G (Le (Succ d) h)) (FC:derives G (Le F C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (SB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound N) V))
 (NB:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound N) V))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r (Add n d) Z A T))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N (Add n d) Z))
 (SC:derives G (fact (ArithmeticTypingOffsetParameters.scope_table (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.scope_bound (selected C0 R0 N0 h V D q))) Context [n;Db]))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db d F))
 (TA:derives G (fact (ArithmeticTypingOffsetParameters.out_aux (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound (selected C0 R0 N0 h V D q)))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Add n d;F;T;unary TSort a]))
 (NV:derives G (fact (ArithmeticTypingOffsetParameters.out_original (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.out_bound (selected C0 R0 N0 h V D q))) Natural [a;av])) :
 derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db (Succ d) (binary GExtend F T)).
Proof. exact (construct_covered G N L C (selected C0 R0 N0 h V D q) h V D n Db d F r Z A T a av MQ
 (ArithmeticSupportedPrefixCapacity.selected _ C0 R0 N0 h V D q) MN DH FC UD SB NB HW NE SC PF TA NV). Defined.
Definition construct G N L C C0 R0 N0 h V D q n Db d F r Z A T a av
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected C0 R0 N0 h V D q)))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (DH:derives G (Le (Succ d) h)) (FC:derives G (Le F C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (SB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound N) V))
 (NB:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound N) V))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r (Add n d) Z A T))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N (Add n d) Z))
 (WB:derives G (fact N0 (Succ C0) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db]))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db d F))
 (TA:derives G (fact (ArithmeticTypingOffsetParameters.out_aux (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound (selected C0 R0 N0 h V D q)))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Add n d;F;T;unary TSort a]))
 (NV:derives G (fact (ArithmeticTypingOffsetParameters.out_original (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.out_bound (selected C0 R0 N0 h V D q))) Natural [a;av])) :
 derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db (Succ d) (binary GExtend F T)).
Proof. exact (construct_scoped G N L C C0 R0 N0 h V D q n Db d F r Z A T a av
 MQ MN DH FC UD SB NB HW NE (ArithmeticTypingOffsetCarrier.wf_scope G _ n Db MQ WB) PF TA NV). Defined.
End ArithmeticBinderPrefixConstruction.
Print Assumptions ArithmeticBinderPrefixConstruction.construct.
Print Assumptions ArithmeticBinderPrefixConstruction.construct_scoped.

Print Assumptions ArithmeticBinderPrefixConstruction.construct_covered.
