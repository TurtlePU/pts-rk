(** Compact operational outputs already carry normality and identity readback in
    the original target input model, at the price prepaid before choosing it. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallBounds ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinderPrefixes ArithmeticHereditaryProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations ArithmeticHereditaryNaturalitySetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix
 ArithmeticFixedOriginInterpretation ArithmeticOffsetSubstitutionSetup ArithmeticSupportedLiftNumerics ArithmeticUniformRawReplacement ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticJointEnvironment
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureCurrent ArithmeticFusedFutureFrameAnchor ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureRankOne ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureTyping ArithmeticFusedFutureNaturality ArithmeticFusedFutureSupportedPrior ArithmeticFusedFutureSupportedChild ArithmeticFusedFutureComputedEntry ArithmeticFusedEnvironmentWidth ArithmeticFusedTerminalEnvironment ArithmeticFusedWorkerRow ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroSelection ArithmeticFusedFutureSibling ArithmeticFusedFutureRankOneResult ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureBinderReturn ArithmeticFusedFuturePhysicalShift ArithmeticFusedBinderAssembly ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation ArithmeticModelCarrier StructuralCodes ArithmeticSupportedLiftResult ArithmeticTypedReplacementSyntax ArithmeticFusedFuturePhysicalAssembly ArithmeticTypedModelSyntax ArithmeticHereditaryNormal ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier ArithmeticQuoteOutputSyntax ArithmeticNormalQuotation ArithmeticRawNormalRecovery ArithmeticNormalizedModelExistence ArithmeticFormulaActions ArithmeticDomainDeductions.
Module ArithmeticFusedFuturePhysicalNormal.
Import StructuralCodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module K:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module L:=ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module M:=ArithmeticFusedFutureMapChoice.ArithmeticFusedFutureMapChoice.
Module Y:=ArithmeticFusedFutureCompactChoice.ArithmeticFusedFutureCompactChoice.
Module R:=ArithmeticFusedRankOneReplaySyntax.ArithmeticFusedRankOneReplaySyntax.
Module Z:=ArithmeticFusedFutureLiftedBudget.ArithmeticFusedFutureLiftedBudget.
Module U:=ArithmeticFusedFutureCurrent.ArithmeticFusedFutureCurrent.
Module C:=ArithmeticFusedFutureComputedEntry.ArithmeticFusedFutureComputedEntry.
Local Abbreviation one:=(Succ Zero).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Local Ltac piece H:=solve [field H].
Module H:=ArithmeticFusedFuturePhysicalChild.ArithmeticFusedFuturePhysicalChild.
Module A0:=ArithmeticFusedBinderAssembly.ArithmeticFusedBinderAssembly.
Module T:=ArithmeticFusedFutureBinderReturn.ArithmeticFusedFutureBinderReturn.
Module Narrow:=ArithmeticFusedFutureRankOneResult.ArithmeticFusedFutureRankOneResult.

Local Abbreviation normal K n t:= (ArithmeticHereditaryNormalSyntax.normal K n t).
Local Abbreviation nlow P n t:=(fact (Q.src_aux P) (Succ (Q.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;t]).
Local Abbreviation scoped P n t:=(fact (Q.src_original P) (Succ (Q.src_bound P)) Scope [n;t]).
Local Abbreviation quote P n t:=(ArithmeticQuoteOutputSyntax.certificate true (Q.src_bound P) (Q.src_aux P) n t).
Local Abbreviation small:=ArithmeticFusedDomainQuotation.small.
Local Abbreviation cap:=ArithmeticFusedDomainQuotation.capacity.
Definition from_model G P B n t U (hp:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (mu:derives G (ArithmeticNormalizedFacts.model (small B) (Q.src_original P) (Succ (Q.src_bound P)) U (Succ (small B))))
 (b:derives G (Le (cap B) (Q.src_bound P))) (bn:derives G (Le n B)) (bt:derives G (Le t B))
 (nn:derives G (nlow P n t)) (sc:derives G (scoped P n t)):derives G (quote P n t).
Proof. pose proof (ArithmeticTypingOffsetSetup.source_auxiliary _ P hp) as m.
 eapply ArithmeticNormalQuotation.quote_normal;[exact mu|exact m|exact b|].
 eapply (ArithmeticRawNormalRecovery.recover _ true);[exact m|exact (ArithmeticTypingOffsetSetup.source_original _ P hp)|exact mu|apply reflexive|exact nn|exact sc|].
 do 3 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [apply reflexive|exact bn|exact bt]|]);apply reflexive.
Defined.
Definition quotation G P B n t (hp:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (b:derives G (Le (cap B) (Q.src_bound P))) (bn:derives G (Le n B)) (bt:derives G (Le t B))
 (nn:derives G (nlow P n t)) (sc:derives G (scoped P n t)):derives G (quote P n t).
Proof. pose proof (renaming _ _ Datatypes.S hp) as hm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in hm.
 pose proof (renaming _ _ Datatypes.S b) as bb;cbn [rename_formula] in bb;rewrite ArithmeticFusedDomainQuotation.capacity_rename in bb.
 pose proof (renaming _ _ Datatypes.S nn) as nf;rewrite fact_rename in nf.
 pose proof (renaming _ _ Datatypes.S sc) as ss;rewrite fact_rename in ss.
 eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model G (small B) (Q.src_original P) (Succ (Q.src_bound P)) (Succ (small B)))|].
 unfold shift_formula;rewrite ArithmeticQuoteOutputSyntax.certificate_rename.
 eapply (from_model _ (Q.rename_parameters Datatypes.S P) (shift_term B) _ _ (Var 0));[apply under;exact hm|unfold shift_term;rewrite <-ArithmeticFusedDomainQuotation.small_rename;eapply and_right;apply here|
 apply under;exact bb|apply under;exact (renaming _ _ Datatypes.S bn)|apply under;exact (renaming _ _ Datatypes.S bt)|apply under;exact nf|apply under;exact ss].
Defined.
Section Physical.
Variables (G:list formula) (O N:parameters) (W:K.parameters) (maps:L.parameters) (a:B.tables) (R0 Nc Rw Iw:term) (q:nat->term) (C0 D0 w h:term) (v:E.frame).
Let width:=Z.width w h.
Let m:=M.visible width h.
Let price:=ArithmeticFusedEnvironmentWidth.limit m.
Let credit:=ArithmeticFusedFuturePhysicalAssembly.credit_limit m.
Let s:=E.Setup O N W maps a R0 Nc Rw Iw q C0 D0 width m credit h.
Let P:=E.target s.
Let J:=E.interpretation s.
Let S:=E.classifier s.
Let e:=E.remaining v.
Let n:=E.depth v.
Let k:=E.arity v.
Let D:=E.context v.
Let X:=E.domain v.
Let Z0:=E.env v.
Let Q0:=ArithmeticTypingOffsetReamount.at_amount P e (E.insertion v).
Let f:=E.local s v.
Let K0:=K.source W.
Let tr:=K.transport W.
Variables (fund:derives G (Y.funded maps W width h)) (start:derives G (E.start s v)) (store:derives G (E.stored s v))
 (floor:derives G (Le (H.source_floor S) w)) (prof:derives G (Z.state K0 N w (E.passed v) n k Z0))
 (new_horizon:derives G (ArithmeticTypingOffsetSetup.conditions Q0)).
Let old:=and_left _ _ _ start.
Let spec:=and_right _ _ _ old.
Let interp:=and_left _ _ _ (and_right _ _ _ spec).
Let mp:=and_left _ _ _ interp.
Let shared:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ spec)).
Let cc:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ spec)).
Let mj:=and_left _ _ _ (and_right _ _ _ interp).
Let cm:=and_left _ _ _ (and_right _ _ _ fund).
Let mf:=and_left _ _ _ fund.
Let rc:=and_right _ _ _ (and_right _ _ _ fund).
Let mk:=K.source_conditions _ _ cm.
Let frame:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ start))).
Let prefixes:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame))).
Let replay:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ start)))))))).
Let env:=H.environment G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit fund start store prof new_horizon.
Let seed:=H.seed G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit start.
Let hs:=H.high_s G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit fund start prof.
Let hn:=H.high_n G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit fund start prof.
Let mS:derives G (conditions S):=ltac:(field start).
Let ds:derives G (Le (E.passed v) h):=ltac:(eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field start]).
Let fields:=ArithmeticFusedZeroBinderBudget.fields _ w h (E.passed v) n k Z0 w ltac:(field prof) ds (reflexive _ _).
Let wm:derives G (Le width m):=ltac:(unfold m,M.visible;ArithmeticFusedZeroSelection.pick).
Let mpay:derives G (Le m price):=ArithmeticAdditionCancellation.extend_right _ _ _.

Let raw:=V.input_at O W width m credit h (B.data W C0 D0 h).
Local Ltac to_src:=change (derives G (Le _ raw));eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];unfold V.input;ArithmeticFusedZeroSelection.pick.
Definition limit_in:derives G (Le credit (Q.src_bound P)).
Proof. change (derives G (Le credit raw));eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];unfold V.input;ArithmeticFusedZeroSelection.pick. Defined.
Definition syntax_in:derives G (Le (syntax_bound K0) (Q.src_bound P)).
Proof. eapply transitive with (t:=V.hi W m credit);[unfold V.hi;ArithmeticFusedZeroSelection.pick|].
 eapply transitive with (t:=ArithmeticTypedModelSyntax.syntax_limit (V.hi W m credit));[apply ArithmeticAdditionCancellation.extend_right|].
 change (derives G (Le (ArithmeticTypedModelSyntax.syntax_limit (V.hi W m credit)) raw));eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];unfold V.input;ArithmeticFusedZeroSelection.pick.
Defined.
Definition normal_in:derives G (Le (normal_bound K0) (Q.src_bound P)).
Proof. eapply transitive with (t:=V.hi W m credit);[unfold V.hi;ArithmeticFusedZeroSelection.pick|].
 eapply transitive with (t:=ArithmeticTypedModelSyntax.normal_limit (V.hi W m credit));[apply ArithmeticAdditionCancellation.extend_right|].
 change (derives G (Le (ArithmeticTypedModelSyntax.normal_limit (V.hi W m credit)) raw));eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];unfold V.input;ArithmeticFusedZeroSelection.pick.
Defined.
Definition outputs t u (rep:derives G (replaced K0 one n Z0 t u)) (bu:derives G (Le u price)):
 derives G (And (nlow P n u) (And (scoped P n u) (quote P n u))).
Proof. pose proof (ArithmeticHereditaryNormal.replace_normal _ K0 one n Z0 t u mk rep ltac:(field prof)) as N0.
 pose proof (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound K0) (Q.src_bound P) (syntax_bound K0) (Q.src_bound P)
 (syntax_table K0) (Q.src_original P) (normal_table K0) (Q.src_aux P) ArithmeticNormalizedProgram.Normal [n;u] normal_in syntax_in
 (original_model _ _ mk) (ArithmeticTypingOffsetSetup.source_original _ P mp) (normal_model _ _ mk) (ArithmeticTypingOffsetSetup.source_auxiliary _ P mp) N0) as low.
 assert (bn:derives G (Le n price)) by (eapply transitive;[|exact mpay];eapply transitive;[|exact wm];field fields).
 assert (sc:derives G (scoped P n u)).
 { eapply (ArithmeticPolynomialWorkerScope.from_normal _ K0 price);[exact mk|exact (ArithmeticTypingOffsetSetup.source_original _ P mp)| |exact bn|exact bu|exact N0].
   eapply transitive;[|exact limit_in];unfold credit,ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. }
 apply and_intro;[exact low|apply and_intro;[exact sc|eapply (quotation _ P price);[exact mp| |exact bn|exact bu|exact low|exact sc]]].
 eapply transitive;[|exact limit_in];unfold credit,ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick.
Defined.
End Physical.
End ArithmeticFusedFuturePhysicalNormal.
Print Assumptions ArithmeticFusedFuturePhysicalNormal.outputs.
