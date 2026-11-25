(** Open the binder in the two original typed-prefix frames. The computed
    declaration supplies both the compact hereditary call and its normalized
    classifier at the destination. Prefix depth advances at its original
    anchor, so the declaration does not restart either prefix clock. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticClauseFormula ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticSupportedLiftNumerics ArithmeticJointWorkerReserve ArithmeticJointWorkerStorage ArithmeticJointWorkerState ArithmeticSupportedEnvironmentSyntax ArithmeticJointBinderFrame
 ArithmeticJointFrameSyntax ArithmeticFusedBinderAssembly ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureZeroImage ArithmeticFusedFutureComputedEntry.
Module ArithmeticFusedFutureAnchoredBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module J:=ArithmeticJointFrameSyntax.ArithmeticJointFrameSyntax.
Module Y:=ArithmeticFusedFutureZeroImage.ArithmeticFusedFutureZeroImage.
Local Abbreviation one:=(Succ Zero).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Section Advance.
Variables (G:list formula) (W0:W.parameters) (maps:ArithmeticOffsetEnvironmentSetup.parameters) (O H S:parameters)
 (B b i h L bound Cs Rs Ns Ct Rt Nt:term) (p q:nat->term).
Let raw:=ArithmeticJointWorkerReserve.helper_limit B b h h.
Let data:=ArithmeticJointWorkerReserve.data_limit b h.
Let P0:=ArithmeticSupportedLiftNumerics.selected Cs Rs Ns h raw data p.
Let Q:=ArithmeticSupportedLiftNumerics.selected Ct Rt Nt h raw data q.
Let K:=W.source W0.
Variables (lo origin_arity origin_domain origin_depth origin_ctx d k C n D E A a av T V m:term).
Let f:=F.Parameters W0 maps Q O H m lo k C n D E.
Let srcfact op xs:=ArithmeticCheckerFacts.fact Rs (Succ Cs) op xs.
Let srcnorm op xs:=ArithmeticNormalizedFacts.fact Ns (Succ Cs) op xs.
Let dstnorm op xs:=ArithmeticNormalizedFacts.fact Nt (Succ Ct) op xs.
Variable model:derives G (W.conditions W0).
Variable source_prefix:derives G (ArithmeticTypingOffsetSetup.conditions P0).
Variable shared:derives G (Y.shared Q H).
Variable frame:derives G (J.frame P0 Q K B b h i L bound origin_arity origin_domain origin_depth origin_ctx d k C n D).
Variable env:derives G (ArithmeticSupportedEnvironmentSyntax.environment S P0 Q K lo one origin_arity origin_domain origin_depth origin_ctx d k C n D E).
Variable input:derives G (ArithmeticFusedFutureComputedEntry.joined f A (unary TSort a) T V).
Definition output_typing:derives G (ArithmeticNormalizedFacts.fact (P.out_aux Q) (Succ (P.out_aux_bound Q)) ArithmeticNormalizedProgram.Typing [n;D;T;unary TSort a]).
Proof.
 assert (MC:derives G (conditions H)) by (field shared).
 assert (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q)) by (field shared).
 pose proof (ArithmeticFusedBinderAssembly.at_sort G O H one k C n D E A a T V MC ltac:(field input)) as typed.
 eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound H) (P.out_aux_bound Q) (syntax_bound H) (P.out_bound Q)
 (syntax_table H) (P.out_original Q) (normal_table H) (P.out_aux Q) ArithmeticNormalizedProgram.Typing [n;D;T;unary TSort a]);
 [field shared|field shared|exact (original_model _ _ MC)|exact (ArithmeticTypingOffsetModels.target_original _ _ MQ)|
 exact (normal_model _ _ MC)|exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ MQ)|exact typed].
Defined.
Definition advance (floor:derives G (Le (ArithmeticTreeCodes.numeral 5) b)) (next:derives G (Le (Succ i) h)) (base:derives G (Le Cs B))
 (wf_source:derives G (srcnorm ArithmeticNormalizedProgram.Wf [origin_arity;origin_domain])) (wf_target:derives G (dstnorm ArithmeticNormalizedProgram.Wf [origin_depth;origin_ctx]))
 (ty:derives G (srcnorm ArithmeticNormalizedProgram.Typing [k;C;A;unary TSort a])) (nf:derives G (srcnorm ArithmeticNormalizedProgram.Normal [k;A]))
 (grade:derives G (srcfact Natural [a;av])) (MS:derives G (conditions S)):
 derives G (J.package (ArithmeticJointWorkerStorage.reserved B b h) B b h i S P0 Q K L bound one origin_arity origin_domain origin_depth origin_ctx d k C n D A T E).
Proof.
 eapply (ArithmeticJointBinderFrame.construct G K B b i h L bound Cs Rs Ns Ct Rt Nt p q S lo one origin_arity origin_domain origin_depth origin_ctx d k C n D A T E a av);
 [exact floor|exact next|field frame|exact (W.source_conditions _ _ model)|exact source_prefix|field shared|field frame|field frame|field frame|exact base|
 exact wf_source|exact wf_target|field frame|exact ty|exact nf|exact grade|exact output_typing|field (and_left _ _ _ (and_right _ _ _ input))|exact (original_model _ _ MS)|exact env].
Defined.
End Advance.
End ArithmeticFusedFutureAnchoredBinder.
Print Assumptions ArithmeticFusedFutureAnchoredBinder.advance.
