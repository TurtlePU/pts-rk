(** Allocate the actual four-model binder package from a recursive domain
    result. The source domain is recovered in the smaller offset model by
    raw normal recovery on its original typed scope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedModelSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticJointWorkerReserve
 ArithmeticJointWorkerStorage ArithmeticJointFrameSyntax ArithmeticSupportedLiftNumerics ArithmeticFusedTerminalEnvironment ArithmeticFusedOffsetObserver
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroBinderFrame ArithmeticFusedZeroBinderClosure
 ArithmeticFusedZeroTypedApplication ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticScopeCarrier ArithmeticAuxiliaryScope
 ArithmeticRawNormalRecovery ArithmeticRawNormalRecoverySyntax ArithmeticTreeCodes ArithmeticSupportedPrefixCapacity.
Module ArithmeticFusedZeroFrameAllocation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Definition offset_domain G O N P k C A a av (MO:derives G (conditions O)) (MN:derives G (conditions N))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (OS:derives G (Le (syntax_bound O) (ArithmeticTypingOffsetParameters.src_bound P)))
 (RS:derives G (Le (ArithmeticScopeCarrier.scope_limit (normal_bound O)) (ArithmeticTypingOffsetParameters.src_bound P)))
 (RN:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit (ArithmeticScopeCarrier.scope_limit (normal_bound O))) (ArithmeticTypingOffsetParameters.src_bound P)))
 (TA:derives G (typing O k C A (unary TSort a))) (NA:derives G (ArithmeticHereditaryNormalSyntax.normal N k A))
 (V:derives G (ArithmeticFusedZeroTypedApplication.grade O a av)):
 derives G (And (ArithmeticNormalizedFacts.fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (ArithmeticTypingOffsetParameters.src_bound P))
 ArithmeticNormalizedProgram.Typing [k;C;A;unary TSort a])
 (And (ArithmeticNormalizedFacts.fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (ArithmeticTypingOffsetParameters.src_bound P))
 ArithmeticNormalizedProgram.Normal [k;A]) (fact (ArithmeticTypingOffsetParameters.src_original P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) Natural [a;av]))).
Proof.
 pose proof (ArithmeticTypingOffsetSetup.source_original G P MP) as src.
 pose proof (ArithmeticTypingOffsetSetup.source_auxiliary G P MP) as aux.
 pose proof (ArithmeticScopeCarrier.carrier_bound G _ _ RS) as weak.
 assert (small:derives G (Le (invoke Scope [k;A]) (ArithmeticScopeCarrier.scope_limit (normal_bound O)))).
 { apply ArithmeticScopeCarrier.field_limit;[exact (ArithmeticFusedZeroBinderClosure.source_field G O _ _ _ _ 0 _ TA (reflexive _ _))|
 exact (ArithmeticFusedZeroBinderClosure.source_field G O _ _ _ _ 2 _ TA (reflexive _ _))]. }
 apply and_intro.
 - exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Typing [k;C;A;unary TSort a]
 weak OS (original_model G O MO) src (normal_model G O MO) aux TA).
 - apply and_intro.
   + eapply (ArithmeticRawNormalRecovery.recover G true _ _ _ _ _ _ _ _ (ArithmeticScopeCarrier.scope_limit (normal_bound O)) k A);
     [exact (normal_model G N MN)|exact src|exact aux|exact RN|exact NA| |exact small].
     eapply ArithmeticAuxiliaryScope.typing_scope;[exact OS|exact (original_model G O MO)|exact src|exact (normal_model _ _ MO)|exact TA|eapply transitive;eassumption].
   + exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Natural [a;av] OS (original_model G O MO) src V).
Defined.
Section CoveredAllocation.
Variables (G:list formula) (O S J:parameters) (P Q:ArithmeticTypingOffsetParameters.parameters)
 (B b h M m Cb n Db cap W Rt' Mt' Kt' At':term).
Let V:=ArithmeticJointWorkerReserve.helper_limit B b h h.
Let D:=ArithmeticJointWorkerReserve.data_limit b h.
Let Cs:=ArithmeticTypingOffsetParameters.src_bound P.
Let Ns:=ArithmeticTypingOffsetParameters.src_aux P.
Let N:=ArithmeticTypedModelSyntax.instance W Rt' Mt' Kt' At'.
Let F:=Family O S N J P Q B b h M m Cb n Db cap.
Variables (v:nat->term) (k C A X AX a av C' t T:term).
Hypothesis ready0:ready G F.
Hypothesis output_bound:normal_bound J=ArithmeticTypingOffsetParameters.out_aux_bound Q.
Hypothesis output_table:normal_table J=ArithmeticTypingOffsetParameters.out_aux Q.
Hypothesis CP:derives G (ArithmeticSupportedPrefixCapacity.capacity P h V D).
Hypothesis CQ:derives G (ArithmeticSupportedPrefixCapacity.capacity Q h V D).
Hypothesis parent:derives G (state F v k C).
Hypothesis domain:derives G (typing O k C A (unary TSort a)).
Hypothesis child:derives G (typing O (Succ k) C' t T).
Hypothesis normal:derives G (ArithmeticHereditaryNormalSyntax.normal N k A).
Hypothesis grade:derives G (ArithmeticFusedZeroTypedApplication.grade O a av).
Hypothesis output:derives G (ArithmeticFusedZeroTypedApplication.point S N J Zero k C (v 12) (v 13) (v 14) A (unary TSort a) X AX).
Hypothesis HB:derives G (Le (ArithmeticTreeCodes.numeral 5) b).
Hypothesis CB:derives G (Le Cs B).
Hypothesis CM:derives G (Le Cs M).
Hypothesis OS:derives G (Le (syntax_bound O) Cs).
Hypothesis RS:derives G (Le (ArithmeticScopeCarrier.scope_limit (normal_bound O)) Cs).
Hypothesis RN:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit (ArithmeticScopeCarrier.scope_limit (normal_bound O))) Cs).
Hypothesis room:derives G (Le (ArithmeticFusedTerminalEnvironment.seed B b h) W).
Hypothesis WP:derives G (ArithmeticNormalizedFacts.fact Ns (Succ Cs) ArithmeticNormalizedProgram.Wf [m;Cb]).
Definition allocate_covered (SQ:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) Context [n;Db])):derives G (ArithmeticJointFrameSyntax.package (ArithmeticJointWorkerStorage.reserved B b h) B b h (v 8)
 O P Q (worker v) (v 9) (v 10) Zero m Cb n Db (v 8) k C (v 12) (v 13) A X (v 14)).
Proof.
 pose proof (offset_domain G O N P k C A a av (ready0 origin_model) (ready0 terminal_model) (ready0 source_offsets) OS RS RN domain normal grade) as local.
 eapply (ArithmeticFusedZeroBinderFrame.construct_covered G (worker v) B b (v 8) h (v 9) (v 10) P Q
 O (v 11) m Cb n Db (v 8) k C (v 12) (v 13) A X (v 14) a av).
 - exact HB.
 - exact (next_depth G F v k C parent C' t T child (ready0 phase_depth)).
 - exact (numerical G F v k C parent).
 - exact (local_conditions G F v k C parent).
 - exact (ready0 source_offsets).
 - exact (ready0 target_offsets).
 - exact CP.
 - exact CQ.
 - apply reflexive.
 - eapply and_left;do 2 eapply and_right;eapply and_left;exact parent.
 - eapply and_left;do 3 eapply and_right;eapply and_left;exact parent.
 - exact CB.
 - exact WP.
 - exact (prefixes G F v k C parent).
 - eapply and_left;exact local.
 - eapply and_left;eapply and_right;exact local.
 - do 2 eapply and_right;exact local.
 - pose proof (ArithmeticFusedZeroTypedApplication.at_sort G S N J Zero k C (v 12) (v 13) (v 14) A a X AX (ready0 terminal_model) output) as TY.
   unfold typing in TY;rewrite output_bound,output_table in TY;exact TY.
 - exact (original_model G O (ready0 origin_model)).
 - exact (environment G F v k C parent).
 - exact (ready0 terminal_model).
 - exact room.
 - exact CM.
 - exact (profile G F v k C parent).
 - eapply and_left;do 3 eapply and_right;exact parent.
 - eapply and_left;exact output.
 - exact SQ.
Defined.
End CoveredAllocation.

Section Allocation.
Variables (G:list formula) (O S:parameters) (B b h M m Cb n Db cap Cs Rs Ns Ct Rt Nt:term) (p q:nat->term)
 (W Rt' Mt' Kt' At' U I:term).
Let V:=ArithmeticJointWorkerReserve.helper_limit B b h h.
Let D:=ArithmeticJointWorkerReserve.data_limit b h.
Let P:=ArithmeticSupportedLiftNumerics.selected Cs Rs Ns h V D p.
Let Q:=ArithmeticSupportedLiftNumerics.selected Ct Rt Nt h V D q.
Let N:=ArithmeticTypedModelSyntax.instance W Rt' Mt' Kt' At'.
Let J:=ArithmeticFusedOffsetObserver.observer Q U I.
Let F:=Family O S N J P Q B b h M m Cb n Db cap.
Variables (v:nat->term) (k C A X AX a av C' t T:term).
Hypothesis ready0:ready G F.
Hypothesis parent:derives G (state F v k C).
Hypothesis domain:derives G (typing O k C A (unary TSort a)).
Hypothesis child:derives G (typing O (Succ k) C' t T).
Hypothesis normal:derives G (ArithmeticHereditaryNormalSyntax.normal N k A).
Hypothesis grade:derives G (ArithmeticFusedZeroTypedApplication.grade O a av).
Hypothesis output:derives G (ArithmeticFusedZeroTypedApplication.point S N J Zero k C (v 12) (v 13) (v 14) A (unary TSort a) X AX).
Hypothesis HB:derives G (Le (ArithmeticTreeCodes.numeral 5) b).
Hypothesis CB:derives G (Le Cs B).
Hypothesis CM:derives G (Le Cs M).
Hypothesis OS:derives G (Le (syntax_bound O) Cs).
Hypothesis RS:derives G (Le (ArithmeticScopeCarrier.scope_limit (normal_bound O)) Cs).
Hypothesis RN:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit (ArithmeticScopeCarrier.scope_limit (normal_bound O))) Cs).
Hypothesis room:derives G (Le (ArithmeticFusedTerminalEnvironment.seed B b h) W).
Hypothesis WP:derives G (ArithmeticNormalizedFacts.fact Ns (Succ Cs) ArithmeticNormalizedProgram.Wf [m;Cb]).
Hypothesis WQ:derives G (ArithmeticNormalizedFacts.fact Nt (Succ Ct) ArithmeticNormalizedProgram.Wf [n;Db]).
Definition allocate_scoped (SQ:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) Context [n;Db])):derives G (ArithmeticJointFrameSyntax.package (ArithmeticJointWorkerStorage.reserved B b h) B b h (v 8)
 O P Q (worker v) (v 9) (v 10) Zero m Cb n Db (v 8) k C (v 12) (v 13) A X (v 14)).
Proof.
 eapply (allocate_covered G O S J P Q B b h M m Cb n Db cap W Rt' Mt' Kt' At'
 v k C A X AX a av C' t T ready0);
 first [eassumption|reflexivity|apply ArithmeticSupportedPrefixCapacity.selected].
Defined.
Definition allocate:derives G (ArithmeticJointFrameSyntax.package (ArithmeticJointWorkerStorage.reserved B b h) B b h (v 8)
 O P Q (worker v) (v 9) (v 10) Zero m Cb n Db (v 8) k C (v 12) (v 13) A X (v 14)).
Proof. exact (allocate_scoped (ArithmeticTypingOffsetCarrier.wf_scope G Q n Db (ready0 target_offsets) WQ)). Defined.
End Allocation.
End ArithmeticFusedZeroFrameAllocation.
Print Assumptions ArithmeticFusedZeroFrameAllocation.offset_domain.
Print Assumptions ArithmeticFusedZeroFrameAllocation.allocate.
Print Assumptions ArithmeticFusedZeroFrameAllocation.allocate_scoped.

Print Assumptions ArithmeticFusedZeroFrameAllocation.allocate_covered.
