(** A rank-zero binder step reconstructs the actual local worker computation
    from the fixed terminal observer. Only sorted declaration typing and the
    computed domain in that observer belong to the structural premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetCarrier
 ArithmeticSupportedEnvironmentSyntax ArithmeticJointWorkerReserve ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftReserve
 ArithmeticSupportedLiftNumericConstruction ArithmeticJointWorkerState ArithmeticJointWorkerStorage ArithmeticSupportedLiftUniformResult
 ArithmeticBinderPrefixes ArithmeticBinderPrefixesConstruction ArithmeticJointBinderStep ArithmeticJointFrameSyntax ArithmeticJointBinderAdvance.
From PTSrk.SelfConsistency Require Import ArithmeticJointBinderFrame ArithmeticFusedTerminalEnvironment
 ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroReentry ArithmeticAuxiliaryScope ArithmeticDiscreteOrder
 ArithmeticTypedDestinationCarriers ArithmeticHereditaryProgram ArithmeticHereditaryNormalSyntax
 ArithmeticRawReplacementTotalModelSyntax ArithmeticRawReplacementTotalSetup ArithmeticUniformRawReplacement
 ArithmeticScopeCarrier ArithmeticScopeModelRecovery ArithmeticTypedModelSyntax ArithmeticSupportedPrefixCapacity.
Module ArithmeticFusedZeroBinderFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition scope_room G K W (H:derives G (Le (ArithmeticFusedZeroReentry.size K) W)):
 derives G (Le (ArithmeticScopeCarrier.scope_limit (ArithmeticUniformRawReplacement.data_limit K)) W).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[|exact H].
 exact (ArithmeticRawReplacementTotalSetup.source_cover G
   (ArithmeticRawReplacementTotalModelSyntax.instance (ArithmeticUniformRawReplacement.dummy K) Zero Zero Zero)).
Defined.
Section CoveredStep.
Context (G:list formula) (N:ArithmeticHereditaryNormalSetup.parameters) (B b i h L C:term) (P Q:ArithmeticTypingOffsetParameters.parameters).
Let V:=ArithmeticJointWorkerReserve.helper_limit B b h h.
Let D:=ArithmeticJointWorkerReserve.data_limit b h.
Let Cs:=ArithmeticTypingOffsetParameters.src_bound P.
Let Rs:=ArithmeticTypingOffsetParameters.src_original P.
Let Ns:=ArithmeticTypingOffsetParameters.src_aux P.
Let Ct:=ArithmeticTypingOffsetParameters.src_bound Q.
Let Nt:=ArithmeticTypingOffsetParameters.src_aux Q.
Context (S:ArithmeticHereditaryNormalSetup.parameters) (Lo m Cb n Db d k E l F A T Z a av:term)
 (HB:derives G (Le (numeral 5) b)) (HI:derives G (Le (Succ i) h))
 (HC:derives G (ArithmeticJointWorkerState.state N B b h i L C))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity P h V D))
 (CQ:derives G (ArithmeticSupportedPrefixCapacity.capacity Q h V D))
 (DI:derives G (Le d i)) (EC:derives G (Le E C)) (FC:derives G (Le F C))
 (CB:derives G (Le Cs B))
 (WP:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [m;Cb]))
 (WQ:derives G (fact Nt (Succ Ct) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db]))
 (HP:derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db d k E l F))
 (TA:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;E;A;unary TSort a]))
 (NA:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [k;A]))
 (NV:derives G (fact Rs (Succ Cs) Natural [a;av]))
 (TT:derives G (fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [l;F;T;unary TSort a]))
 (M W Rt' Mt' Kt' At':term)
 (MS:derives G (model (ArithmeticHereditaryNormalSetup.syntax_bound S)
 (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.environment S P Q N Lo Zero m Cb n Db d k E l F Z)).
Let J:=ArithmeticTypedModelSyntax.instance W Rt' Mt' Kt' At'.
Let K:=ArithmeticFusedZeroBinderBudget.data M h.
Context (MJ:derives G (ArithmeticHereditaryNormalSetup.conditions J))
 (cover:derives G (Le (ArithmeticFusedTerminalEnvironment.seed B b h) W))
 (entry:derives G (Le Cs M))
 (profile:derives G (ArithmeticFusedZeroBinderBudget.profile M d l k Z))
 (reserve:derives G (ArithmeticFusedZeroReentry.reserve N K))
 (domain:derives G (ArithmeticTypedEnvironmentSyntax.replaced J Zero l Z A T)).
Definition construct_covered (SQ:derives G (fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) Context [n;Db])) : derives G (ArithmeticJointFrameSyntax.package
 (ArithmeticJointWorkerStorage.reserved B b h) B b h i S P Q N L C Zero m Cb n Db d k E l F A T Z).
Proof.
 pose proof (ArithmeticFusedTerminalEnvironment.state_covers G N B b h i L C W Rt' Mt' Kt' At' HC cover) as covers.
 assert (depth:derives G (Le d h)) by (eapply transitive;[exact DI|apply forget_successor;exact HI]).
 assert (source:derives G (Le Cs K)) by (do 3 eapply and_right;
   exact (ArithmeticFusedZeroBinderBudget.fields G M h d l k Z Cs profile depth entry)).
 assert (KJ:derives G (Le (ArithmeticFusedZeroReentry.size K) (ArithmeticHereditaryNormalSetup.syntax_bound J))) by
 (eapply transitive;[eapply and_left;exact reserve|eapply and_left;exact covers]).
 pose proof (scope_room G K _ KJ) as room.
 assert (CS:derives G (Le Cs (ArithmeticUniformRawReplacement.data_limit K))) by
 (eapply transitive;[exact source|apply ArithmeticUniformRawReplacement.data_cover]).
 assert (BA:derives G (Le A Cs)) by (apply ArithmeticDiscreteOrder.reflects;
   exact (field_bound G Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [k;A] 1 NA)).
 assert (BK:derives G (Le k Cs)) by (apply ArithmeticDiscreteOrder.reflects;
   exact (field_bound G Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [k;A] 0 NA)).
 assert (scope:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table J)
   (Succ (ArithmeticHereditaryNormalSetup.syntax_bound J)) Scope [k;A])).
 { eapply (ArithmeticAuxiliaryScope.normal_scope G true Cs Cs _ Rs Ns).
   - eapply transitive;[exact CS|eapply ArithmeticScopeCarrier.carrier_bound;exact room].
   - exact (ArithmeticTypingOffsetSetup.source_original G P MP).
   - exact (ArithmeticHereditaryNormalSetup.original_model G J MJ).
   - exact (ArithmeticTypingOffsetSetup.source_auxiliary G P MP).
   - exact NA.
   - eapply ArithmeticScopeCarrier.head_bound;[exact room|eapply transitive;[exact BK|exact CS]|eapply transitive;[exact BA|exact CS]]. }
 eapply (ArithmeticJointBinderFrame.construct_covered_for false G N B b i h L C P Q
 S Lo Zero m Cb n Db d k E l F A T Z a av HB HI HC MN MP MQ CP CQ DI EC FC CB WP HP TA NA NV TT);[|exact MS|exact HE|exact SQ].
 eapply (ArithmeticFusedZeroBinderBudget.domain G J N M h d l k Z A T);
 [exact MJ|exact MN|exact covers|exact profile|exact depth|eapply transitive;[exact BA|exact entry]|exact reserve| | |exact scope|exact domain].
 - eapply (ArithmeticTypedDestinationCarriers.worker G N J ArithmeticHereditaryProgram.EnvScope [l;k;Z]);
   [exact MN|exact MJ|eapply and_left;exact covers|eapply and_left;eapply and_right;exact covers|eapply and_left;exact HE].
 - eapply (ArithmeticTypedDestinationCarriers.normal_environment G N J l Z);
   [exact MN|exact MJ|eapply and_left;exact covers|eapply and_left;do 2 eapply and_right;exact covers|
    do 3 eapply and_right;exact covers|eapply and_left;eapply and_right;exact HE].
Defined.
End CoveredStep.

Section ReservedStep.
Context (G:list formula) (N:ArithmeticHereditaryNormalSetup.parameters) (B b i h L C Cs Rs Ns Ct Rt Nt:term)
 (p q:nat->term).
Let V:=ArithmeticJointWorkerReserve.helper_limit B b h h.
Let D:=ArithmeticJointWorkerReserve.data_limit b h.
Let P:=ArithmeticSupportedLiftNumerics.selected Cs Rs Ns h V D p.
Let Q:=ArithmeticSupportedLiftNumerics.selected Ct Rt Nt h V D q.
Context (S:ArithmeticHereditaryNormalSetup.parameters) (Lo m Cb n Db d k E l F A T Z a av:term)
 (HB:derives G (Le (numeral 5) b)) (HI:derives G (Le (Succ i) h))
 (HC:derives G (ArithmeticJointWorkerState.state N B b h i L C))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (DI:derives G (Le d i)) (EC:derives G (Le E C)) (FC:derives G (Le F C))
 (CB:derives G (Le Cs B))
 (WP:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [m;Cb]))
 (WQ:derives G (fact Nt (Succ Ct) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db]))
 (HP:derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db d k E l F))
 (TA:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;E;A;unary TSort a]))
 (NA:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [k;A]))
 (NV:derives G (fact Rs (Succ Cs) Natural [a;av]))
 (TT:derives G (fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [l;F;T;unary TSort a]))
 (M W Rt' Mt' Kt' At':term)
 (MS:derives G (model (ArithmeticHereditaryNormalSetup.syntax_bound S)
 (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.environment S P Q N Lo Zero m Cb n Db d k E l F Z)).
Let J:=ArithmeticTypedModelSyntax.instance W Rt' Mt' Kt' At'.
Let K:=ArithmeticFusedZeroBinderBudget.data M h.
Context (MJ:derives G (ArithmeticHereditaryNormalSetup.conditions J))
 (cover:derives G (Le (ArithmeticFusedTerminalEnvironment.seed B b h) W))
 (entry:derives G (Le Cs M))
 (profile:derives G (ArithmeticFusedZeroBinderBudget.profile M d l k Z))
 (reserve:derives G (ArithmeticFusedZeroReentry.reserve N K))
 (domain:derives G (ArithmeticTypedEnvironmentSyntax.replaced J Zero l Z A T)).
Definition construct_scoped (SQ:derives G (fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) Context [n;Db])) : derives G (ArithmeticJointFrameSyntax.package
 (ArithmeticJointWorkerStorage.reserved B b h) B b h i S P Q N L C Zero m Cb n Db d k E l F A T Z).
Proof.
 eapply (construct_covered G N B b i h L C P Q S Lo m Cb n Db d k E l F A T Z a av HB HI HC MN MP MQ);
 first [eassumption|apply ArithmeticSupportedPrefixCapacity.selected].
Defined.
Definition construct : derives G (ArithmeticJointFrameSyntax.package
 (ArithmeticJointWorkerStorage.reserved B b h) B b h i S P Q N L C Zero m Cb n Db d k E l F A T Z).
Proof. exact (construct_scoped (ArithmeticTypingOffsetCarrier.wf_scope G Q n Db MQ WQ)). Defined.
End ReservedStep.
End ArithmeticFusedZeroBinderFrame.
Print Assumptions ArithmeticFusedZeroBinderFrame.construct.
Print Assumptions ArithmeticFusedZeroBinderFrame.construct_scoped.

Print Assumptions ArithmeticFusedZeroBinderFrame.construct_covered.
