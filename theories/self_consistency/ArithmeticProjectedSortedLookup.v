From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypingOffsetParameters ArithmeticProjectedBinderWeakening ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets
 ArithmeticOffsetOutputObserver ArithmeticProductEndpointTyping ArithmeticSelectedCodomainLeaves ArithmeticSortEndpointTyping ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticLambdaWorkerProfile
 ArithmeticParallelNormalEndpoint ArithmeticOperationLeaves ArithmeticTypingLeafValues ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticSortedLookupMap ArithmeticSortedLookupExtension ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetInsertion
 ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup ArithmeticScopeSerialization ArithmeticPolynomialWorkerScope ArithmeticTypedOffsetPrefix ArithmeticModelCarrier ArithmeticProjectedSortedHeads
 ArithmeticTypedSourceTransfer ArithmeticCallBounds.
Module ArithmeticProjectedSortedLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation srcRen:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Abbreviation dst F:=(HereditaryNormalParameters (out_bound F)(out_aux_bound F) Zero Zero (out_original F)(out_aux F) Zero Zero).
Local Abbreviation full F T A:=(HereditaryNormalParameters (out_bound F)(out_aux_bound F) Zero (ArithmeticTypedModelSyntax.entry_limit Zero)(out_original F)(out_aux F) T A).
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation width:=ArithmeticProjectedBinderBudget.depth.
Local Opaque iterate.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption|apply here].
Local Abbreviation data:=ArithmeticProjectedBinderBudget.data.
Local Abbreviation prefx:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation sub:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation map0 P F:=(ArithmeticSortedLookupMap.mapped (syntax_bound P)(syntax_table P)(out_bound F)(out_original F)).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition smaller G F v B (M:derives G (alloc F v)) (B0:derives G (Le B v)):derives G (Le B (out_bound F)).
Proof. eapply transitive;[exact B0|eapply transitive;[apply (increasing 942)|eapply and_left;exact (ArithmeticOffsetOutputObserver.space _ _ _ M)]]. Qed.
Definition initial G F v P D A (M:derives G (alloc F v)) (MP:derives G (conditions P)) (B:derives G (Le (syntax_bound P) v)):
 derives G (map0 P F (extend D A) D Zero A).
Proof. eapply ArithmeticSortedLookupMap.initial;[exact (original_model _ _ MP)|eapply ArithmeticTypingOffsetModels.target_original;eapply and_left;exact M|exact (smaller _ _ _ _ M B)]. Qed.
Definition price G F v P E U (M:derives G (alloc F v)) (B:derives G (Le (syntax_bound P) v))
 (E0:derives G (Le (extend E U)(width v))):
 derives G (Le (iterate 256 (Add (syntax_bound P)(extend E U)))(out_bound F)).
Proof.
 pose proof (sum_bound _ _ _ (width v) (transitive _ _ _ _ B (increasing _ _ _)) E0) as w.
 eapply transitive;[apply monotone;exact w|unfold width;rewrite <-!iterate_add;eapply transitive;[apply (height_monotone 605 942);lia|eapply and_left;exact (ArithmeticOffsetOutputObserver.space _ _ _ M)]].
Qed.
Definition build G F v P n D d C E A U V Z x q r y R W ns c0
 (M:derives G (alloc F v)) (MP:derives G (conditions P)) (B:derives G (Le (syntax_bound P) v)) (BE:derives G (Le (extend E U)(width v)))
 (BN:derives G (Le (Add n d)(data v)))(BU:derives G (Le U (data v))) (NU:derives G (nf (dst F)(Add n d) U))
 (PF:derives G (prefx F n D d E)) (LK:derives G (map0 P F C E d V)) (SH:derives G (ArithmeticTypingOffsetOrigin.shifted F Zero V Z))
 (TA:derives G (ty P ns C A (srt c0))) (MR:derives G (model W R (Succ W))) (Y:derives G (fact R (Succ W) Substitute [d;x;A;y])) (Q:derives G (fr q))
 (H:derives G (pre (q 0)(q 5)(Add n d) y U r)):derives G (map0 P F (extend C A)(extend E U)(Succ d) Z).
Proof.
 pose proof (and_left _ _ _ M) as mf.
 pose proof (ArithmeticTypingOffsetModels.scope_original _ _ mf) as ms;pose proof (ArithmeticTypingOffsetModels.target_original _ _ mf) as mt.
 assert (scope:derives G (Le (ArithmeticPolynomialWorkerScope.capacity (data v))(scope_bound F))) by (eapply transitive;[apply ArithmeticProjectedBinderBudget.scope_price|eapply transitive;[eapply and_left;eapply and_right;exact M|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ mf)]]).
 pose proof (ArithmeticProjectedBinderOffsets.domain_scope _ F (data v)(Add n d) U mf scope BN BU NU) as sc.
 pose proof (ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ ms mt (ArithmeticTypingOffsetInsertion.serialization_capacity _ _ mf) sc) as cu.
 assert (sh:derives G (raw (dst F) Shift [Zero;V;Z])) by (eapply ArithmeticModelCarrier.original_fact;[exact (ArithmeticTypingOffsetInsertion.raw_target _ _ mf)|exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ mf))|exact mt|exact SH]).
 eapply (ArithmeticSortedLookupExtension.extension G (syntax_bound P)(syntax_table P)(out_bound F)(out_original F) C E d V A U Z).
 - apply and_intro;[exact (original_model _ _ MP)|apply and_intro;[exact mt|apply and_intro;[exact (smaller _ _ _ _ M B)|apply and_intro;[exact LK|apply and_intro;[get PF|apply and_intro;[exact cu|apply and_intro;[exact (price _ _ _ _ _ _ M B BE)|exact sh]]]]]]].
 - intros J f c cv m nc;apply imp_intro.
   pose proof (m _ M) as ma;rewrite ArithmeticProjectedBinderBudget.allocation_ren in ma.
   pose proof (m _ MP) as mp;rewrite conditions_rename in mp.
   pose proof (m _ TA) as tt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in tt.
   pose proof (m _ MR) as mr;rewrite model_rename in mr.
   pose proof (m _ H) as path;rewrite ArithmeticLambdaWorkerProfile.prefix_rename in path.
   pose proof (m _ Y) as yy;rewrite fact_rename in yy.
   pose proof (m _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
   assert (ee:derives G (Le E (width v))) by (eapply transitive;[eapply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.first_bound|exact BE]).
   pose proof (m _ ee) as ej;pose proof (m _ BN) as nj;unfold width,data in ej,nj;cbn [rename_formula] in ej,nj;rewrite iterate_rename in ej,nj.
   assert (wf0:derives G (wf (dst F)(Add n d) E)) by (get PF).
   pose proof (m _ wf0) as wf1;unfold wf,ArithmeticNormalizedFacts.fact in wf1;rewrite fact_rename in wf1.
   assert (ac:derives J (Le c (width (rn f v)))) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Natural [c;cv] 0 nc)|eapply transitive;[exact (m _ B)|apply increasing]]).
   match goal with |- derives (?K::?L) _ => let E:=constr:(here L K) in
   assert (typed0:derives (K::L) (ty (srcRen f P)(rn f ns)(rn f C)(srt c)(srt (rn f c0)))) by (eapply ArithmeticFactTransport.transport;[|apply under;exact tt];fields);
   assert (raw0:derives (K::L) (fact (rn f R)(Succ(rn f W)) Substitute [rn f d;rn f x;srt c;rn f y])) by (eapply ArithmeticFactTransport.transport;[|apply under;exact yy];fields) end.
   eapply and_left;eapply (ArithmeticProjectedSortedHeads.universe _ (ren f F)(rn f v)(srcRen f P)(rn f (Add n d))(rn f E)(rn f ns)(rn f C) c (rn f c0)(rn f d)(rn f x)(rn f y)(rn f U)(ArithmeticParallelPassObservation.ren f q)(rn f r)(rn f R)(rn f W));
   [apply under;exact ma|apply under;exact mp|apply under;eapply transitive;[exact nj|apply height_monotone;lia]|apply under;exact ej|apply under;exact ac|apply under;exact wf1|exact typed0|apply under;exact mr|exact raw0|apply under;exact qq|apply under;exact path].
Qed.
End ArithmeticProjectedSortedLookup.
Print Assumptions ArithmeticProjectedSortedLookup.build.
