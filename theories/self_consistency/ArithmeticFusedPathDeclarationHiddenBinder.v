(** Extend the sorted declaration map through a hidden product binder.
    Its original lookup stays in the source checker, while the actual
    domain observation and lifted replacement can come from a separate
    compact checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
 ArithmeticFusedSymbolicOffsetMove ArithmeticFusedSymbolicOffsetMap ArithmeticSortedLookupExtension ArithmeticProjectedSortedLookup ArithmeticScopeSerialization
 ArithmeticTypingOffsetInsertion ArithmeticOffsetSubstitutionCarrier ArithmeticModelCarrier ArithmeticFusedSymbolicReachedSort ArithmeticFusedPathDeclarationHead
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationVariableRank ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationAllocation ArithmeticTypingContext
 ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicTargetWindow ArithmeticCallBounds StructuralCodes
 ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetSetup ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth ArithmeticCapturedBinderRows ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticParallelPassObservation ArithmeticTypedSourcePackets
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticTypedOffsetPrefix ArithmeticPolynomialWorkerScope ArithmeticSortedLookupMap ArithmeticTypingOffsetOrigin ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingLocalConstructors ArithmeticTypedSourceLeafPackets ArithmeticSourceSubstitutionReadbackPrice ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticTypedSourceTransfer ArithmeticSuccessorDeductions.
Module ArithmeticFusedPathDeclarationHiddenBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort). Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation data:=ArithmeticProjectedBinderBudget.data. Local Abbreviation width:=ArithmeticProjectedBinderBudget.depth.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation. Local Abbreviation src:=ArithmeticProjectedBinderOffsets.origin.
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation ev:=ArithmeticFusedSymbolicOffsetEvidence.evidence. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Abbreviation map0:=ArithmeticFusedSymbolicOffsetRoot.map0.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation val:=ArithmeticProjectedBinderOffsets.value.
Definition map_step G Q P F v n0 D0 x A k E u V C a b raw h n V1 (mf:derives G (alloc F v))(mq:derives G (conditions Q))
 (small:derives G (Le (syntax_bound Q)v))(space:derives G (Le (xt E b)(width v)))(nn:derives G (Le n (data v)))(bb:derives G (Le b(data v)))
 (normal:derives G (nf (dst F) n b))(old:derives G (val F n0 D0 x A k E u V))(mapped:derives G (map0 Q F C E k V))
 (shift:derives G (ArithmeticTypingOffsetOrigin.shifted F Zero V V1))(mp:derives G(conditions P))(op:derives G (row P n k u a raw h b)):
 derives G (map0 Q F (xt C a)(xt E b)(Succ k)V1).
Proof.
 pose (m:=and_left _ _ _ mf). pose (ms:=ArithmeticTypingOffsetModels.scope_original _ _ m). pose (mt:=ArithmeticTypingOffsetModels.target_original _ _ m).
 assert (scope:derives G (Le (ArithmeticPolynomialWorkerScope.capacity (data v))(O.scope_bound F))) by
 (eapply transitive;[apply ArithmeticProjectedBinderBudget.scope_price|eapply transitive;[exact (and_left _ _ _ (and_right _ _ _ mf))|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ m)]]).
 pose (sc:=ArithmeticProjectedBinderOffsets.domain_scope G F (data v) n b m scope nn bb normal).
 pose (code:=ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ ms mt (ArithmeticTypingOffsetInsertion.serialization_capacity _ _ m)sc).
 assert (sh:derives G (fact (O.out_original F)(Succ(O.out_bound F)) Shift [Zero;V;V1])) by
 (eapply ArithmeticModelCarrier.original_fact;[exact (ArithmeticTypingOffsetInsertion.raw_target _ _ m)|exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m))|exact mt|exact shift]).
 eapply (ArithmeticSortedLookupExtension.extension G (syntax_bound Q)(syntax_table Q)(O.out_bound F)(O.out_original F) C E k V a b V1).
 - apply and_intro;[exact (original_model _ _ mq)|apply and_intro;[exact mt|apply and_intro;[exact (ArithmeticProjectedSortedLookup.smaller _ _ _ _ mf small)|apply and_intro;[exact mapped|apply and_intro;[|apply and_intro;[exact code|apply and_intro;[exact (ArithmeticProjectedSortedLookup.price _ _ _ _ _ _ mf small space)|exact sh]]]]]]].
   exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ old))).
 - intros J f c cv move num;apply imp_intro.
   pose proof (move _ mp) as mm;rewrite conditions_rename in mm.
   pose proof (move _ op) as rr;rewrite ArithmeticCapturedBinderRows.row_ren in rr.
   apply symmetry;eapply ArithmeticFusedSymbolicReachedSort.fixed;[apply under;exact mm|apply under;exact rr|apply here].
Qed.
Definition point G Q P F v (r:nat->term) n k C E u V a b raw h y c cv
 (mq:derives G (conditions Q))(mp:derives G(conditions P))(mf:derives G (alloc F v))(small:derives G (Le (syntax_bound Q)v))(ps:derives G(Le(syntax_bound P)v))
 (source:derives G (src F (r 0)(r 1)(r 2)(r 3)(r 7)(r 8)))
 (age:derives G (depth (r 0) k n))(k0:derives G (Le (Succ k)(width v)))(e0:derives G (Le (xt E b)(width v)))
 (n0:derives G (Le n(data v)))(b0:derives G (Le b(data v)))(prev:derives G (pt Q F r n k C E u V))
 (op:derives G (row P n k u a raw h b))(sh:derives G (fact(syntax_table P)(Succ(syntax_bound P))Shift [Zero;u;y]))
 (dom:derives G (typed (dst F)n E b (srt c)))(numeric:derives G (num (dst F)c cv)):
 derives G (ev Q F r (Succ n)(Succ k)(xt C a)(xt E b)y).
Proof.
 pose (opposite:=symmetry _ _ _ age).
 assert (typed0:derives G (typed (dst F)(Add(r 0)k)E b(srt c))) by (apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ dom)| |exact (and_right _ _ _ dom)];eqs).
 pose (paid:=ArithmeticFusedSymbolicOffsetMove.local G F v P (r 0) k E b c cv mf ps k0 e0 (left_equality _ _ _ _ opposite n0)b0 typed0 numeric).
 eapply (ArithmeticProjectedBinderOffsets.advance G F (r 0)(r 1)(r 2)(r 3)k E u V(r 7)(r 8)(syntax_bound P)(syntax_table P)(data v)b c cv y);
 [exact (and_left _ _ _ mf)|exact source|exact (and_left _ _ _ prev)|exact paid|exact (original_model _ _ mp)|exact sh|].
 intros J f V1 move ss vv jj;rewrite ArithmeticFusedSymbolicOffsetEvidence.ev_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof (move _ mf) as a0;rewrite ArithmeticProjectedBinderBudget.allocation_ren in a0.
 pose proof (move _ mq) as mm;rewrite conditions_rename in mm. pose proof (move _ prev) as pp;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in pp.
 pose proof (move _ op) as rr;rewrite ArithmeticCapturedBinderRows.row_ren in rr.
 pose proof (move _ dom) as dn;rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename in dn.
 pose proof (move _ e0) as eb;pose proof (move _ n0) as nb;pose proof (move _ b0) as bb;unfold width,data in eb,nb,bb;cbn [rename_formula] in eb,nb,bb;
 rewrite !ArithmeticTermTowerBounds.iterate_rename in eb,nb,bb;rewrite ArithmeticBinaryConstructors.binary_rename in eb.
 pose (next:=map_step J (rename_parameters f Q)(rename_parameters f P)(O.rename_parameters f F)(rn f v)(rn f(r 0))(rn f(r 1))(rn f(r 2))(rn f(r 3))
 (rn f k)(rn f E)(rn f u)(rn f V)(rn f C)(rn f a)(rn f b)(rn f raw)(rn f h)(rn f n)V1 a0 mm (move _ small)eb nb bb (and_right _ _ _ dn)(and_left _ _ _ pp)(and_left _ _ _ (and_right _ _ _ pp))ss ltac:(pose proof(move _ mp)as hh;rewrite conditions_rename in hh;exact hh)rr).
 assert (eqn:derives J (Eq (Add(rn f(r 0))(Succ(rn f k)))(Succ(rn f n)))) by (eapply transitivity;[apply arithmetic,addition_successor|apply successor;exact (move _ age)]).
 eapply (ArithmeticFusedSymbolicOffsetEvidence.pack _ _ _ _ _ _ _ _ _ V1);apply and_intro;[exact vv|apply and_intro;[exact next|]].
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ jj))| |exact (and_right _ _ _ (and_left _ _ _ jj))];eqs.
Qed.
End ArithmeticFusedPathDeclarationHiddenBinder.
Print Assumptions ArithmeticFusedPathDeclarationHiddenBinder.point.
