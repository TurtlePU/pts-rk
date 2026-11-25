(** The original retained-binder scene pays the whole arbitrary-classifier
    lookup-map extension. Its annotation is read in the recorded source
    checker; its target context is the one in the offset invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticFusedSymbolicFreshLookup ArithmeticFusedSymbolicDeclarationExtension ArithmeticFusedSymbolicDeclarationMap ArithmeticFusedSymbolicDeclarationOrigin ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetInsertion ArithmeticCapturedBinderRows ArithmeticFixedOriginOperations ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderBudget
 ArithmeticPolynomialWorkerScope ArithmeticScopeSerialization ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticSelectedDeclarationTransport ArithmeticFusedSymbolicOffsetRoot.
Module ArithmeticFusedSymbolicDeclarationSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation line:=ArithmeticFusedSymbolicOffsetSite.fields. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation mapped:=ArithmeticFusedSymbolicDeclarationMap.mapped. Local Abbreviation frame:=ArithmeticFusedSymbolicDeclarationExtension.frame.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let hh:=constr:(and_right _ _ _ h) in field hh].
Definition extension G Q F T A budget r n j C D u a b x h y V g (ready:derives G(cfg Q F T A budget r))(age:derives G(dep(r 0)j n))
 (prior:derives G(pt Q F r n j C D u V))(step:derives G(line Q n j C D u a b x h y))
 (decl:derives G(ty Q(Succ n)C a g))(old:derives G(mapped Q F n j u C D)):derives G(mapped Q F(Succ n)(Succ j)y(xt C a)(xt D b)).
Proof.
 pose(allocation:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))). pose(m:=and_left _ _ _ allocation).
 pose(i:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ ready).
 pose(ss:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ step)))). pose(nn:=and_left _ _ _ step).
 pose(cv:=and_left _ _ _ (and_right _ _ _ step)). pose(nb:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(ub:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Shift [Zero;u;y]1 ss)).
 pose(sb:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(bs:=and_left _ _ _ (and_right _ _ _ allocation)). pose(da:=ArithmeticTermTowerBounds.increasing 307 G budget).
 assert (cap:derives G(Le (ArithmeticPolynomialWorkerScope.capacity (ArithmeticProjectedBinderBudget.data budget))(O.scope_bound F))) by
 (eapply transitive;[apply ArithmeticProjectedBinderBudget.scope_price|eapply transitive;[exact bs|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ m)]]).
 pose(operand:=and_right _ _ _ (and_right _ _ _ prior)).
 pose(us:=ArithmeticProjectedBinderOffsets.domain_scope G F (ArithmeticProjectedBinderBudget.data budget)n u m cap
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ nn)(transitive _ _ _ _ nb da))(transitive _ _ _ _ ub(transitive _ _ _ _ sb da))(and_right _ _ _ operand)).
 pose(op:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ step)))).
 pose(op1:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ i op).
 pose(de:=ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ m (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ i decl)).
 pose(bsc:=ArithmeticTypingOffsetCarrier.readback_scope G true F n x h b m (and_right _ _ _ op1)).
 pose(cb:=ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ (ArithmeticTypingOffsetModels.scope_original _ _ m)(ArithmeticTypingOffsetModels.target_original _ _ m)
 (ArithmeticTypingOffsetInsertion.serialization_capacity _ _ m)bsc).
 pose (p:=fun l:nat=>match l with 0=>n|1=>j|2=>u|3=>a|4=>x|5=>h|_=>b end).
 eapply (ArithmeticFusedSymbolicDeclarationExtension.extension G Q F p C D y).
 apply and_intro;[exact m|apply and_intro;[exact i|apply and_intro]].
 - apply and_intro;[exact (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age)|apply and_intro;[exact (ArithmeticTypingOffsetModels.scope_input_fact _ _ _ _ m us)|apply and_intro;[exact de|exact op1]]].
 - apply and_intro;[eapply transitive;[exact nn|eapply transitive;[exact nb|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ allocation)))]]]|apply and_intro].
   + eapply transitive;[eapply ArithmeticFusedSymbolicTargetWindow.bound;[field step|exact cv]|].
     eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact nb|eapply transitive;[|exact (ArithmeticTypingOffsetModels.source_context_bound _ _ m)]].
     exact (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 128 390 ltac:(lia) G budget)bs).
   + apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ prior))))|apply and_intro;[exact cb|apply and_intro]].
     * exact (ArithmeticFusedSymbolicDeclarationExtension.raw_shift _ _ _ _ _ m i ss).
     * exact old.
Qed.
End ArithmeticFusedSymbolicDeclarationSite.
Print Assumptions ArithmeticFusedSymbolicDeclarationSite.extension.
