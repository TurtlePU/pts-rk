(** Reconstruct the destination lookup at the newest binder using only
    the parent's recorded annotation and the child's actual classifier.
    Thus fresh variables can have any classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicFreshClassifier ArithmeticFusedSymbolicLambdaReturn
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicVariableDepth ArithmeticCapturedBinderRows ArithmeticSelectedDeclarationTransport ArithmeticTypedSourceTransfer
 ArithmeticTermTowerBounds ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticFixedOriginOperations ArithmeticLookupConstructors ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticPolynomialWorkerScope ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedSymbolicFreshLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation line:=ArithmeticFusedSymbolicOffsetSite.fields. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site. Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rad:=ArithmeticFusedSymbolicTargetWindow.radius. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation get Q C k T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;T]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let hh:=constr:(and_right _ _ _ h) in field hh].
Definition source_model G Q F T A budget r (ready:derives G(cfg Q F T A budget r)):derives G(inc Q (src F)).
Proof.
 pose (alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))). pose (m:=and_left _ _ _ alloc).
 pose (bs:=and_left _ _ _ (and_right _ _ _ alloc)).
 apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;field ready|apply and_intro].
 - apply and_intro;[exact (ArithmeticTypingOffsetSetup.source_original _ _ m)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ m)].
 - apply and_intro;eapply transitive;[|exact bs| |exact bs];eapply transitive;[field ready|apply ArithmeticTermTowerBounds.increasing|field ready|apply ArithmeticTermTowerBounds.increasing].
Qed.
Definition row_up G Q Z n j u t x h a (i:derives G(inc Q Z))(op:derives G(row Q n j u t x h a)):derives G(row Z n j u t x h a).
Proof. apply and_intro;[exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute _ i (and_left _ _ _ op))|
 exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ i (and_right _ _ _ op))]. Defined.
Definition lookup_price G D i V B (db:derives G(Le D B))(iv:derives G(Le i B))(vb:derives G(Le V B)):derives G(Le (invoke Lookup [D;i;V])(it 256 B)).
Proof.
 pose (p:=fun j:nat=>match j with 0=>D|1=>i|_=>V end).
 assert (all:forall j,derives G(Le(p j)B)) by (intros [|[|z]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (invoke Lookup [Var 0;Var 1;Var 2]) G p B all) as h;rewrite ArithmeticCallSyntax.invoke_subst in h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Definition lookup G Q F T A budget r n j C D u a b x h y V0 g T0 rx sc V
 (ready:derives G(cfg Q F T A budget r))(incl:derives G(inc Q(target F T A)))(pay:derives G(price Q(target F T A)))
 (age:derives G(ArithmeticFusedSymbolicVariableDepth.depth(r 0)j n))(prior:derives G(pt Q F r n j C D u V0))
 (step:derives G(line Q n j C D u a b x h y))(decl:derives G(ty Q(Succ n)C a g))
 (lk:derives G(get Q(xt C a)Zero T0))(cls:derives G(row Q(Succ n)(Succ j)y T0 rx sc V)):
 derives G(get(target F T A)(xt D b)Zero V).
Proof.
 pose (allocation:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))). pose (m:=and_left _ _ _ allocation).
 pose (i:=source_model _ _ _ _ _ _ _ ready). pose (ss:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ step)))).
 pose (nn:=and_left _ _ _ step). pose (cv:=and_left _ _ _ (and_right _ _ _ step)). pose (nb:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose (ub:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Shift [Zero;u;y]1 ss)).
 pose (sb:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose (bs:=and_left _ _ _ (and_right _ _ _ allocation)). pose (da:=ArithmeticTermTowerBounds.increasing 307 G budget).
 assert (cap:derives G(Le (ArithmeticPolynomialWorkerScope.capacity (ArithmeticProjectedBinderBudget.data budget))(O.scope_bound F))) by
 (eapply transitive;[apply ArithmeticProjectedBinderBudget.scope_price|eapply transitive;[exact bs|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ m)]]).
 pose (operand:=and_right _ _ _ (and_right _ _ _ prior)).
 pose (us:=ArithmeticProjectedBinderOffsets.domain_scope G F (ArithmeticProjectedBinderBudget.data budget)n u m cap
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ nn)(transitive _ _ _ _ nb da))(transitive _ _ _ _ ub(transitive _ _ _ _ sb da))
 (and_right _ _ _ operand)).
 assert (one:derives G(Le(Succ Zero)(O.amount F))).
 { eapply transitive;[eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact nn]|eapply transitive;[exact nb|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ allocation)))]]]. }
 pose (op:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ step)))).
 pose (sh:=ArithmeticFusedSymbolicFreshClassifier.fresh G F n j u a x h b y C T0 rx sc V m one
 (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age)(ArithmeticTypingOffsetModels.scope_input_fact _ _ _ _ m us)
 (ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ m (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ i decl))
 (row_up _ _ _ _ _ _ _ _ _ _ i op)(ArithmeticTypedSourceTransfer.numeric _ _ _ Shift _ i ss)
 (ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup _ i lk)(row_up _ _ _ _ _ _ _ _ _ _ incl cls)).
 eapply ArithmeticLookupConstructors.zero;[exact (ArithmeticTypingOffsetModels.target_original _ _ m)|
 exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ prior))))|exact sh|].
 eapply transitive;[eapply lookup_price;[eapply ArithmeticFusedSymbolicTargetWindow.bound;[field step|exact cv]|apply zero|]|exact (and_left _ _ _ pay)].
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)[Succ n;rx;sc;V]3(and_right _ _ _ cls))|apply ArithmeticTermTowerBounds.increasing].
Qed.
End ArithmeticFusedSymbolicFreshLookup.
Print Assumptions ArithmeticFusedSymbolicFreshLookup.lookup.
