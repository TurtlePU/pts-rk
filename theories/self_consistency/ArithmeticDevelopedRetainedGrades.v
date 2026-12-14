(** The domain named at the root has one numerical sort in both contexts
    of a captured worker. In the source it follows the actual binder
    path. In the target it follows the real offset valuation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourceTransfer ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTermTowerBounds
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetInsertion ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarationTransport
 ArithmeticSelectedDeclarations ArithmeticFixedOriginInterpretation ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderBudget ArithmeticProjectedBinderWeakening
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicSiteGraph ArithmeticDevelopedDeclarationTrack ArithmeticAdditionCancellation.
Module ArithmeticDevelopedRetainedGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation age:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed. Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation tr:=ArithmeticSelectedDeclarations.tracks. Local Abbreviation frame:=ArithmeticSelectedDeclarationTransport.frame.
Local Abbreviation ready:=ArithmeticSelectedDeclarationHead.inputs. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H)in field v].
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.
Definition original G Q F T A v r (b:derives G(cfg Q F T A v r)):
 derives G(And(nf(dst F T A)(r 0)(r 3))(sorted(dst F T A)(r 0)(r 1)(r 3)(r 7)(r 8))).
Proof.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ b))). pose(mf:=and_left _ _ _ alloc).
 pose(source:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ b))))).
 pose(domain:=and_left _ _ _ (and_right _ _ _ source)). apply and_intro.
 - exact(ArithmeticTypingOffsetInsertion.auxiliary_fact G F ArithmeticNormalizedProgram.Normal _ mf(and_right _ _ _ domain)).
 - apply and_intro;[exact(ArithmeticTypingOffsetInsertion.auxiliary_fact G F ArithmeticNormalizedProgram.Typing _ mf(and_left _ _ _ domain))|
 exact(ArithmeticTypingOffsetModels.old_fact G F Natural _ mf(and_right _ _ _ (and_right _ _ _ source)))].
Qed.
Definition at_operand G Q F T A v r n k C D u V (b:derives G(cfg Q F T A v r))
 (e:derives G(age(r 0)k n))(w:derives G(win(normal_bound Q)C D))(bn:derives G(Le n(normal_bound Q)))(bc:derives G(Le C(normal_bound Q)))
 (point:derives G(pt Q F r n k C D u V)):derives G(And(typed(dst F T A)n D u V)(sorted(dst F T A)n D V(r 7)(r 8))).
Proof.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ b))). pose(mf:=and_left _ _ _ alloc).
 pose(orig:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ b))))).
 assert(nv:derives G(Le(normal_bound Q)v))by field b.
 assert(k0:derives G(Le k(O.amount F))).
 { eapply transitive;[exact(ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ e)|eapply transitive;[exact bn|eapply transitive;[exact nv|]]].
   eapply transitive;[apply(increasing 347)|eapply and_left;do 2 eapply and_right;exact alloc]. }
 assert(de:derives G(Le D(ArithmeticFixedOriginInterpretation.seed F))).
 {eapply transitive;[exact(ArithmeticFusedSymbolicTargetWindow.bound G(normal_bound Q)C D w bc)|].
   eapply transitive;[apply(monotone 128);exact nv|]. eapply transitive;[apply(height_monotone 128 390);lia|].
   eapply transitive;[eapply and_left;eapply and_right;exact alloc|eapply transitive;[exact(ArithmeticTypingOffsetModels.source_scope_bound G F mf)|apply ArithmeticAdditionCancellation.extend_right]]. }
 pose(judg:=ArithmeticProjectedBinderOffsets.interpret G F(r 0)(r 1)(r 2)(r 3)k D u V(r 7)(r 8)mf orig(and_left _ _ _ point)k0 de).
 apply and_intro;[exact(and_right _ _ _ (and_right _ _ _ point))|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ judg))];eqs.
 - exact(ArithmeticTypingOffsetModels.old_fact G F Natural _ mf(and_right _ _ _ (and_right _ _ _ orig))).
Qed.
Theorem at_path G Q F T A v r H S p q root s D (b:derives G(cfg Q F T A v r))(inc0:derives G(inc Q(dst F T A)))
 (mh:derives G(frame H(dst F T A)))(mk:derives G(ready S H(dst F T A)))(root_n:derives G(Eq(r 0)(root 0)))(ctx:derives G(Eq(root 1)(xt(r 1)(r 3))))(k0:derives G(Eq(root 2)Zero))
 (history:derives G(path Q p q(vertex root(r 1))s D)):derives G(tr H(Succ(s 0))(s 1)(s 2)(r 8)).
Proof.
 pose(domain:=original _ _ _ _ _ _ _ b). eapply(ArithmeticDevelopedDeclarationTrack.along G Q(dst F T A)H(r 8)p q root(r 1)s D);
 [exact(and_left _ _ _ (and_right _ _ _ b))|exact inc0|exact mh| |exact history].
 eapply(ArithmeticDevelopedDeclarationTrack.transport G H(Succ(r 0))(xt(r 1)(r 3))Zero(r 8));[apply successor;exact root_n|apply symmetry;exact ctx|apply symmetry;exact k0|].
 exact(ArithmeticSelectedDeclarationHead.introduce G S H(dst F T A)(r 0)(r 1)(r 3)(r 7)(r 8)mk(and_left _ _ _ domain)(and_right _ _ _ domain)).
Qed.
End ArithmeticDevelopedRetainedGrades.
Print Assumptions ArithmeticDevelopedRetainedGrades.at_operand.
Print Assumptions ArithmeticDevelopedRetainedGrades.at_path.
