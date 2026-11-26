(** The classifier looked up at the captured index still has the grade
    of the original declaration after every retained source binder.
    Both the offset and the widened source context come from that path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetWitnesses ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetReamount ArithmeticTypingOffset
 ArithmeticSelectedDeclarationTransport ArithmeticSelectedVariableClassifier ArithmeticFixedOriginInterpretation ArithmeticTypedOffsetPrefix ArithmeticOffsetSubstitutionSetup
 ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticProjectedBinderBudget ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationSelected ArithmeticFusedPathDeclarationOperand ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicFreshLookup ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticFactTransport
 ArithmeticNeutralSpineGrade ArithmeticNeutralSpineLeaves ArithmeticNeutralSpineOrigin ArithmeticNeutralSpineInduction ArithmeticParallelPassObservation
 ArithmeticSourceModelWitnesses ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedPathDeclarationSourceGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation ext:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation ow:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation get Q C i T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;i;T]).
Local Abbreviation grade:=ArithmeticNeutralSpineGrade.priced. Local Abbreviation var:=(unary TVar).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation norms:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].

Definition offset_type G F n D a c cv j E V (m:derives G(ow F))(ta:derives G(ty(src F)n D a(srt c)))(num0:derives G(num(src F)c cv))
 (prefix:derives G(pre F n D j E))(seen:derives G(off F Zero j a V))(amount:derives G(Le j(O.amount F)))(size:derives G(Le E(seed F))):
 derives G(ty(dst F Zero Zero)(Add n j)E V(srt c)).
Proof.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct _ _ _ m amount)|].
 match goal with |-derives (?V0::?K) _=>pose(go:=ArithmeticSourceModelWitnesses.under_binder G V0);pose(mm:=and_right _ _ _ (here K V0))end.
 pose(P:=ArithmeticTypingOffsetReamount.at_amount(O.rename_parameters S F)(rn S j)(Var 0)).
 pose proof(go _ ta)as tf;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in tf.
 pose proof(go _ num0)as ns;unfold num in ns;rewrite fact_rename in ns.
 pose proof(go _ prefix)as pf;rewrite ArithmeticTypedOffsetPrefix.state_rename in pf.
 pose proof(go _ seen)as of0;rewrite ArithmeticTypingOffsetOrigin.offset_rename in of0.
 pose(ctx:=ArithmeticTypingOffsetCarrier.typed_context _ P(rn S n)(rn S D)(rn S a)(srt(rn S c))mm tf).
 pose(ins:=ArithmeticTypedOffsetPrefix.realize _ P(rn S n)(rn S D)(rn S E)mm ctx pf(go _ size)).
 pose(sg:=ArithmeticTypingOffsetWitnesses.classifier _ P(rn S n)(rn S D)(rn S a)(rn S c)(rn S cv)Zero mm(zero _ _)tf ns).
 unfold shift_formula;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 exact (and_right _ _ _ (ArithmeticTypingOffset.typing_transport _ P (rn S n)(rn S D)(rn S a)(srt(rn S c))Zero(rn S E)(rn S V)(srt(rn S c))mm tf ins of0 sg)).
Qed.
Definition amount G Q F T A budget r j (ready:derives G(cfg Q F T A budget r))(small:derives G(Le j(syntax_bound Q))):
 derives G(Le(Succ j)(O.amount F)).
Proof. pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose(fit:=transitive _ _ _ _ small (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose proof(ArithmeticTermTowerBounds.expression_bound (Succ(Var 0))G(fun _=>j)budget ltac:(intros;exact fit))as b.
 eapply transitive;[exact b|eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone _ 347);cbn;lia|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ alloc)))]]. Qed.
Definition lookup G Q F T A budget r n j C V (ready:derives G(cfg Q F T A budget r))(size:derives G(Le C(normal_bound Q)))
 (prefix:derives G(ArithmeticFusedPathDeclarationSourcePrefix.state F(r 0)(r 1)j C n))
 (mark:derives G(ArithmeticFusedPathDeclarationSelected.tracked Q F(r 3)j C))(lk:derives G(get Q C j V)):
 derives G(grade(dst F T A)(r 8)(Succ n)C V).
Proof.
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(orig:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(typed0:=and_left _ _ _ (and_right _ _ _ orig)). pose(ns:=and_right _ _ _ (and_right _ _ _ orig)).
 pose(age:=ArithmeticFusedSymbolicVariableDepth.lift G(r 0)j n(Succ j)(Succ n)(and_left _ _ _ prefix)(eq_reflexivity _ _)(eq_reflexivity _ _)).
 pose(small:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;j;V]1 lk)).
 pose(off0:=ArithmeticFusedPathDeclarationSelected.at_lookup _ _ _ _ _ _ _ mark lk).
 pose(limit:=amount _ _ _ _ _ _ _ _ ready small). pose(size0:=ArithmeticFusedPathDeclarationSourcePrefix.room _ _ _ _ _ _ _ _ ready size).
 pose(ta:=offset_type G F(r 0)(r 1)(r 3)(r 7)(r 8)(Succ j)C V m (and_left _ _ _ typed0)ns (and_right _ _ _ prefix)off0 limit size0).
 pose(norm:=ArithmeticFusedPathDeclarationOperand.normal G F(r 0)(Succ j)(r 3)V m (and_right _ _ _ typed0)
 (ArithmeticFusedPathDeclarationSelected.scope_root _ _ _ _ _ _ _ ready)(transitive _ _ _ _ limit (ArithmeticTypingOffsetModels.amount_input_bound _ _ m))off0).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact norm];eqs|eapply (ArithmeticTypedEnvironment.class_intro G(dst F T A)(r 8)(Succ n)C V(r 7)(r 8))].
 - exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ (ArithmeticFusedPathDeclarationSourcePrefix.includes _ _ m)ns).
 - apply reflexive.
 - eapply ArithmeticFactTransport.transport;[|exact ta];eqs.
Qed.
Theorem at_path G Q F T A budget r p q root D0 s D V
 (ready:derives G(cfg Q F T A budget r))(root_depth:derives G(dep(r 0)(root 2)(root 0)))(zero_cut:derives G(Eq(root 2)Zero))
 (root_ctx:derives G(Eq(root 1)(ext(r 1)(r 3))))(root_size:derives G(Le(root 1)(normal_bound Q)))
 (hit:derives G(path Q p q(vertex root D0)s D))(size:derives G(Le(s 1)(normal_bound Q)))(lk:derives G(get Q(s 1)(s 2)V)):
 derives G(grade(dst F T A)(r 8)(Succ(s 0))(s 1)V).
Proof.
 eapply (lookup G Q F T A budget r(s 0)(s 2)(s 1)V);[exact ready|exact size|
 exact (ArithmeticFusedPathDeclarationSourcePrefix.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready root_depth zero_cut root_ctx root_size hit)|
 exact (ArithmeticFusedPathDeclarationSelected.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready zero_cut root_ctx hit)|exact lk].
Qed.
End ArithmeticFusedPathDeclarationSourceGrade.
Print Assumptions ArithmeticFusedPathDeclarationSourceGrade.at_path.
