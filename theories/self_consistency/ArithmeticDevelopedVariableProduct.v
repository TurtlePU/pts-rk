(** Eliminate an original typed variable with a hidden product classifier
    at a reached site. The two substituted components, lifted operand,
    and both component reads come from its actual declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets
 ArithmeticCapturedBinderRows ArithmeticDevelopedDeclarationPath ArithmeticDevelopedDeclarationRead ArithmeticVariableIndexObservation ArithmeticSelectedVariableClassifier
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicSiteGraph ArithmeticParallelPassObservation ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticTypingOffsetParameters ArithmeticNormalizedFacts ArithmeticDevelopedDeclarationMethods ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicTargetWindow ArithmeticOffsetOutputObserver ArithmeticTermTowerBounds ArithmeticProjectedBinderHeight ArithmeticTypingOffsetSetup ArithmeticCapturedBetaEndpoint ArithmeticFusedSymbolicDeclarationMap ArithmeticFusedPathDeclaration ArithmeticProjectedBinderBudget ArithmeticFusedPathDeclarationCompact.
From Stdlib Require Import Lia.
Module ArithmeticDevelopedVariableProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation pi:=(binary TPi).
Local Ltac lift m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.
Definition at_variable_in G Q F W A H T1 A1 budget v r p q root s D a T Z (ready:derives G(cfg Q F W A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F W A)(s 0)D))
 (sm:derives G(cfg Q H T1 A1 v r))(map0:derives G(ArithmeticFusedSymbolicDeclarationMap.mapped Q H(s 0)(s 2)(s 3)(s 1)D))
 (typed:derives G(ty Q(Succ(s 0))(s 1)(unary TVar a)T))(go:ArithmeticDevelopedDeclarationMethods.methods G(dst H T1 A1)(s 0)(s 2)(s 3)T Z):derives G Z.
Proof.
 pose(mq:=and_left _ _ _ ready). pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ sm))).
 pose(b:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [Succ(s 0);s 1;unary TVar a;T]0 typed))).
 assert(fit:derives G(Le(s 0)(O.amount H))).
 { eapply transitive;[exact b|eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ sm)))))|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ alloc)))]]]. }
 eapply(ArithmeticVariableIndexObservation.observe G Q (Succ(s 0))(s 1)a T Z mq typed);intros J f i m num.
 pose(P:=rename_parameters f Q);pose(w:=ren f s). pose proof(m _ typed)as t;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in t.
 pose(lk:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index J P(Succ(w 0))(w 1)(rn f a)i(rn f T)ltac:(lift m mq conditions_rename)num t)).
 pose proof(m _ formed)as fw;unfold wf in fw;rewrite ArithmeticNormalizedFacts.fact_rename in fw.
 pose proof(m _ root_ctx)as c;cbn [rename_formula] in c;rewrite ArithmeticBinaryConstructors.binary_rename in c.
 pose proof(m _ hit)as h;rewrite ArithmeticFusedSymbolicSiteGraph.path_ren,ArithmeticFusedSymbolicSiteGraph.vertex_ren in h.
 exact(ArithmeticDevelopedDeclarationPath.at_lookup_in J P(O.rename_parameters f F)(rn f W)(rn f A)(O.rename_parameters f H)(rn f T1)(rn f A1)(rn f budget)(ren f r)(ren f p)(ren f q)(ren f root)w(rn f D)i(rn f T)_
 ltac:(lift m ready ArithmeticFusedSymbolicOffsetSite.config_ren)ltac:(lift m fr ArithmeticParallelPassObservation.frame_rename)ltac:(lift m base ArithmeticFusedSymbolicOffsetSite.site_ren)
 (m _ zero_cut)c h fw ltac:(lift m (and_left _ _ _ alloc) ArithmeticTypingOffsetSetup.conditions_rename)(m _ fit)ltac:(lift m map0 ArithmeticFusedSymbolicDeclarationMap.mapped_ren)lk(ArithmeticDevelopedDeclarationMethods.later _ _ _ _ _ _ _ _ _ go m)).
Qed.
Definition at_variable_with G Q F W A budget r p q root s D a T Z (ready:derives G(cfg Q F W A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F W A)(s 0)D))
 (typed:derives G(ty Q(Succ(s 0))(s 1)(unary TVar a)T))(go:ArithmeticDevelopedDeclarationMethods.methods G(dst F W A)(s 0)(s 2)(s 3)T Z):derives G Z.
Proof.
 pose(map0:=imp_elim _ _ _ (ArithmeticFusedPathDeclaration.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut hit)formed).
 exact(at_variable_in G Q F W A F W A budget budget r p q root s D a T Z ready fr base zero_cut root_ctx hit formed ready map0 typed go).
Qed.
Theorem at_variable G Q F W A budget r p q root s D a T Z (ready:derives G(cfg Q F W A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F W A)(s 0)D))
 (typed:derives G(ty Q(Succ(s 0))(s 1)(unary TVar a)T))(go:ArithmeticDevelopedDeclarationRead.output G(s 0)(s 2)(s 3)T Z):derives G Z.
Proof. eapply(at_variable_with _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut root_ctx hit formed typed).
 exact(ArithmeticDevelopedDeclarationMethods.any _ _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ ready))go). Qed.
Definition fixed_variable_in G Q F W A H T1 A1 budget v r p q root s D a T Z (ready:derives G(cfg Q F W A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F W A)(s 0)D))
 (sm:derives G(cfg Q H T1 A1 v r))(map0:derives G(ArithmeticFusedSymbolicDeclarationMap.mapped Q H(s 0)(s 2)(s 3)(s 1)D))
 (state:derives G(ArithmeticFusedSymbolicSite.state Q p q s))(typed:derives G(ty Q(Succ(s 0))(s 1)(unary TVar a)T))(go:ArithmeticDevelopedDeclarationMethods.fixed G(dst H T1 A1)(s 0)(s 2)(s 3)T Z):derives G Z.
Proof.
 eapply(at_variable_in G Q F W A H T1 A1 budget v r p q root s D a T Z ready fr base zero_cut root_ctx hit formed sm map0 typed).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ sm))).
 pose(room:=ArithmeticOffsetOutputObserver.space _ _ _ alloc).
 pose(upper:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ sm))).
 pose(raw:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state)))))).
 eapply(ArithmeticDevelopedDeclarationMethods.funded G(dst H T1 A1)v _ _ _ _ Z (and_left _ _ _ (and_right _ _ _ sm)));[| | | | |exact go].
 - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 306 942);lia|exact(and_left _ _ _ room)].
 - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 306 942);lia|exact(and_right _ _ _ room)].
 - exact(transitive _ _ _ _ (and_left _ _ _ (ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ state))(and_left _ _ _ (and_right _ _ _ upper))).
 - exact(transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;s 4;s 6]1 raw))(and_left _ _ _ upper)).
 - exact(transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [Succ(s 0);s 1;unary TVar a;T]3 typed))(and_left _ _ _ (and_right _ _ _ upper))).
Qed.
Definition fixed_variable G Q F W A budget r p q root s D a T Z (ready:derives G(cfg Q F W A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F W A)(s 0)D))
 (state:derives G(ArithmeticFusedSymbolicSite.state Q p q s))(typed:derives G(ty Q(Succ(s 0))(s 1)(unary TVar a)T))(go:ArithmeticDevelopedDeclarationMethods.fixed G(dst F W A)(s 0)(s 2)(s 3)T Z):derives G Z.
Proof.
 pose(map0:=imp_elim _ _ _ (ArithmeticFusedPathDeclaration.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut hit)formed).
 exact(fixed_variable_in G Q F W A F W A budget budget r p q root s D a T Z ready fr base zero_cut root_ctx hit formed ready map0 state typed go).
Qed.
Theorem components G Q F W A budget r p q root s D a U B Z (ready:derives G(cfg Q F W A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F W A)(s 0)D))
 (typed:derives G(ty Q(Succ(s 0))(s 1)(unary TVar a)(pi U B)))
 (go:forall J f K ur ar br da db na nb,mv G J f->derives J(conditions K)->
 derives J(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;rn f(s 3);ur])->
 derives J(row K(rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f U)ar da na)->
 derives J(row K(Succ(rn f(s 0)))(Succ(rn f(s 2)))ur(rn f B)br db nb)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(at_variable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut root_ctx hit formed typed).
 intros J f K raw d V m mk rd;rewrite ArithmeticBinaryConstructors.binary_rename in rd.
 eapply(ArithmeticCapturedBinderRows.project J K false(rn f(s 0))(rn f(s 2))(rn f(s 3))(pi(rn f U)(rn f B))(rn f U)(rn f B)raw d V _ mk (eq_reflexivity _ _)rd).
 intros L g ur ar br da db na nb next _ _ _ shift left right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 cbn [rename_term] in left,right;repeat rewrite rename_term_comp in shift;repeat rewrite rename_term_comp in left;repeat rewrite rename_term_comp in right.
 exact(go L _ (rename_parameters g K)ur ar br da db na nb(ArithmeticSourceStageSelection.compose _ _ _ _ _ m next)
 ltac:(lift next mk conditions_rename)shift left right).
Qed.
Theorem fixed_components_in G Q F W A H T1 A1 budget v r p q root s D a U B Z (ready:derives G(cfg Q F W A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F W A)(s 0)D))
 (sm:derives G(cfg Q H T1 A1 v r))(map0:derives G(ArithmeticFusedSymbolicDeclarationMap.mapped Q H(s 0)(s 2)(s 3)(s 1)D))
 (state:derives G(ArithmeticFusedSymbolicSite.state Q p q s))(typed:derives G(ty Q(Succ(s 0))(s 1)(unary TVar a)(pi U B)))
 (go:forall J f K ur ar br da db na nb,mv G J f->derives J(conditions K)->
 derives J(And(Le(syntax_bound K)(ArithmeticTermTowerBounds.iterate 1119(rn f v)))(Le(normal_bound K)(ArithmeticTermTowerBounds.iterate 1119(rn f v))))->
 derives J(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;rn f(s 3);ur])->
 derives J(row K(rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f U)ar da na)->
 derives J(row K(Succ(rn f(s 0)))(Succ(rn f(s 2)))ur(rn f B)br db nb)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ sm))).
 pose proof(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ alloc)))as price;rewrite ArithmeticProjectedBinderHeight.price_exact in price.
 pose(T0:=dst H T1 A1);pose(mt:=and_left _ _ _ (and_right _ _ _ sm)).
 assert(lim:derives G(And(Le(syntax_bound T0)(ArithmeticTermTowerBounds.iterate 1119 v))(Le(normal_bound T0)(ArithmeticTermTowerBounds.iterate 1119 v)))).
 {apply and_intro;[eapply transitive;[exact(ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ _ (and_left _ _ _ alloc))|exact price]|exact price]. }
 eapply(fixed_variable_in G Q F W A H T1 A1 budget v r p q root s D a (pi U B) Z ready fr base zero_cut root_ctx hit formed sm map0 state typed).
 intros J f raw d V m rd;pose(K:=rename_parameters f T0);pose proof(m _ mt)as mk;rewrite conditions_rename in mk;rewrite ArithmeticBinaryConstructors.binary_rename in rd.
 eapply(ArithmeticCapturedBinderRows.project J K false(rn f(s 0))(rn f(s 2))(rn f(s 3))(pi(rn f U)(rn f B))(rn f U)(rn f B)raw d V _ mk (eq_reflexivity _ _)rd).
 intros L g ur ar br da db na nb next _ _ _ shift left right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 cbn [rename_term] in left,right;repeat rewrite rename_term_comp in shift;repeat rewrite rename_term_comp in left;repeat rewrite rename_term_comp in right.
 pose(merged:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m next).
 pose proof(merged _ lim)as funded;cbn [rename_formula] in funded;rewrite ArithmeticTermTowerBounds.iterate_rename in funded.
 apply (go L _ (rename_parameters g K)ur ar br da db na nb(ArithmeticSourceStageSelection.compose _ _ _ _ _ m next)
 ltac:(lift next mk conditions_rename));[unfold K;rewrite ArithmeticCapturedBetaEndpoint.model_comp;exact funded|exact shift|exact left|exact right].
Qed.
Theorem fixed_components G Q F W A budget r p q root s D a U B Z (ready:derives G(cfg Q F W A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F W A)(s 0)D))
 (state:derives G(ArithmeticFusedSymbolicSite.state Q p q s))(typed:derives G(ty Q(Succ(s 0))(s 1)(unary TVar a)(pi U B)))
 (go:forall J f K ur ar br da db na nb,mv G J f->derives J(conditions K)->
 derives J(And(Le(syntax_bound K)(ArithmeticTermTowerBounds.iterate 1119(rn f budget)))(Le(normal_bound K)(ArithmeticTermTowerBounds.iterate 1119(rn f budget))))->
 derives J(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;rn f(s 3);ur])->
 derives J(row K(rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f U)ar da na)->
 derives J(row K(Succ(rn f(s 0)))(Succ(rn f(s 2)))ur(rn f B)br db nb)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(map0:=imp_elim _ _ _ (ArithmeticFusedPathDeclaration.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut hit)formed).
 exact(fixed_components_in G Q F W A F W A budget budget r p q root s D a U B Z ready fr base zero_cut root_ctx hit formed ready map0 state typed go).
Qed.
Theorem on_path G Q F W A H T1 A1 budget v r p q root s D a U B Z (ready:derives G(cfg Q F W A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F W A)(s 0)D))
 (sm:derives G(cfg Q H T1 A1 v r))(root_n:derives G(Eq(r 0)(root 0)))(root_u:derives G(Eq(r 2)(root 3)))
 (state:derives G(ArithmeticFusedSymbolicSite.state Q p q s))(typed:derives G(ty Q(Succ(s 0))(s 1)(unary TVar a)(pi U B)))
 (go:forall J f K ur ar br da db na nb,mv G J f->derives J(conditions K)->
 derives J(And(Le(syntax_bound K)(ArithmeticTermTowerBounds.iterate 1119(rn f v)))(Le(normal_bound K)(ArithmeticTermTowerBounds.iterate 1119(rn f v))))->
 derives J(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;rn f(s 3);ur])->
 derives J(row K(rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f U)ar da na)->
 derives J(row K(Succ(rn f(s 0)))(Succ(rn f(s 2)))ur(rn f B)br db nb)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(map0:=ArithmeticFusedPathDeclarationCompact.root _ _ _ _ _ _ _ _ _ _ _ _ sm fr (and_left _ _ _ (and_right _ _ _ base))root_n (symmetry _ _ _ zero_cut)root_u hit).
 exact(fixed_components_in G Q F W A H T1 A1 budget v r p q root s D a U B Z ready fr base zero_cut root_ctx hit formed sm map0 state typed go).
Qed.
End ArithmeticDevelopedVariableProduct.
Print Assumptions ArithmeticDevelopedVariableProduct.components.
Print Assumptions ArithmeticDevelopedVariableProduct.fixed_components.
Print Assumptions ArithmeticDevelopedVariableProduct.on_path.
