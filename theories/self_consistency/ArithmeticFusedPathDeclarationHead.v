(** A variable-headed source operator at a neutral physical application
    supplies both the target operator typing and the actual readbacks of
    its domain and codomain. The observations share one compact checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceTransfer
 ArithmeticCapturedBinderRows ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicCapturedFrontier ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationVariableChild ArithmeticFusedPathDeclarationAllocation
 ArithmeticFusedPathDeclarationCompact ArithmeticDevelopedVariableProduct ArithmeticTypingContext ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTermTowerBounds ArithmeticFactTransport ArithmeticCapturedBetaEndpoint.
Module ArithmeticFusedPathDeclarationHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation live:=ArithmeticFusedSymbolicCapturedFrontier.live. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation pi:=(binary TPi).
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Opaque iterate.
Record basis G Q F T A budget v r p q root s D C:=Basis {
 ready:derives G(cfg Q F T A budget r); inside:derives G(inc Q(dst F T A)); funds:derives G(radius v(dst F T A)); small:derives G(bp Q v);
 frame:derives G(fr p); start:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)); cut0:derives G(Eq(root 2)Zero); ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3)));
 physical:derives G(live Q(dst F T A)p q(vertex root(r 1))s D C) }.
Arguments ready {G Q F T A budget v r p q root s D C} _.
Arguments inside {G Q F T A budget v r p q root s D C} _.
Arguments funds {G Q F T A budget v r p q root s D C} _.
Arguments small {G Q F T A budget v r p q root s D C} _.
Arguments frame {G Q F T A budget v r p q root s D C} _.
Arguments start {G Q F T A budget v r p q root s D C} _.
Arguments cut0 {G Q F T A budget v r p q root s D C} _.
Arguments ctx {G Q F T A budget v r p q root s D C} _.
Arguments physical {G Q F T A budget v r p q root s D C} _.
Definition later G Q F T A budget v r p q root s D C J f (m:mv G J f)(b:basis G Q F T A budget v r p q root s D C):
 basis J(rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(rn f v)(ren f r)(ren f p)(ren f q)(ren f root)(ren f s)(rn f D)(rn f C).
Proof.
 constructor;[take m (ready b) ArithmeticFusedSymbolicOffsetSite.config_ren|take m (inside b) ArithmeticTypedSourceTransfer.includes_rename|
 take m (funds b) ArithmeticFusedPathDeclarationSquarePrice.radius_ren|take m (small b) ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|
 take m (frame b) ArithmeticParallelPassObservation.frame_rename|take m (start b) ArithmeticFusedSymbolicOffsetSite.site_ren|exact(m _ (cut0 b))| |].
 - pose proof(m _ (ctx b))as h;cbn [rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - pose proof(m _ (physical b))as h;rewrite ArithmeticFusedSymbolicCapturedFrontier.live_ren,ArithmeticFusedSymbolicSiteGraph.vertex_ren in h;exact h.
Qed.
Definition child G Q F T A budget v r p q root s D C P t a X x h z raw d V
 (b:basis G Q F T A budget v r p q root s D C)(mp:derives G(conditions P))(size:derives G(bp P(iterate 1150 v)))
 (typed:derives G(ty Q(Succ(s 0))(s 1)t X))(subject:derives G(row Q(s 0)(s 2)(s 3)t x h z))(cls:derives G(row P(s 0)(s 2)(s 3)X raw d V))
 (shape:derives G(Eq t(unary TVar a))):derives G(ty(dst F T A)(s 0)D z V).
Proof. exact(ArithmeticFusedPathDeclarationVariableChild.variable G Q P F T A budget r p q root s D C v t a X x h z raw d V
 (ready b)mp(inside b)(funds b)size(small b)(frame b)(start b)(cut0 b)(ctx b)(physical b)typed subject cls shape). Qed.
Definition output G Z (s:nat->term)D v z U B Y:=forall J f K ur ar br da db na nb,mv G J f->derives J(conditions K)->derives J(bp K(iterate 1150(rn f v)))->
 derives J(ty(rename_parameters f Z)(rn f(s 0))(rn f D)(rn f z)(pi na nb))->
 derives J(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;rn f(s 3);ur])->derives J(row K(rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f U)ar da na)->
 derives J(row K(Succ(rn f(s 0)))(Succ(rn f(s 2)))ur(rn f B)br db nb)->derives J(rename_formula f Y).
Definition price G P v (small:derives G(bp P(iterate 1119 v))):derives G(bp P(iterate 1150 v)).
Proof. apply and_intro;eapply transitive;[exact(and_left _ _ _ small)|apply height_monotone;lia|exact(and_right _ _ _ small)|apply height_monotone;lia]. Qed.
Theorem head G Q F T A budget v r p q root s D C H T1 A1 t a U B x h z Y
 (b:basis G Q F T A budget v r p q root s D C)(sm:derives G(cfg Q H T1 A1 v r))(root_n:derives G(Eq(r 0)(root 0)))(root_u:derives G(Eq(r 2)(root 3)))
 (typed:derives G(ty Q(Succ(s 0))(s 1)t(pi U B)))(subject:derives G(row Q(s 0)(s 2)(s 3)t x h z))(shape:derives G(Eq t(unary TVar a)))
 (use:output G(dst F T A)s D v z U B Y):derives G Y.
Proof.
 pose(state:=and_left _ _ _ (physical b)). pose(hit:=and_left _ _ _ (and_right _ _ _ (physical b))).
 pose(map0:=ArithmeticFusedPathDeclarationCompact.root _ _ _ _ _ _ _ _ _ _ _ _ sm (frame b)(and_left _ _ _ (and_right _ _ _ (start b)))root_n(symmetry _ _ _ (cut0 b))root_u hit).
 pose(mz:=and_left _ _ _ (and_right _ _ _ (ready b))). pose(class:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (physical b))))).
 pose(formed:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mz)class).
 pose(K:=dst H T1 A1). pose(mk:=and_left _ _ _ (and_right _ _ _ sm)).
 pose(size:=price _ _ _ (ArithmeticFusedPathDeclarationAllocation.compact G H T1 A1 v (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ sm))))).
 assert(tyvar:derives G(ty Q(Succ(s 0))(s 1)(unary TVar a)(pi U B)))by(eapply ArithmeticFactTransport.transport;[|exact typed];eqs).
 eapply(ArithmeticDevelopedVariableProduct.fixed_variable_in G Q F T A H T1 A1 budget v r p q root s D a(pi U B)Y(ready b)(frame b)(start b)(cut0 b)(ctx b)hit formed sm map0 state tyvar).
 intros J f raw script V m whole.
 pose(P:=rename_parameters f Q). pose(R:=rename_parameters f K). pose(step:=later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 pose proof(m _ mk)as mm;rewrite conditions_rename in mm. pose proof(m _ size)as lim;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in lim.
 pose proof(m _ typed)as tt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in tt.
 pose(typed_out:=child J P(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(rn f v)(ren f r)(ren f p)(ren f q)(ren f root)(ren f s)(rn f D)(rn f C)R
 (rn f t)(rn f a)(rn f(pi U B))(rn f x)(rn f h)(rn f z)raw script V step mm lim tt ltac:(take m subject ArithmeticCapturedBinderRows.row_ren)whole
 ltac:(pose proof(m _ shape)as sh;cbn [rename_formula]in sh;rewrite ArithmeticArgumentPruning.unary_rename in sh;exact sh)).
 pose proof whole as product;rewrite ArithmeticBinaryConstructors.binary_rename in product.
 eapply(ArithmeticCapturedBinderRows.project J R false(rn f(s 0))(rn f(s 2))(rn f(s 3))(pi(rn f U)(rn f B))(rn f U)(rn f B)raw script V _ mm (eq_reflexivity _ _)product).
 intros L g ur ar br da db na nb next _ shape_out _ shift left right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(merged:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m next).
 pose proof(next _ typed_out)as head_ty;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!rename_term_comp in head_ty.
 pose proof(merged _ size)as bounds;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in bounds.
 cbn [rename_term]in left,right;repeat rewrite rename_term_comp in shift;repeat rewrite rename_term_comp in left;repeat rewrite rename_term_comp in right.
 eapply(use L _ (rename_parameters g R)ur ar br da db na nb merged ltac:(take next mm conditions_rename));[unfold R;rewrite ArithmeticCapturedBetaEndpoint.model_comp;exact bounds| |exact shift|exact left|exact right].
 change (derives L(ty(rename_parameters g(rename_parameters f(dst F T A)))(rn g(rn f(s 0)))(rn (fun i=>g(f i))D)(rn (fun i=>g(f i))z)(rn g V)))in head_ty.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,rename_term_comp in head_ty. eapply ArithmeticFactTransport.transport;[|exact head_ty];eqs.
Qed.
End ArithmeticFusedPathDeclarationHead.
Print Assumptions ArithmeticFusedPathDeclarationHead.head.
