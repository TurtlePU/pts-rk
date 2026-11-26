(** Formation along any number of hidden products. Applications are the
    sole outstanding constructor and are called with their own strict
    source clock, normal subject, cutoff read and typed retained valuation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedPathDeclarationProductSite
 ArithmeticFusedPathDeclarationProductClock ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationProductChildren
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow
 ArithmeticTypingOffsetParameters ArithmeticCapturedBinderRows ArithmeticParallelPassObservation ArithmeticCallBounds ArithmeticTypingRowDescent ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDevelopedDeclarationLift
 ArithmeticFiniteSetActions ArithmeticTypedHeadCases ArithmeticScopeConstructors ArithmeticSortedHeadExclusion ArithmeticFactTransport.
Module ArithmeticFusedPathDeclarationProductInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module D:=ArithmeticFusedPathDeclarationProductSite.ArithmeticFusedPathDeclarationProductSite. Module H:=ArithmeticFusedPathDeclarationProductClock.ArithmeticFusedPathDeclarationProductClock.
Module R:=ArithmeticFusedPathDeclarationProductRanks.ArithmeticFusedPathDeclarationProductRanks. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation src:=ArithmeticFusedPathDeclarationProductSource.fields. Local Abbreviation op:=ArithmeticCapturedBinderRows.row.
Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac take m h law:=let x:=fresh in pose proof(m _ h)as x;rewrite law in x;exact x.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition kept_later flag G J f r t (m:mv G J f)(h:H.witness flag G r t):H.witness flag J(ren f r)(rn f t).
Proof. unfold H.witness in *;destruct flag;[take m h ArithmeticFiniteSetActions.member_rename|exact tt]. Qed.
Definition projected_for flag G Q K N F T A budget v r s j U B a av b bv c cv
 (sup:R.resources G Q K N F T A budget v r)(ih:derives G(H.grow flag Q K N F v r j))(keptU:H.witness flag G r U)(keptB:H.witness flag G r B)(st:derives G(D.state Q K N F v r s))
 (fit:derives G(Le(Succ j)(low Q)))(shape:derives G(Eq(s 5)(pi U B)))(source:derives G(src Q N j(Succ(s 1))(s 2)U B(srt(s 6))a av b bv c cv)):
 derives G(D.result F s).
Proof.
 eapply(ArithmeticCapturedBinderRows.project G K false(s 1)(s 3)(s 4)(s 5)U B(s 7)(s 8)(s 9));[exact(R.compact sup)|exact shape|field st|].
 intros J g ur dr br dh db na nb m _ out _ shift left right;rewrite D.result_ren.
 eapply(ArithmeticFusedPathDeclarationProductChildren.guarded flag J(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)
 (rn g T)(rn g A)(rn g budget)(rn g v)(ren g r)(ren g s)(rn g j)(rn g U)(rn g B)(rn g a)(rn g av)(rn g b)(rn g bv)(rn g c)(rn g cv)ur dr dh br db na nb);
 [exact(R.later _ _ _ _ _ _ _ _ _ _ _ _ m sup)|take m ih (H.grow_ren flag)|exact(kept_later flag _ _ _ _ _ m keptU)|exact(kept_later flag _ _ _ _ _ m keptB)|take m st D.state_ren|exact(m _ fit)|
 pose proof(m _ source)as old;rewrite ArithmeticFusedPathDeclarationProductSource.fields_ren,ArithmeticArgumentPruning.unary_rename in old;exact old|exact shift|exact left|exact right|exact out].
Qed.
Definition product_for flag G Q K N F T A budget v r s j U B
 (sup:R.resources G Q K N F T A budget v r)(ih:derives G(H.grow flag Q K N F v r j))(keptU:H.witness flag G r U)(keptB:H.witness flag G r B)(st:derives G(D.state Q K N F v r s))
 (stamp:derives G(Eq(s 0)(Succ j)))(shape:derives G(Eq(s 5)(pi U B))):derives G(D.result F s).
Proof.
 assert(fit:derives G(Le(Succ j)(low Q)))by(eapply left_equality;[exact stamp|field st]).
 assert(old:derives G(occ Q(Succ j)(Succ(s 1))(s 2)(s 5)(srt(s 6)))).
 {pose(one:=and_left _ _ _ (and_right _ _ _ st));apply and_intro;[exact(and_left _ _ _ one)|eapply H.retime;[exact stamp|exact(and_right _ _ _ one)]]. }
 eapply(ArithmeticFusedPathDeclarationProductSource.descend G Q N j(Succ(s 1))(s 2)(s 5)(srt(s 6))U B _ (and_left _ _ _ (R.ready sup)) fit(R.normal sup));[field st|exact old|exact shape|].
 intros J g a av b bv c cv m data;rewrite D.result_ren;rewrite ArithmeticArgumentPruning.unary_rename in data.
 eapply(projected_for flag J(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)(rn g T)(rn g A)(rn g budget)(rn g v)(ren g r)(ren g s)(rn g j)(rn g U)(rn g B)a av b bv c cv);
 [exact(R.later _ _ _ _ _ _ _ _ _ _ _ _ m sup)|take m ih (H.grow_ren flag)|exact(kept_later flag _ _ _ _ _ m keptU)|exact(kept_later flag _ _ _ _ _ m keptB)|take m st D.state_ren|exact(m _ fit)|pose proof(m _ shape)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e|exact data].
Qed.
Definition projected G Q K N F T A budget v r s j U B a av b bv c cv
 (sup:R.resources G Q K N F T A budget v r)(ih:derives G(H.row Q K N F v r j))(st:derives G(D.state Q K N F v r s))
 (fit:derives G(Le(Succ j)(low Q)))(shape:derives G(Eq(s 5)(pi U B)))(source:derives G(src Q N j(Succ(s 1))(s 2)U B(srt(s 6))a av b bv c cv)):
 derives G(D.result F s).
Proof. exact(projected_for false G Q K N F T A budget v r s j U B a av b bv c cv sup ih tt tt st fit shape source). Qed.
Definition product G Q K N F T A budget v r s j U B
 (sup:R.resources G Q K N F T A budget v r)(ih:derives G(H.row Q K N F v r j))(st:derives G(D.state Q K N F v r s))
 (stamp:derives G(Eq(s 0)(Succ j)))(shape:derives G(Eq(s 5)(pi U B))):derives G(D.result F s).
Proof. exact(product_for false G Q K N F T A budget v r s j U B sup ih tt tt st stamp shape). Qed.
(** The application boundary is local to the original allocation and root.
    The earlier row remains available for the application's own children. *)
Definition applications G Q K N F v r:=forall J g s j f a,mv G J g->
 derives J(H.row(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)(rn g v)(ren g r)j)->
 derives J(D.state(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)(rn g v)(ren g r)s)->
 derives J(Eq(s 0)(Succ j))->derives J(Eq(s 5)(app f a))->derives J(D.result(O.rename_parameters g F)s).
Lemma state_ext Q K N F v r t s (roots:forall i,i<4->r i=t i):D.state Q K N F v r s=D.state Q K N F v t s.
Proof. unfold D.state;rewrite (ArithmeticFusedSymbolicOffsetEvidence.point_ext _ _ r t _ _ _ _ _ _ roots),(roots 0) by lia;reflexivity. Qed.
Definition later G Q K N F v r J g (m:mv G J g)(go:applications G Q K N F v r):applications J(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)(rn g v)(ren g r).
Proof.
 intros L h s j f a e ih st stamp shape;rewrite !ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticDevelopedDeclarationLift.composed,ArithmeticEquality.rename_term_comp in ih,st;
 rewrite ArithmeticDevelopedDeclarationLift.composed.
 pose(comp:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m e).
 eapply(go L(fun i=>h(g i))s j f a comp);[rewrite <- (H.row_ext _ _ _ _ _ (ren h(ren g r)) (ren (fun i=>h(g i))r) j)|rewrite <-(state_ext _ _ _ _ _ (ren h(ren g r))(ren (fun i=>h(g i))r)s)|exact stamp|exact shape].
 all:try assumption;intros i _;apply ArithmeticEquality.rename_term_comp.
Qed.
Definition dispatch G Q K N F T A budget v r s j (sup:R.resources G Q K N F T A budget v r)(go:applications G Q K N F v r)
 (ih:derives G(H.row Q K N F v r j))(st:derives G(D.state Q K N F v r s))(stamp:derives G(Eq(s 0)(Succ j))):derives G(D.result F s).
Proof.
 pose(old:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ st))).
 eapply(ArithmeticTypedHeadCases.cases G Q(Succ(s 1))(s 2)(s 5)(srt(s 6))_ (and_left _ _ _ (R.ready sup)) old).
 - intros J g flag a m eq;rewrite D.result_ren.
   pose proof(m _ st)as state;rewrite D.state_ren in state. eapply(R.leaf _ _ _ _ _ _ _ _ _ _ (ren g s)(R.later _ _ _ _ _ _ _ _ _ _ _ _ m sup) state flag a);destruct flag;exact eq.
 - intros J g tag a b m eq;rewrite D.result_ren.
   pose(basis:=R.later _ _ _ _ _ _ _ _ _ _ _ _ m sup).
   pose proof(m _ st)as state;rewrite D.state_ren in state. pose proof(m _ ih)as prev;rewrite H.row_ren in prev.
   destruct tag.
   + eapply(product _ _ _ _ _ _ _ _ _ _ _ _ a b basis prev state (m _ stamp));exact eq.
   + apply false_elim;eapply(ArithmeticSortedHeadExclusion.lambda J(rename_parameters g Q)(Succ(rn g(s 1)))(rn g(s 2))a b(rn g(s 6))(and_left _ _ _ (R.ready basis))).
     pose(src0:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ state)));eapply ArithmeticFactTransport.transport;[|exact src0];eqs.
   + exact(go _ _ _ _ _ _ m prev state(m _ stamp)eq).
Qed.
Definition step G Q K N F T A budget v r j (sup:R.resources G Q K N F T A budget v r)(go:applications G Q K N F v r)
 (ih:derives G(H.row Q K N F v r j)):derives G(H.row Q K N F v r(Succ j)).
Proof.
 apply H.intro;intros J f s m stamp;apply imp_intro.
 pose(state:=D.state(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(O.rename_parameters f F)(rn f v)(ren f r)s).
 assert(push:mv G(state::J)f)by(intros X d;apply under,m;exact d).
 eapply(dispatch _ _ _ _ _ _ _ _ _ _ s(rn f j)(R.later _ _ _ _ _ _ _ _ _ _ _ _ push sup)(later _ _ _ _ _ _ _ _ _ push go));
 [take push ih H.row_ren|apply here|apply under;exact stamp].
Qed.
Theorem subtree G Q K N F T A budget v r s (sup:R.resources G Q K N F T A budget v r)(go:applications G Q K N F v r)
 (st:derives G(D.state Q K N F v r s)):derives G(D.result F s).
Proof.
 assert(all:derives G(All(H.predicate Q K N F v r))).
 {apply H.all;intros J f i m;exact(step _ _ _ _ _ _ _ _ _ _ i(R.later _ _ _ _ _ _ _ _ _ _ _ _ m sup)(later _ _ _ _ _ _ _ _ _ m go)). }
 pose proof(all_elim _ _ (s 0) all)as row;rewrite H.inst in row;exact(H.use _ _ _ _ _ _ _ _ s row(eq_reflexivity _ _)(R.qsize sup)(R.ksize sup)st).
Qed.
End ArithmeticFusedPathDeclarationProductInduction.
Print Assumptions ArithmeticFusedPathDeclarationProductInduction.product.
Print Assumptions ArithmeticFusedPathDeclarationProductInduction.subtree.
