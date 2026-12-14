(** Neutral variable operator and operand with unrestricted hidden classifiers.
    The remaining boundary is an application occurring in a sorted premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticCapturedBinderRows ArithmeticTypingOffsetParameters
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationProductInduction ArithmeticFusedPathDeclarationProductFormation ArithmeticFusedPathDeclarationProductWindow ArithmeticTypingRowDescent ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDevelopedDeclarationLift ArithmeticFusedPathDeclarationNeutralVariables ArithmeticFusedPathDeclarationVariableRank ArithmeticFusedPathDeclarationSortRanks
 ArithmeticFusedPathDeclarationHiddenRank ArithmeticFusedPathDeclarationResultRank ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationNeutral ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicReachedSort
 ArithmeticFusedSymbolicLambdaReturn ArithmeticCapturedInnerReadCases ArithmeticParallelPassObservation ArithmeticTermTowerBounds ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedPathDeclarationProductApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module V:=ArithmeticFusedPathDeclarationNeutralVariables.ArithmeticFusedPathDeclarationNeutralVariables.
Module S:=ArithmeticFusedPathDeclarationSortRanks.ArithmeticFusedPathDeclarationSortRanks.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation src:=ArithmeticFusedPathDeclarationApplicationSource.fields.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation pay:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation raw Q k u a x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;x]).
Local Abbreviation ret:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Neutral).
Local Abbreviation ext:=(binary GExtend). Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar).
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Opaque iterate.
Module P:=ArithmeticFusedPathDeclarationProductFormation.ArithmeticFusedPathDeclarationProductFormation.
Module I:=ArithmeticFusedPathDeclarationProductInduction.ArithmeticFusedPathDeclarationProductInduction.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Lemma roots Q K N F v r y (same:forall i,i<4->r i=y i) G:I.applications G Q K N F v r->I.applications G Q K N F v y.
Proof. intros go J g s j f a m ih st stamp shape;eapply(go J g s j f a m);[| |exact stamp|exact shape].
 - rewrite(I.H.row_ext _ _ _ _ _ (ren g r)(ren g y)j);[exact ih|intros i l;unfold ren;rewrite same by exact l;reflexivity].
 - rewrite(I.state_ext _ _ _ _ _ (ren g r)(ren g y)s);[exact st|intros i l;unfold ren;rewrite same by exact l;reflexivity].
Qed.
Definition later G Q F v r J g (m:mv G J g)(go:P.applications G Q F v r):P.applications J(rename_parameters g Q)(O.rename_parameters g F)(rn g v)(ren g r).
Proof.
 intros L h K N extend mk size mn. rewrite ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticDevelopedDeclarationLift.composed,ArithmeticEquality.rename_term_comp.
 eapply(roots _ _ _ _ _ (ren (fun i=>h(g i))r) (ren h(ren g r)));[intros i _;symmetry;apply ArithmeticEquality.rename_term_comp|].
 eapply(go L (fun i=>h(g i)) K N (ArithmeticSourceStageSelection.compose _ _ _ _ _ m extend) mk);[rewrite <-ArithmeticEquality.rename_term_comp;exact size|exact mn].
Qed.
Theorem application G Q F T A v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg
 (b:H.basis G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C)(sm:derives G(cfg Q K T1 A1 v r))(n:derives G(Eq(r 0)(root 0)))(u:derives G(Eq(r 2)(root 3)))
 (fund:derives G(pay Q(dst F T A)))(fq:derives G(frame q))(bounds:derives G(V.observer q v))
 (orig:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(rawf:derives G(raw Q(s 2)(s 3)f fl))(rawa:derives G(raw Q(s 2)(s 3)a ar))
 (seen:derives G(ret Q(s 0)fl ar(s 7)(s 8)w))(var_f:derives G(Eq f(var name)))(var_a:derives G(Eq a(var arg)))
 (fit:derives G(Le j(low Q)))(go:P.applications G Q F v r):derives G(ty(dst F T A)(s 0)D(s 8)(s 11)).
Proof.
 eapply(V.neutral_variables G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg b sm n u fund fq bounds orig rawf rawa seen var_f var_a).
 intros J g P ur dr br dh db na nb m mp size shift left right.
 pose(step:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 pose proof(m _ orig)as rr;rewrite ArithmeticFusedPathDeclarationApplicationSource.fields_ren in rr.
 eapply(P.formed J(rename_parameters g Q)P(O.rename_parameters g F)(rn g T)(rn g A)(rn g(ArithmeticFusedPathDeclarationAllocation.wide v))(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D)(rn g C)
 (rn g j)(rn g f)(rn g a)(rn g U)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g hc)(rn g ha)ur dr dh na br db nb step);
 [rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren;apply height_monotone;lia|exact mp|exact size|exact(later _ _ _ _ _ _ _ m go)|exact(m _ fit)|exact rr|exact left|exact shift|exact right].
Qed.
End ArithmeticFusedPathDeclarationProductApplication.
Print Assumptions ArithmeticFusedPathDeclarationProductApplication.application.
