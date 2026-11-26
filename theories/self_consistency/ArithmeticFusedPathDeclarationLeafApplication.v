(** The original neutral application fires, without a transformed typing
    premise, for variable operator and operand and variable or sort
    domain and codomain. Each hidden component is read at its real binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticCapturedBinderRows ArithmeticTypingOffsetParameters
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationNeutralVariables ArithmeticFusedPathDeclarationVariableRank ArithmeticFusedPathDeclarationSortRanks
 ArithmeticFusedPathDeclarationHiddenRank ArithmeticFusedPathDeclarationResultRank ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationNeutral ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicReachedSort
 ArithmeticFusedSymbolicLambdaReturn ArithmeticCapturedInnerReadCases ArithmeticParallelPassObservation ArithmeticTermTowerBounds ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedPathDeclarationLeafApplication.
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
Definition leaf (isvar:bool)x:=if isvar then var x else srt x.
Lemma leaf_ren kind x g:rn g(leaf kind x)=leaf kind(rn g x).
Proof. destruct kind;apply ArithmeticArgumentPruning.unary_rename. Qed.
Definition domain G Q F T A budget v r p q root s D C P U a c dr dh na kind
 (b:H.basis G Q F T A budget v r p q root s D C)(mp:derives G(conditions P))(small:derives G(bp P(iterate 1150 v)))
 (original:derives G(ty Q(Succ(s 0))(s 1)U(srt c)))(shape:derives G(Eq U(leaf kind a)))(observed:derives G(row P(s 0)(s 2)(s 3)U dr dh na)):
 derives G(ty(dst F T A)(s 0)D na(srt c)).
Proof.
 destruct kind.
 - exact(ArithmeticFusedPathDeclarationVariableRank.on_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b mp small original shape observed).
 - pose(last:=ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mp observed shape). pose(box:=S.dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ b).
   eapply and_left;eapply(S.copy G Q(dst F T A)v(s 0)D(Succ(s 0))(s 1)U a(srt c)na);
   [field(H.ready b)|exact(and_left _ _ _ (and_right _ _ _ (H.ready b)))|exact(H.small b)|exact(H.funds b)|
   eapply transitive;[exact(and_left _ _ _ box)|apply height_monotone;lia]|eapply transitive;[exact(and_right _ _ _ box)|apply height_monotone;lia]|
   exact(S.wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ b)|exact original|exact shape|exact last].
Qed.
Definition formed G Q F T A budget v r p q root s D C P j f a U B c cv d dv x hc ha ar h out na dr dh ur br db nb src1 src2 k1 k2
 (b:H.basis G Q F T A budget v r p q root s D C)(credit:derives G(Le(iterate 1200 v)budget))(mp:derives G(conditions P))(size:derives G(bp P(iterate 1150 v)))
 (orig:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(ann:derives G(Eq U(leaf k1 src1)))(body:derives G(Eq B(leaf k2 src2)))
 (arg:derives G(row Q(s 0)(s 2)(s 3)a ar h out))(arg_ty:derives G(ty(dst F T A)(s 0)D out na))
 (dom:derives G(row P(s 0)(s 2)(s 3)U dr dh na))(shift:derives G(fact(syntax_table P)(Succ(syntax_bound P))Shift[Zero;s 3;ur]))
 (cod:derives G(row P(Succ(s 0))(Succ(s 2))ur B br db nb)):derives G(V.ranks(dst F T A)(s 0)D na nb(s 11)c d).
Proof.
 pose(origA:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ orig)))).
 pose(tyA:=domain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b mp size origA ann dom).
 destruct k2.
 - apply and_intro;[exact tyA|apply and_intro].
   + eapply(ArithmeticFusedPathDeclarationHiddenRank.variable G Q F T A budget v r p q root s D C P U B src2 dr dh na ur br db nb c cv d b credit mp size dom shift tyA);[field orig|exact cod|exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ orig)))))|exact body].
   + exact(ArithmeticFusedPathDeclarationResultRank.variable G Q F T A budget v r p q root s D C j f a U B c cv d dv x hc ha src2 P ar h out na dr dh b mp orig body arg dom arg_ty).
 - eapply(S.codomain G Q F T A budget v r p q root s D C P j f a U B c cv d dv x hc ha ur dr br dh db na nb src2 b mp size orig dom cod body tyA).
Qed.
Theorem application G Q F T A v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg src1 src2 k1 k2
 (b:H.basis G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C)(sm:derives G(cfg Q K T1 A1 v r))(n:derives G(Eq(r 0)(root 0)))(u:derives G(Eq(r 2)(root 3)))
 (fund:derives G(pay Q(dst F T A)))(fq:derives G(frame q))(bounds:derives G(V.observer q v))
 (orig:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(rawf:derives G(raw Q(s 2)(s 3)f fl))(rawa:derives G(raw Q(s 2)(s 3)a ar))
 (seen:derives G(ret Q(s 0)fl ar(s 7)(s 8)w))(var_f:derives G(Eq f(var name)))(var_a:derives G(Eq a(var arg)))
 (ann:derives G(Eq U(leaf k1 src1)))(body:derives G(Eq B(leaf k2 src2))):derives G(ty(dst F T A)(s 0)D(s 8)(s 11)).
Proof.
 eapply(V.neutral_variables G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg b sm n u fund fq bounds orig rawf rawa seen var_f var_a).
 intros J g P ur dr br dh db na nb m mp size shift left right.
 pose(step:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 pose proof(m _ orig)as rr;rewrite ArithmeticFusedPathDeclarationApplicationSource.fields_ren in rr.
 pose proof(m _ seen)as rd;rewrite ArithmeticFusedPathDeclarationNeutral.obs_ren in rd.
 pose proof(m _ rawa)as sb;rewrite fact_rename in sb.
 pose proof(m _ var_a)as sh;cbn [rename_formula]in sh;rewrite ArithmeticArgumentPruning.unary_rename in sh.
 pose proof(m _ ann)as ea;pose proof(m _ body)as eb;cbn [rename_formula]in ea,eb;rewrite leaf_ren in ea,eb.
 pose(subject:=and_intro _ _ _ sb(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))).
 pose(orig_a:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ rr)))).
 pose(arg_ty:=H.child J(rename_parameters g Q)(O.rename_parameters g F)(rn g T)(rn g A)(rn g(ArithmeticFusedPathDeclarationAllocation.wide v))(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D)(rn g C)
 P(rn g a)(rn g arg)(rn g U)(rn g ar)(rn g(w 1))(rn g(w 4))dr dh na step mp size orig_a subject left sh).
 eapply(formed J(rename_parameters g Q)(O.rename_parameters g F)(rn g T)(rn g A)(rn g(ArithmeticFusedPathDeclarationAllocation.wide v))(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D)(rn g C)P
 (rn g j)(rn g f)(rn g a)(rn g U)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g hc)(rn g ha)(rn g ar)(rn g(w 1))(rn g(w 4))na dr dh ur br db nb(rn g src1)(rn g src2)k1 k2 step);
 [rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren;apply height_monotone;lia|exact mp|exact size|exact rr|exact ea|exact eb|exact subject|exact arg_ty|exact left|exact shift|exact right].
Qed.
End ArithmeticFusedPathDeclarationLeafApplication.
Print Assumptions ArithmeticFusedPathDeclarationLeafApplication.application.
