(** At a sorted, neutral physical application with variable operator and
    operand, only the genuine normalized domain formation remains. The
    source firing forces its codomain to be the returned sort. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticCapturedBinderRows
 ArithmeticFusedPathDeclarationSortOrigin ArithmeticFusedPathDeclarationNeutralVariables ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationTreeApplication ArithmeticFusedPathDeclarationTreeReadLeaves
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicReachedSort ArithmeticCapturedInnerReadCases
 ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticTreeDeductions
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFusedSpineImages ArithmeticTypedLiftFresh ArithmeticFactTransport ArithmeticAuxiliaryTypingConstructors ArithmeticBinderSkeletonCertified ArithmeticBinderSkeletonSyntax ArithmeticBinderSkeletonGrammar ArithmeticTypingRowDescent.
Module ArithmeticFusedPathDeclarationSortedNeutral.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead. Module V:=ArithmeticFusedPathDeclarationNeutralVariables.ArithmeticFusedPathDeclarationNeutralVariables.
Module S:=ArithmeticFusedPathDeclarationSortRanks.ArithmeticFusedPathDeclarationSortRanks. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module E:=ArithmeticFusedPathDeclarationSortOrigin.ArithmeticFusedPathDeclarationSortOrigin.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation src:=ArithmeticFusedPathDeclarationApplicationSource.fields.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation pay:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation raw Q k u a x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;x]).
Local Abbreviation ret:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Neutral).
Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort). Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition domain G Z v (s:nat->term)D U c:=forall J g K raw h z,mv G J g->derives J(conditions K)->derives J(bp K(iterate 1150(rn g v)))->
 derives J(row K(rn g(s 0))(rn g(s 2))(rn g(s 3))(rn g U)raw h z)->derives J(ty(rename_parameters g Z)(rn g(s 0))(rn g D)z(srt(rn g c))).
Definition rigid G Q j n C f a T g U B c cv d dv x hc ha arg (mq:derives G(conditions Q))(arg0:derives G(Eq a(var arg)))(end0:derives G(Eq T(srt g)))
 (orig:derives G(src Q j n C f a T U B c cv d dv x hc ha)):derives G(Eq B(srt g)).
Proof.
 pose(na:=ArithmeticFusedSpineImages.transfer G(var arg)a(symmetry _ _ _ arg0)(ArithmeticTypedLiftFresh.variable_not_lambda _ _)).
 pose(choice:=E.at_endpoint G Q Q j n C f a T g U B c cv d dv x hc ha mq mq na end0 orig).
 eapply or_elim;[exact choice|apply here|apply false_elim]. eapply(ArithmeticTreeDeductions.unary_distinct _ TVar TSort arg g);[discriminate|eapply transitivity;[apply under,symmetry;exact arg0|eapply and_right;apply here]].
Qed.
Theorem application G Q F T A v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg g0
 (b:H.basis G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C)(sm:derives G(cfg Q K T1 A1 v r))(n:derives G(Eq(r 0)(root 0)))(u:derives G(Eq(r 2)(root 3)))
 (fund:derives G(pay Q(dst F T A)))(fq:derives G(frame q))(bounds:derives G(V.observer q v))
 (orig:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(rawf:derives G(raw Q(s 2)(s 3)f fl))(rawa:derives G(raw Q(s 2)(s 3)a ar))
 (seen:derives G(ret Q(s 0)fl ar(s 7)(s 8)w))(var_f:derives G(Eq f(var name)))(var_a:derives G(Eq a(var arg)))(end0:derives G(Eq(s 5)(srt g0)))
 (at_domain:domain G(dst F T A)v s D U c):derives G(ty(dst F T A)(s 0)D(s 8)(srt g0)).
Proof.
 pose(mq:=and_left _ _ _ (H.ready b)). pose(body:=rigid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq var_a end0 orig).
 pose(phys:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (H.physical b))))))).
 pose(value:=symmetry _ _ _ (ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mq phys end0)).
 assert(typed:derives G(ty(dst F T A)(s 0)D(s 8)(s 11))).
 {eapply(V.neutral_variables G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg b sm n u fund fq bounds orig rawf rawa seen var_f var_a).
  intros J g M ur dr br dh db na nb m mm size shift first second.
  pose(step:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
  pose proof(m _ orig)as old;rewrite ArithmeticFusedPathDeclarationApplicationSource.fields_ren in old.
  pose proof(m _ body)as fixed;cbn[rename_formula]in fixed;rewrite ArithmeticArgumentPruning.unary_rename in fixed.
  exact(S.codomain J(rename_parameters g Q)(O.rename_parameters g F)(rn g T)(rn g A)(rn g(ArithmeticFusedPathDeclarationAllocation.wide v))(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D)(rn g C)M(rn g j)(rn g f)(rn g a)(rn g U)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g hc)(rn g ha)ur dr br dh db na nb(rn g g0)step mm size old first second fixed(at_domain J g M dr dh na m mm size first)). }
 eapply ArithmeticFactTransport.transport;[|exact typed];eqs.
Qed.
Definition sort_grammar G W B g (shape:derives G(Eq B(srt g)))(size:derives G(Le B W)):derives G(pure W B).
Proof.
 pose proof(renaming _ _ Datatypes.S shape)as lit;cbn[rename_formula]in lit;rewrite ArithmeticArgumentPruning.unary_rename in lit.
 pose proof(renaming _ _ Datatypes.S size)as bound.
 apply all_intro,imp_intro,imp_intro. eapply ArithmeticBinderSkeletonSyntax.member_eq;[do 2 apply under;apply symmetry;exact lit|].
 eapply(ArithmeticBinderSkeletonGrammar.leaf_member _ (shift_term W)_ false(shift_term g));[apply here|].
 do 2 apply under. eapply left_equality;[exact lit|eapply transitive;[exact bound|apply ArithmeticFusedPathDeclarationTreeReadLeaves.capacity]].
Qed.
Theorem pure_domain G Q F T A v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg g0
 (b:H.basis G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C)(sm:derives G(cfg Q K T1 A1 v r))(n:derives G(Eq(r 0)(root 0)))(u:derives G(Eq(r 2)(root 3)))
 (fund:derives G(pay Q(dst F T A)))(fq:derives G(frame q))(bounds:derives G(V.observer q v))
 (orig:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(rawf:derives G(raw Q(s 2)(s 3)f fl))(rawa:derives G(raw Q(s 2)(s 3)a ar))
 (seen:derives G(ret Q(s 0)fl ar(s 7)(s 8)w))(var_f:derives G(Eq f(var name)))(var_a:derives G(Eq a(var arg)))(end0:derives G(Eq(s 5)(srt g0)))
 (fit:derives G(Le j(ArithmeticTypingRowDescent.carrier Q)))(ku:derives G(pure(normal_bound Q)U)):derives G(ty(dst F T A)(s 0)D(s 8)(srt g0)).
Proof.
 pose(mq:=and_left _ _ _ (H.ready b)). pose(body:=rigid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq var_a end0 orig).
 pose(formed:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ orig))))).
 pose(size:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[Succ(Succ(s 0));binary GExtend(s 1)U;B;srt d]2 formed).
 pose(kb:=sort_grammar _ _ _ _ body size).
 pose(target:=ArithmeticFusedPathDeclarationTreeApplication.application G Q F T A v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg b sm n u fund fq bounds orig rawf rawa seen var_f var_a fit ku kb).
 pose(phys:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (H.physical b))))))).
 pose(value:=symmetry _ _ _ (ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mq phys end0)).
 eapply ArithmeticFactTransport.transport;[|exact target];eqs.
Qed.
End ArithmeticFusedPathDeclarationSortedNeutral.
Print Assumptions ArithmeticFusedPathDeclarationSortedNeutral.application.
Print Assumptions ArithmeticFusedPathDeclarationSortedNeutral.pure_domain.
