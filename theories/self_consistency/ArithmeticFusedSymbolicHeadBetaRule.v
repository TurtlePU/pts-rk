(** Complete the head-strip induction's root-beta clause at the supplied
    original observer, including identity, kept application and fired beta. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalizedFacts ArithmeticSuperdevelopmentTriangleNode ArithmeticWeakTargetModelRecovery
 ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadOperations ArithmeticFusedSymbolicHeadOriginal ArithmeticFusedSymbolicHeadRootBeta ArithmeticFusedSymbolicHeadAppView
 ArithmeticFusedSymbolicHeadFunction ArithmeticFusedSymbolicHeadResidual ArithmeticGuardedWeakStripBranches ArithmeticGuardedWeakStripClock ArithmeticGuardedSubstitutionSweep ArithmeticCallBounds.
Module ArithmeticFusedSymbolicHeadBetaRule.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation ready:=ArithmeticFusedSymbolicHeadStore.ready. Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step.
Local Abbreviation action:=ArithmeticFusedSymbolicHeadStore.action. Local Abbreviation after:=ArithmeticFusedSymbolicHeadResidual.result.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation cert:=(binary SContract).
Local Abbreviation pRen:=ArithmeticFusedSymbolicHeadStore.ren. Local Abbreviation shape:=ArithmeticFusedSymbolicHeadRootBeta.shape.
Local Ltac transport m H out:=pose proof (m _ H) as out;unfold shape,action in out;rewrite ?ArithmeticFusedSymbolicHeadStore.ready_ren,?ArithmeticFusedSymbolicHeadOperations.step_ren,
 ?ArithmeticWeakTargetModelRecovery.weak_rename,?ArithmeticNormalizedFacts.fact_rename,?ArithmeticGuardedSubstitutionSweep.raw_ren in out;cbn [rename_formula rename_term] in out;rewrite ?binary_rename in out.
Definition kept G b p n A B a d e u F v (M:derives G (ready b p))(width:derives G (Le(Add n u)b))(dc:derives G (Le(cert d e)b))
 (old:derives G (action p n (app(lam A B)a)(cert d e)u))(whole:derives G (step p n (app(lam A B)a)(app F v)))
 (op:derives G (step p n (lam A B)F))(arg:derives G (step p n a v))
 (orig:derives G (raw(p 1)(p 3)B a u))(sd:derives G (shape p d))(se:derives G (shape p e)):
 derives G (after p n (cert d e)u (app F v)).
Proof.
 eapply (ArithmeticFusedSymbolicHeadAppView.lambda G b p n A B F _ M op);intros J h m C D eq fn.
 rewrite ArithmeticFusedSymbolicHeadResidual.result_ren,!binary_rename.
 pose (E:=binary_equal J TApp _ _ _ _ eq (eq_reflexivity J (rn h v))).
 eapply (ArithmeticFusedSymbolicHeadAppView.output _ _ _ _ _ _ _ (symmetry _ _ _ E)).
 transport m M mm;transport m width ww;transport m dc dd;transport m old ow;transport m whole ed;transport m arg ar;transport m orig ou;transport m sd d0;transport m se e0.
 eapply (ArithmeticFusedSymbolicHeadRootBeta.retained J (rn h b)(pRen h p) (rn h n)(rn h A)(rn h B)C D(rn h a)(rn h v)(rn h d)(rn h e)(rn h u) mm ww dd ow _ fn ar ou d0 e0).
 Unshelve. eapply ArithmeticSuperdevelopmentTriangleNode.output;[exact E|exact ed].
Qed.
Theorem stable G b p n A B a d e u x (M:derives G (ready b p))(width:derives G (Le(Add n u)b))(dc:derives G (Le(cert d e)b))
 (old:derives G (action p n (app(lam A B)a)(cert d e)u))(whole:derives G (step p n (app(lam A B)a)x))
 (orig:derives G (raw(p 1)(p 3)B a u))(sd:derives G (shape p d))(se:derives G (shape p e)):derives G (after p n (cert d e)u x).
Proof.
 eapply (ArithmeticFusedSymbolicHeadAppView.eliminate G b p n (lam A B)a x _ M whole);[intros J h m eq|intros J h m F v eq op arg|intros J h m C D v op arg sub].
 all:rewrite ArithmeticFusedSymbolicHeadResidual.result_ren,binary_rename;
 transport m M mm;transport m width ww;transport m old ow.
 - rewrite binary_rename in eq;eapply (ArithmeticFusedSymbolicHeadAppView.output _ _ _ _ _ _ _ eq);exact (ArithmeticFusedSymbolicHeadFunction.identity _ _ _ _ _ _ _ mm ww ow).
 - eapply (ArithmeticFusedSymbolicHeadAppView.output _ _ _ _ _ _ _ eq);rewrite binary_rename in op.
   transport m dc dd;transport m whole ed;transport m orig ou;transport m sd d0;transport m se e0.
   eapply (kept _ _ _ _ _ _ _ _ _ _ _ _ mm ww dd ow _ op arg ou d0 e0).
   Unshelve. eapply ArithmeticSuperdevelopmentTriangleNode.output;[apply symmetry;exact eq|exact ed].
 - rewrite binary_rename in op;transport m whole ed;transport m orig ou.
   exact (ArithmeticFusedSymbolicHeadRootBeta.fired _ _ _ _ _ _ _ _ _ _ _ _ _ mm ww ow ed op arg ou sub).
Qed.
Theorem rule:ArithmeticGuardedWeakStripBranches.beta_rule.
Proof.
 intros G p n A B a d e u x tables sd se _ sb sa sub _ inp.
 pose (M:=ArithmeticFusedSymbolicHeadOriginal.observer _ _ tables).
 pose (dc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ inp))).
 pose (old:=ArithmeticFusedSymbolicHeadOriginal.weak _ _ _ _ _ _ _ tables inp).
 pose (orig:=ArithmeticFusedSymbolicHeadOriginal.beta_raw _ _ _ _ _ _ _ _ _ tables inp sb sa sub).
 eapply (stable G (p 6)p n A B a d e u x M (and_left _ _ _ (and_right _ _ _ inp))dc old (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ inp)))) orig).
 - eapply ArithmeticFusedSymbolicHeadOriginal.normal_shape;[exact tables|exact sd|eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact dc]].
 - eapply ArithmeticFusedSymbolicHeadOriginal.normal_shape;[exact tables|exact se|eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact dc]].
Qed.
End ArithmeticFusedSymbolicHeadBetaRule.
Print Assumptions ArithmeticFusedSymbolicHeadBetaRule.rule.
