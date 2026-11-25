(** Use the counted product obtained at the selected firing in the actual
    classifier history. The unused suffix and both source component costs
    are charged to the same original readback script. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicResidualProduct ArithmeticGuardedHeadStorePath
 ArithmeticFusedSymbolicRoundExposure ArithmeticGreedyProductProjection ArithmeticProjectedRawInput ArithmeticBoundedDigits ArithmeticNormalHistorySyntax
 ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicFiringExposure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation projected:=ArithmeticGreedyProductProjection.projected.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation exp0:=ArithmeticFusedSymbolicResidualProduct.exposed. Local Abbreviation advanced:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation head x:=(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ x).
Local Abbreviation left x:=(ArithmeticFusedSymbolicResidualProduct.left_count _ _ _ _ _ _ _ x).
Local Abbreviation right x:=(ArithmeticFusedSymbolicResidualProduct.right_count _ _ _ _ _ _ _ x).
Definition at_product G q n B v old new U V d z l L (edge:advanced G n B v old new)(original:exp0 G n old new U V d)
 (mq:derives G (frame q))(fit:derives G (Le (head original)l))(sweep:derives G (hist(q 0)(q 5)n new z l L)) Z
 (go:forall J f,ext G J f->forall j a b,derives J (Le j(rn f l))->derives J (Le (rn f l)(Add(rn f(head original)) j))->
 derives J (Le (Add (rn f l)(Add(rn f(left original))(rn f(right original))))(Add(rn f d)j))->
 derives J (digit(rn f L)(Succ(rn f(q 0)))j(pi a b))->derives J (projected(rn f(q 0))(rn f(q 5))(rn f n)a b (rn f z)j)->derives J (rename_formula f Z)):derives G Z.
Proof.
 destruct original as [M N P S R T H D chain a b k i h total head0 a0 b0 A C j endpoint price lhs rhs].
 destruct endpoint as [raw rawT super superT norm normT heads headT mr ms mn mh paid development residual].
 destruct edge as [raw0 tab0 mr0 sub0 super0 obs0 edges0 md0 me0 e0 so sn].
 eapply (ArithmeticFusedSymbolicRoundExposure.expose G q raw rawT norm normT heads headT n new z l L j A C _ mq mr mn mh sn fit residual sweep).
 intros J f m r c t idx budget dig proj;eapply (go J f m r c t idx budget);[|exact dig|exact proj].
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact budget|].
 pose (X:=Add(rn f i)(rn f h));pose (J0:=rn f j).
 eapply left_equality;[|apply ArithmeticAdditionOrder.left_monotone;exact (m _ price)].
 eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 eapply transitivity;[apply addition;[apply eq_reflexivity|apply ArithmeticAdditionOrder.commutative]|apply symmetry,ArithmeticAdditionAssociativity.associative].
Qed.
End ArithmeticFusedSymbolicFiringExposure.
Print Assumptions ArithmeticFusedSymbolicFiringExposure.at_product.
