(** A registered sweep or an arbitrary genuine offset of a literal
    lambda still has a lambda at its root, independently of body grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticTreeDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedOccurrenceCopyHead ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticLiftedPassConstructors ArithmeticOffsetShiftProgram ArithmeticOffsetShiftNodeView
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedLambdaFlow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation lam:=(binary TLam).
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Definition open_head G t X (H:derives G(shape true t))
 (go:forall J f A B,ext G J f->derives J(Eq(rn f t)(lam A B))->derives J(rename_formula f X)):derives G X.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact H];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun k=>2+k)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Definition swept_lambda G p n A B l u a (M:derives G(ArithmeticLiftedPassConstructors.tables p))(E:derives G(ArithmeticLiftedPassConstructors.seen p n(lam A B)l u a)):derives G(shape true u).
Proof.
 eapply(ArithmeticLiftedPassCases.invert G p n(lam A B)l u a _ M E);intros J f m k s en et el eu ea data;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename in et.
 destruct k as [[]|[]|z|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact eu.
Qed.
Theorem sweep G p n t l u a (M:derives G(ArithmeticLiftedPassConstructors.tables p))(E:derives G(ArithmeticLiftedPassConstructors.seen p n t l u a))(L:derives G(shape true t)):derives G(shape true u).
Proof.
 eapply(open_head G t _ L);intros J f A B m eq;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose proof(m _ M)as mm;unfold ArithmeticLiftedPassConstructors.tables in mm;rewrite ArithmeticLiftedPassProgram.model_ren in mm.
 pose proof(m _ E)as edge;unfold ArithmeticLiftedPassConstructors.seen in edge;rewrite ArithmeticLiftedPassProgram.fact_ren in edge.
 eapply(swept_lambda J(ren f p)(rn f n)A B(rn f l)(rn f u)(rn f a)mm).
 eapply ArithmeticFactTransport.transport;[|exact edge];repeat first[split|exact eq|apply eq_reflexivity|exact tt].
Qed.
Theorem offset G W R U k a t u (M:derives G(ArithmeticOffsetShiftProgram.model W R(Succ W)U(Succ W)))(E:derives G(ArithmeticOffsetShiftProgram.fact U(Succ W)k a t u))(L:derives G(shape true t)):derives G(shape true u).
Proof.
 eapply(open_head G t _ L);intros J f A B m eq;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose proof(m _ M)as mm;rewrite ArithmeticOffsetShiftProgram.model_rename in mm.
 pose proof(m _ E)as op;rewrite ArithmeticOffsetShiftProgram.fact_rename in op.
 assert(lit:derives J(ArithmeticOffsetShiftProgram.fact(rn f U)(Succ(rn f W))(rn f k)(rn f a)(lam A B)(rn f u))).
 {eapply ArithmeticFactTransport.transport;[|exact op];repeat first[split|exact eq|apply eq_reflexivity|exact tt]. }
 pose(view:=ArithmeticOffsetShiftNodeView.node_view J LamNode(rn f W)(rn f R)(Succ(rn f W))(rn f U)(rn f k)(rn f a)A B(rn f u)mm lit).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact view];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;eapply and_left;apply here.
Qed.
End ArithmeticDevelopedLambdaFlow.
Print Assumptions ArithmeticDevelopedLambdaFlow.sweep.
Print Assumptions ArithmeticDevelopedLambdaFlow.offset.
