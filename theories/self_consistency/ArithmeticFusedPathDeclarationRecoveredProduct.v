(** A selected operator is product-typed at its actual application.
    This recovers the physical operand's product classifier even when
    the operand is neutral. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticFactTransport
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedPathDeclarationSelectedSpine ArithmeticFusedPathDeclarationProductTransport
 ArithmeticFusedPathDeclarationSelectedProduct ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationHead
 ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetOperations ArithmeticOffsetShiftNodeView
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticSourceModelWitnesses ArithmeticTypedSourcePackets ArithmeticOriginalApplicationOccurrences.
Module ArithmeticFusedPathDeclarationRecoveredProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition is_product t:=ArithmeticBoundedQuantifierBlocks.exists_block 2 t(Eq(up 2 t)(pi(Var 1)(Var 0))).
Lemma product_ren t f:rename_formula f(is_product t)=is_product(rn f t).
Proof. unfold is_product;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition put G t A B(h:derives G(Eq t(pi A B))):derives G(is_product t).
Proof.
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun q=>match q with 0=>B|_=>A end)).
 - intros [|[|q]] b;try lia;eapply right_equality;[apply symmetry;exact h|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|apply symmetry;exact h|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound].
 - cbn[subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,ArithmeticLocalAssignments.assign_up;exact h.
Qed.
Definition open0 G t X(h:derives G(is_product t))(go:forall J f A B,mv G J f->derives J(Eq(rn f t)(pi A B))->derives J(rename_formula f X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact h];unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>2+i)(Var 1)(Var 0)(ArithmeticSourceModelWitnesses.under_block 2 G t _));apply here. Qed.
Definition reflect G F k d t u (mf:derives G(cond F))(op:derives G(off F k d t u))(hu:derives G(is_product u)):derives G(is_product t).
Proof.
 eapply(open0 _ _ _ hu);intros J f A B m e;rewrite product_ren.
 pose proof(m _ op)as move;rewrite ArithmeticTypingOffsetOrigin.offset_rename in move.
 assert(mv0:derives J(off(O.rename_parameters f F)(rn f k)(rn f d)(rn f t)(pi A B)))by(eapply ArithmeticFactTransport.transport;[|exact move];eqs).
 pose proof(m _ mf)as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 eapply(ArithmeticFusedPathDeclarationProductTransport.reflect _ _ _ _ _ _ _ _ mm mv0);intros K g U V more shape _ _;rewrite product_ren;exact(put _ _ _ _ shape).
Qed.
Definition preserve G F k d t u (mf:derives G(cond F))(op:derives G(off F k d t u))(ht:derives G(is_product t)):derives G(is_product u).
Proof.
 eapply(open0 _ _ _ ht);intros J f A B m e;rewrite product_ren.
 pose proof(m _ op)as move;rewrite ArithmeticTypingOffsetOrigin.offset_rename in move.
 assert(mv0:derives J(off(O.rename_parameters f F)(rn f k)(rn f d)(pi A B)(rn f u)))by(eapply ArithmeticFactTransport.transport;[|exact move];eqs).
 pose proof(m _ mf)as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticOffsetShiftNodeView.node_view J ArithmeticBinaryConstructors.PiNode _ _ _ _ (rn f k)(rn f d)A B(rn f u)(ArithmeticTypingOffsetOperations.offset_model _ _ mm)mv0)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite product_ren;eapply put;eapply and_left;apply here.
Qed.
Theorem selected G Q F T A v r p q root s D C V0 P R W B d N E f x U o c (X:=Settings(dst F T A)P R W B)
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(hit:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (mx:derives G(ready X))(ctx:derives G(pre(prefixes X)(Succ(s 0))(s 1)d E))(depth:derives G(Eq(Add(Succ(s 0))d)N))
 (origin:derives G(orig X N E f x U o))(head:derives G(Eq f(var c)))(chosen:derives G(num(obs X)c(Add(s 2)d))):derives G(is_product V0).
Proof.
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (H.ready base))))).
 pose(mp:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mx)))).
 eapply(ArithmeticFusedPathDeclarationSelectedSpine.through _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base hit mx ctx depth origin head chosen).
 intros J z Y m _ _ first second last;rewrite product_ren.
 pose proof(m _ mf)as m0;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m0. pose proof(m _ mp)as m1;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m1.
 exact(preserve _ _ _ _ _ _ m0 second(reflect _ _ _ _ _ _ m0 first(reflect _ _ _ _ _ _ m1 last(put _ _ _ _ (eq_reflexivity _ _))))).
Qed.
Definition with_receipt G Q F T A v r p q root s D C V0 Z
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(hit:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(actual:derives G(is_product V0))
 (use:forall J f L B,mv G J f->derives J(Eq(rn f V0)(pi L B))->derives J(ArithmeticFusedPathDeclarationProductReceipt.receipt
 (dst(O.rename_parameters f F)(rn f T)(rn f A))(rn f(s 0))(rn f(s 2))(rn f(s 1))(rn f D)L B(rn f(r 7)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(open0 _ _ _ actual);intros J f L B m e;eapply(use J f L B m e).
 pose(b:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in b.
 pose proof(m _ hit)as h;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in h.
 exact(ArithmeticFusedPathDeclarationSelectedProduct.physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b h e).
Qed.
End ArithmeticFusedPathDeclarationRecoveredProduct.
Print Assumptions ArithmeticFusedPathDeclarationRecoveredProduct.selected.
Print Assumptions ArithmeticFusedPathDeclarationRecoveredProduct.with_receipt.
