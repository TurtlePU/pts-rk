(** All signed neutral operands at the captured high position receive
    classifier requests from its authentic variable, prefix and offset. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerProgram ArithmeticFusedSelectedIndexedAccepted ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationNeutralLicense ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedSelectedIndexedNeutralSigned ArithmeticFusedSelectedIndexedWorker ArithmeticFusedSelectedIndexedWorkerPrice ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedHighPrice.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis.
Local Abbreviation op:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation charges:=ArithmeticFusedSelectedIndexedNeutralSigned.charges.
Theorem neutral G Q F T A v r p q root s D C V class sort S R W B (X:=Settings(dst F T A)S R W B)
 (held:basis G Q F T A(wide v)v r p q root s D C)(hit:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V))(rigid:derives G(Not(shape true(s 3)))):
 charges G X(s 0)(s 2)(s 1)D class sort(s 3)V(r 8).
Proof.
 intros J f chart l h a z m;intros K k P w y label d oh th g fl more zero ctx depth cut operand.
 pose(fk:=fun i=>k(f i));pose(merged:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose(physical:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ merged held);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in physical.
 pose proof(merged _ hit)as point;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in point.
 pose proof(merged _ rigid)as no;cbn[Not rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no.
 change(w 3=rn k(rn f(s 0)))in depth;change(w 4=rn k(rn f(s 2)))in cut;change(w 1=rn k(rn f(s 1)))in ctx;change(w 5=rn k(rn f(s 3)))in operand.
 change(w 0=Succ(rn k(rn f(s 0))))in zero;rewrite rename_term_comp in depth,cut,ctx,operand,zero.
 change(ArithmeticFusedSelectedIndexedAccepted.license K(ren k(ren f X))(rn k chart)P w(rn k(rn f D))(rn k(rn f V))
   (rn k(ArithmeticCheckerProgram.unary StructuralCodes.TSort (rn f sort)))y label d oh th g fl).
 rewrite ren_comp,!rename_term_comp.
 eapply(ArithmeticFusedPathDeclarationNeutralLicense.license K(rename_parameters fk Q)(op fk F)(rn fk T)(rn fk A)(rn fk v)(rr fk r)(rr fk p)(rr fk q)(rr fk root)(rr fk s)
 (rn fk D)(rn fk C)(rn fk V)(op fk S)(rn fk R)(rn fk W)(rn fk B)(rn k chart)P w _ y label d oh th g fl physical point);
 [exact depth|exact cut|exact ctx|exact operand|rewrite zero,depth;apply eq_reflexivity|rewrite operand;exact no].
Qed.
End ArithmeticFusedSelectedIndexedHighPrice.
Print Assumptions ArithmeticFusedSelectedIndexedHighPrice.neutral.
