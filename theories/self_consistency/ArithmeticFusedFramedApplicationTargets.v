(** Type the actual rank-zero images of the function, operand and result
    classifier in the shared destination. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup
 ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticJointApplicationAssembly ArithmeticFusedZeroHead
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameActions ArithmeticFusedZeroStructuralInputs
 ArithmeticFusedSpineBinder ArithmeticFusedCompactVariableOrigin ArithmeticFusedIndexedFormationChildren ArithmeticFusedFramedApplicationNames.
Module ArithmeticFusedFramedApplicationTargets.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation terminal:=ArithmeticFusedZeroFrameSyntax.terminal. Local Abbreviation dst:=ArithmeticFusedZeroFrameSyntax.destination.
Local Abbreviation src:=ArithmeticFusedZeroFrameSyntax.origin. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation res:=ArithmeticFusedZeroFrameSyntax.result. Local Abbreviation sort:=(unary TSort). Local Abbreviation pi:=(binary TPi).
Local Abbreviation scene G F0 v f:=(ArithmeticFusedZeroStructuralInputs.context G F0 v ArithmeticFusedZeroStructuralInputs.Application f).
Local Abbreviation input:=ArithmeticFusedZeroStructuralInputs.source. Local Abbreviation fixed:=ArithmeticFusedZeroStructuralInputs.fixed.
Definition function G F0 v f (c:scene G F0 v f):
 derives G (res F0 (f 0) (f 1) (f 4) (pi (f 2) (f 3)) (v 12) (v 13) (v 14)).
Proof.
 eapply ArithmeticFusedZeroFrameActions.use;[exact (ArithmeticFusedZeroStructuralInputs.small c)|
   exact (input c ArithmeticFusedZeroStructuralInputs.FunctionIH)|exact (ArithmeticFusedZeroStructuralInputs.frame c)|].
 exact (ArithmeticFusedZeroHead.first _ _ ArithmeticBinaryConstructors.AppNode _ _ _ (fixed c ArithmeticFusedZeroFrameLeaves.terminal_model)
     (input c ArithmeticFusedZeroStructuralInputs.ParentNormal)).
Defined.
Definition operands G F0 v f F U X Z V (c:scene G F0 v f)
 (rf:derives G (replaced (terminal F0) Zero (v 12) (v 14) (f 4) F))
 (ru:derives G (replaced (terminal F0) Zero (v 12) (v 14) (f 5) U))
 (rv:derives G (replaced (terminal F0) Zero (v 12) (v 14) (f 6) V))
 (rp:derives G (replaced (terminal F0) Zero (v 12) (v 14) (pi (f 2) (f 3)) (pi X Z))):
 derives G (And (typed (dst F0) (v 12) (v 13) F (pi X Z))
 (And (typed (dst F0) (v 12) (v 13) U X) (typed (dst F0) (v 12) (v 13) V (sort (f 9))))).
Proof.
 pose (model:=fixed c ArithmeticFusedZeroFrameLeaves.terminal_model).
 apply and_intro;[exact (ArithmeticFusedFramedApplicationNames.named G F0 v _ _ _ _ _ _ model rf rp (function G F0 v f c))|].
 apply and_intro.
 - pose (ra:=ArithmeticFusedSpineBinder.annotation G (terminal F0) false Zero (v 12) (v 14) (f 2) (f 3) X Z model rp).
   apply (ArithmeticFusedFramedApplicationNames.named G F0 v (f 0) (f 1) (f 5) (f 2) U X model ru ra).
   eapply ArithmeticFusedZeroFrameActions.use;[exact (ArithmeticFusedZeroStructuralInputs.small c)|
    exact (input c ArithmeticFusedZeroStructuralInputs.ArgumentIH)|exact (ArithmeticFusedZeroStructuralInputs.frame c)|].
   exact (ArithmeticFusedZeroHead.second _ _ ArithmeticBinaryConstructors.AppNode _ _ _ model
     (input c ArithmeticFusedZeroStructuralInputs.ParentNormal)).
 - assert (old:derives G (res F0 (f 0) (f 1) (f 6) (sort (f 9)) (v 12) (v 13) (v 14))).
   { eapply ArithmeticFusedZeroFrameActions.use;[exact (ArithmeticFusedZeroStructuralInputs.small c)|
    exact (input c ArithmeticFusedZeroStructuralInputs.ComputedIH)|exact (ArithmeticFusedZeroStructuralInputs.frame c)|].
   exact (ArithmeticJointApplicationAssembly.normal_fact G (src F0) (terminal F0) ArithmeticNormalizedProgram.Normal _
     (fixed c ArithmeticFusedZeroFrameLeaves.origin_model) model (fixed c ArithmeticFusedZeroFrameLeaves.source_syntax)
     (fixed c ArithmeticFusedZeroFrameLeaves.source_normal) (input c ArithmeticFusedZeroStructuralInputs.ComputedNormal)). }
   exact (and_right _ _ _ (and_right _ _ _ (ArithmeticFusedIndexedFormationChildren.named_sort G F0 (f 0) (f 1) (v 12) (v 13) (v 14) (f 6) (f 9) V model rv old))).
Defined.
End ArithmeticFusedFramedApplicationTargets.
Print Assumptions ArithmeticFusedFramedApplicationTargets.operands.
