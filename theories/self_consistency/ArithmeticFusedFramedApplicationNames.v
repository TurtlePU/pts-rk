(** Determine the hidden classifier of the computed head and type both
    operands at the actual replacement images. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticDomainSyntax
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedReturnedClassifier ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroFrameRules
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameProvider ArithmeticFusedIndexedFormationOutputs.
Module ArithmeticFusedFramedApplicationNames.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi).
Local Abbreviation terminal:=ArithmeticFusedZeroFrameSyntax.terminal. Local Abbreviation dst:=ArithmeticFusedZeroFrameSyntax.destination.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation res:=ArithmeticFusedZeroFrameSyntax.result.
Definition named G F0 (v:nat->term) k C t A u V (m:derives G (conditions (terminal F0)))
 (rr:derives G (replaced (terminal F0) Zero (v 12) (v 14) t u))
 (rc:derives G (replaced (terminal F0) Zero (v 12) (v 14) A V))
 (out:derives G (res F0 k C t A (v 12) (v 13) (v 14))):
 derives G (typed (dst F0) (v 12) (v 13) u V).
Proof.
 eapply (ArithmeticFusedZeroFrameWitnesses.pair G F0 v k C t A);[exact out|].
 intros H f mv y Z point;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 pose proof (mv _ m) as mh;rewrite conditions_rename in mh.
 pose proof (mv _ rr) as row;rewrite replaced_rename in row. pose proof (mv _ rc) as cls;rewrite replaced_rename in cls.
 eapply ArithmeticFusedReturnedClassifier.exact_point;[exact mh|exact point|exact row|exact cls].
Defined.
Definition product G F0 (v:nat->term) k C t A B goal (m:derives G (conditions (terminal F0)))
 (out:derives G (res F0 k C t (pi A B) (v 12) (v 13) (v 14)))
 (next:forall H f,move G H f->forall X Z,
   derives H (replaced (rename_parameters f (terminal F0)) Zero (rn f (v 12)) (rn f (v 14)) (pi (rn f A) (rn f B)) (pi X Z))->
   derives H (rename_formula f goal)):
 derives G goal.
Proof.
 eapply (ArithmeticFusedZeroFrameWitnesses.pair G F0 v k C t (pi A B));[exact out|].
 intros H f mv y V point. rewrite ArithmeticBinaryConstructors.binary_rename in point.
 pose proof (mv _ m) as mh;rewrite conditions_rename in mh.
 eapply (ArithmeticFusedIndexedFormationOutputs.split H (rename_parameters f (terminal F0)) false Zero (rn f (v 12)) (rn f (v 14))
 (rn f A) (rn f B) V _ mh (and_left _ _ _ (and_right _ _ _ point))).
 intros J g lift X Z eq row. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (next J (fun i=>g (f i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ mv lift) X Z).
 rewrite !ArithmeticEquality.rename_term_comp in row.
 assert (ren:rename_parameters g (rename_parameters f (terminal F0))=rename_parameters (fun i=>g (f i)) (terminal F0)).
 { unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro z;apply ArithmeticEquality.rename_term_comp. }
 rewrite ren in row;exact row.
Defined.
End ArithmeticFusedFramedApplicationNames.
Print Assumptions ArithmeticFusedFramedApplicationNames.named.
Print Assumptions ArithmeticFusedFramedApplicationNames.product.
