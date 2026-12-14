(** A last-digit firing of lambda x. x t at a functional argument leaves
    the literal inner redex present. An endpoint check therefore needs
    genuine source-origin evidence to exclude such a firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedZeroHead ArithmeticBinaryConstructors
 ArithmeticFactTransport ArithmeticNormalInversion ArithmeticParallelPassObservation ArithmeticApplicationResidualCases ArithmeticGradedSourceRemainder
 ArithmeticFusedHigherSelectedBody.
Module ArithmeticFusedHigherSelectedDeadline.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Theorem last G P p q s n r z F V k x f a outer tail A b (mp:derives G (conditions P))(pm:derives G (frame p))
 (run:derives G (cap p q s n r z F V k x f a))(late:derives G (Eq k Zero))
 (old:derives G (Eq f(lam outer (app (var Zero)tail))))(functional:derives G (Eq V(lam A b))):derives G (Not (nf P n z)).
Proof.
 pose (suffix:=and_right _ _ _ (and_right _ _ _ run)).
 pose (ez:=ArithmeticGradedSourceRemainder.ends _ _ _ _ _ _ _ late (and_left _ _ _ suffix)).
 pose (ev:=ArithmeticGradedSourceRemainder.ends _ _ _ _ _ _ _ late (and_right _ _ _ (and_right _ _ _ suffix))).
 apply imp_intro;eapply ArithmeticFusedHigherSelectedBody.captured;[apply under;exact pm|apply under;exact run|apply under;exact old|].
 intros J g y move eq _. pose proof (move _ (here G (nf P n z))) as nz;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nz.
 pose proof (move _ (under _ _ _ mp)) as mm;rewrite conditions_rename in mm.
 pose proof (move _ (under _ _ _ functional)) as hd;cbn [rename_formula] in hd;rewrite binary_rename in hd.
 assert (redex:derives J (Eq (rn g z)(app (lam (rn g A)(rn g b)) y))).
 { eapply transitivity;[apply symmetry;exact (move _ (under _ _ _ ez))|eapply transitivity;[exact eq|apply binary_equal;[eapply transitivity;[exact (move _ (under _ _ _ ev))|exact hd]|apply eq_reflexivity]]]. }
 assert (bad:derives J (nf (rename_parameters g P)(rn g n)(app (lam (rn g A)(rn g b)) y))) by
 (eapply ArithmeticFactTransport.transport;[|exact nz];split;[apply eq_reflexivity|split;[exact redex|exact tt]]).
 eapply ArithmeticNormalInversion.atomic_no_lambda;[exact (normal_model _ _ mm)|exact (and_left _ _ _ (ArithmeticFusedZeroHead.children J _ AppNode _ _ _ mm bad))].
Qed.
End ArithmeticFusedHigherSelectedDeadline.
Print Assumptions ArithmeticFusedHigherSelectedDeadline.last.
