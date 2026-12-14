(** A lambda whose body is already normal retains that body at the last
    sweep, even if its annotation changes. Its final typing identifies
    the updated annotation with the domain of the literal source call. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticTypedLambdaBody
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeAgreement ArithmeticParallelPassNodeView
 ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticFusedOuterPassLeaves ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedHigherSweepFunction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Definition pinned G P p n D A B f F ann t (mp:derives G (conditions P))(pm:derives G (frame p))(run:derives G (actual p n f F))
 (src:derives G (Eq f(lam ann t)))(body:derives G (nf P (Succ n)t))(nt:derives G (nf P n F))(typed:derives G (ty P n D F (pi A B))):derives G (Eq F (lam A t)).
Proof.
 pose (o:=ArithmeticParallelPassNodeAgreement.input G p n f (lam ann t) F src (or_right _ _ _ run)).
 eapply (ArithmeticParallelPassNodeAgreement.open_view G p ArithmeticBinaryConstructors.LamNode n ann t F);
 [exact (ArithmeticParallelPassNodeView.node G p ArithmeticBinaryConstructors.LamNode n ann t F pm o)|].
 intros J g m a b view;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof (m _ mp) as mm;rewrite conditions_rename in mm;pose proof (m _ pm) as m0;rewrite frame_rename in m0.
 pose proof (m _ nt) as n0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in n0.
 pose proof (m _ body) as nb;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nb.
 pose proof (m _ typed) as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in ty0.
 pose (hd:=and_right _ _ _ (and_right _ _ _ view)).
 pose (eb:=ArithmeticFusedOuterPassLeaves.fix_normal J _ _ _ _ _ mm m0 nb (and_left _ _ _ (and_right _ _ _ view))).
 assert (nlam:derives J (nf (rename_parameters g P)(rn g n)(lam a b))) by (eapply ArithmeticFactTransport.transport;[|exact n0];repeat first [split|apply eq_reflexivity|exact hd|exact tt]).
 assert (type0:derives J (ty (rename_parameters g P)(rn g n)(rn g D)(lam a b)(pi (rn g A)(rn g B)))) by (eapply ArithmeticFactTransport.transport;[|exact ty0];repeat first [split|apply eq_reflexivity|exact hd|exact tt]).
 pose (kids:=ArithmeticFusedZeroHead.children J _ ArithmeticBinaryConstructors.LamNode (rn g n)a b mm nlam).
 pose (T:=ArithmeticTypedLambdaBody.body J _ _ _ _ (rn g n)(rn g D)a b (rn g A)(rn g B)(normal_model _ _ mm)(and_left _ _ _ kids)type0).
 eapply transitivity;[exact hd|apply ArithmeticBinaryConstructors.binary_equal;[exact (and_left _ _ _ T)|apply symmetry;exact eb]].
Qed.
End ArithmeticFusedHigherSweepFunction.
Print Assumptions ArithmeticFusedHigherSweepFunction.pinned.
