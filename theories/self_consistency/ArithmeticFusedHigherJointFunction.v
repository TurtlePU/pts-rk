(** A normalized terminal lambda keeps the normal body seen at firing for
    every history length. The annotation is recovered from terminal typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticTypedLambdaBody
 ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile ArithmeticParallelNormalEndpoint ArithmeticFusedZeroHead
 ArithmeticBinaryConstructors ArithmeticCapturedArgumentEndpoint ArithmeticFusedSymbolicPlateauSweep ArithmeticFusedSymbolicFixedHistory ArithmeticGreedyProductProjection.
Module ArithmeticFusedHigherJointFunction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Ltac lift m h law name:=pose proof (m _ h) as name;rewrite law in name.
Definition projected G P p n D A B t F a b k L (mp:derives G (conditions P))(pm:derives G (frame p))
 (body:derives G (nf P (Succ n)t))(h:derives G (hist (p 0)(p 5)(Succ n)t b k L))(ended:derives G (Eq F(lam a b)))
 (nt:derives G (nf P n F))(typed:derives G (ty P n D F (pi A B))):derives G (Eq F (lam A t)).
Proof.
 pose (fixed:=ArithmeticParallelNormalEndpoint.from_normal G P p (Succ n)t b k mp pm body (ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ _ h)).
 assert (nlam:derives G (nf P n (lam a b))) by (eapply ArithmeticFactTransport.transport;[|exact nt];repeat first [split|apply eq_reflexivity|exact ended|exact tt]).
 assert (ty0:derives G (ty P n D (lam a b)(pi A B))) by (eapply ArithmeticFactTransport.transport;[|exact typed];repeat first [split|apply eq_reflexivity|exact ended|exact tt]).
 pose (kids:=ArithmeticFusedZeroHead.children G P ArithmeticBinaryConstructors.LamNode n a b mp nlam).
 pose (T:=ArithmeticTypedLambdaBody.body G _ _ _ _ n D a b A B (normal_model _ _ mp)(and_left _ _ _ kids) ty0).
 eapply transitivity;[exact ended|apply ArithmeticBinaryConstructors.binary_equal;[exact (and_left _ _ _ T)|exact fixed]].
Defined.
Definition at_history G P p n D A B ann t F k L (mp:derives G (conditions P))(pm:derives G (frame p))
 (body:derives G (nf P (Succ n)t))(h:derives G (hist (p 0)(p 5)n (lam ann t)F k L))
 (nt:derives G (nf P n F))(typed:derives G (ty P n D F (pi A B))):derives G (Eq F (lam A t)).
Proof.
 pose (root:=ArithmeticFusedSymbolicFixedHistory.project true G p n ann t F k L pm h).
 eapply (ArithmeticGreedyProductProjection.Binder.open_projected TLam);[exact root|];intros J f a b I K m seen;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 lift m mp conditions_rename mj;lift m pm frame_rename pj;lift m body ArithmeticHereditaryNormalSyntax.normal_rename nb;lift m nt ArithmeticHereditaryNormalSyntax.normal_rename n0.
 lift m typed ArithmeticTypedEnvironmentSyntax.typing_rename ty0;rewrite ArithmeticBinaryConstructors.binary_rename in ty0.
 eapply (projected J (rename_parameters f P)(ren f p)(rn f n)(rn f D)(rn f A)(rn f B)(rn f t)(rn f F)a b(rn f k)K);
 [exact mj|exact pj|exact nb|do 2 eapply and_right;exact seen|eapply and_left;exact seen|exact n0|exact ty0].
Qed.
Theorem pinned G P p n D A B f F ann t k (mp:derives G (conditions P))(pm:derives G (frame p))(run:derives G (pre (p 0)(p 5)n f F k))
 (head:derives G (Eq f(lam ann t)))(body:derives G (nf P (Succ n)t))(nt:derives G (nf P n F))(typed:derives G (ty P n D F (pi A B))):derives G (Eq F (lam A t)).
Proof.
 eapply (ArithmeticCapturedArgumentEndpoint.open_path G p n f F k);[exact run|];intros J g L m h;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 lift m mp conditions_rename mj;lift m pm frame_rename pj;lift m body ArithmeticHereditaryNormalSyntax.normal_rename nb;lift m nt ArithmeticHereditaryNormalSyntax.normal_rename n0.
 lift m typed ArithmeticTypedEnvironmentSyntax.typing_rename ty0;rewrite ArithmeticBinaryConstructors.binary_rename in ty0.
 pose proof (m _ head) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 eapply (at_history J (rename_parameters g P)(ren g p)(rn g n)(rn g D)(rn g A)(rn g B)(rn g ann)(rn g t)(rn g F)(rn g k)L mj pj nb);
 [exact (ArithmeticFusedSymbolicPlateauSweep.rename_history J (ren g p) _ _ _ _ _ _ _ eq (eq_reflexivity _ _) h)|exact n0|exact ty0].
Qed.
End ArithmeticFusedHigherJointFunction.
Print Assumptions ArithmeticFusedHigherJointFunction.pinned.
