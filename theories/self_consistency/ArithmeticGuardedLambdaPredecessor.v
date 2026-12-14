(** A pass that changes a non-lambda into a lambda has an application at its
    source. Its two actual operand values force beta in the very same pass. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedBinders
 ArithmeticTypedApplication ArithmeticTypedShiftLambda ArithmeticFusedZeroFrameWitnesses ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticParallelPassFunctionality ArithmeticParallelPassNodeAgreement ArithmeticParallelPassNodeView.
Module ArithmeticGuardedLambdaPredecessor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation shape:=ArithmeticTypedShiftLambda.shape_equal.
Definition returning G p x y z (l:derives G (lam z))(e:derives G (effect p x y z)):derives G (beta p x y z).
Proof.
 eapply or_elim;[exact e| |apply here]. apply false_elim;eapply imp_elim;[apply ArithmeticTypedApplication.not_lambda|].
 eapply shape;[eapply and_right;apply here|apply under;exact l].
Defined.
Definition source G p n x y Z (m:derives G (frame p))(e:derives G (obs p n x y))(non:derives G (Not(lam x)))(out:derives G (lam y))
 (use:forall J f,mv G J f->forall a b,derives J (Eq (rn f x)(binary TApp a b))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticParallelPassFunctionality.split_obs G p n x y);[exact m|exact e| |].
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;exact non|]. eapply shape;[apply symmetry,here|apply under;exact out].
 - intros J f w node a b eq;destruct node.
   + pose proof (w _ m) as mm;rewrite frame_rename in mm. pose proof (w _ e) as pe;rewrite obs_rename in pe.
     pose (re:=ArithmeticParallelPassNodeAgreement.input _ _ _ _ _ _ eq pe).
     eapply (ArithmeticParallelPassNodeAgreement.open_view J (ren f p) PiNode);[eapply ArithmeticParallelPassNodeView.node;[exact mm|exact re]|].
     intros K g w1 l r d;apply false_elim;eapply imp_elim;[apply ArithmeticTypedBinders.product_not_lambda|].
     eapply shape;[exact (and_right _ _ _ (and_right _ _ _ d))|].
     pose proof (w _ out) as l1;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in l1;pose proof (w1 _ l1) as l2;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in l2;exact l2.
   + apply false_elim;pose proof (w _ non) as no;unfold Not in no;cbn [rename_formula] in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no.
     eapply imp_elim;[exact no|]. eapply shape;[apply symmetry;exact eq|apply ArithmeticTypedEnvironment.lambda_intro].
   + exact (use J f w a b eq).
Defined.
Definition effect_at G p n x y a b Z (m:derives G (frame p))(e:derives G (obs p n x y))(out:derives G (lam y))
 (app:derives G (Eq x (binary TApp a b)))
 (use:forall J f,mv G J f->forall F U,derives J (obs (ren f p)(rn f n)(rn f a)F)->derives J (obs (ren f p)(rn f n)(rn f b)U)->
 derives J (beta (ren f p) F U (rn f y))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticParallelPassNodeAgreement.open_view G p AppNode n a b y);[eapply ArithmeticParallelPassNodeView.node;[exact m|eapply ArithmeticParallelPassNodeAgreement.input;[exact app|exact e]]|].
 intros J f w F U d;pose proof (w _ out) as o;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in o.
 eapply (use J f w F U);[eapply and_left;exact d|eapply and_left;eapply and_right;exact d|apply returning;[exact o|eapply and_right;eapply and_right;exact d]].
Defined.
End ArithmeticGuardedLambdaPredecessor.
Print Assumptions ArithmeticGuardedLambdaPredecessor.source.
Print Assumptions ArithmeticGuardedLambdaPredecessor.effect_at.
