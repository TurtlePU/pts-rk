(** Combine a forward greedy observation and an original checker readback
    against the two actual substitution rows, with independent observers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticFusedHigherReturnValue
 ArithmeticFusedHigherReadback ArithmeticFusedOuterReadback ArithmeticTypedSourceTransfer ArithmeticSourceTypedEndpoint ArithmeticFusedZeroFrameWitnesses ArithmeticGuardedRankTwoSweep
 ArithmeticNeutralClassifierReadback ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticLambdaWorkerProfile ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticFusedHigherObserved.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation work P r n U t v:=(ArithmeticHereditaryFacts.fact (worker_table P)(Succ(worker_bound P)) ArithmeticHereditaryProgram.SubstituteForm [r;Zero;n;t;U;v]).
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation rhs P n U t u x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)n U t u x h).
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation hist:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Local Ltac moved mv d k rule:=pose proof (mv _ d) as k;rewrite rule in k.
Definition observation G N rank n U t seen:=forall J f,mv G J f->forall out,
 derives J (work (rename_parameters f N)(rn f rank)(rn f n)(rn f U)(rn f t)out)->derives J (Eq (rn f seen)out).
Definition checker G P N rank n U t seen x h (mp:derives G (conditions P))(mn:derives G (conditions N))(u0:derives G (nf N n U))(t0:derives G (nf N (Succ n)t))
 (r:derives G (rhs P n U t seen x h)):observation G N rank n U t seen.
Proof.
 intros J f move out row. moved move mp p1 conditions_rename;moved move mn n1 conditions_rename;
 moved move u0 u1 ArithmeticHereditaryNormalSyntax.normal_rename;moved move t0 t1 ArithmeticHereditaryNormalSyntax.normal_rename;moved move r rr ArithmeticNeutralClassifierReadback.pair_ren.
 eapply (ArithmeticFusedHigherReadback.identify J (rename_parameters f P)(rename_parameters f N)(rn f rank)(rn f n)(rn f U)(rn f t)out(rn f seen)(rn f x)(rn f h));unfold ArithmeticFusedHigherReadback.input;repeat first [exact p1|exact n1|exact rr|exact u1|exact t1|exact row|apply and_intro].
Defined.
Definition forward G N q n U t seen x k i (mn:derives G (conditions N))(mq:derives G (frm q))(u0:derives G (nf N n U))(t0:derives G (nf N (Succ n)t))
 (r:derives G (sub q t U x))(pos:derives G (Eq k (Succ i)))(trace:derives G (hist (q 0)(q 5)n x seen k)):observation G N one n U t seen.
Proof.
 intros J f move out row. moved move mn n1 conditions_rename;moved move mq pass ArithmeticParallelPassObservation.frame_rename;
 moved move u0 u1 ArithmeticHereditaryNormalSyntax.normal_rename;moved move t0 t1 ArithmeticHereditaryNormalSyntax.normal_rename;
 moved move r raw ArithmeticParallelPassViewSyntax.contracted_rename;moved move trace seg ArithmeticLambdaWorkerProfile.prefix_rename.
 eapply ArithmeticGuardedRankTwoSweep.contractum;[exact n1|exact pass|exact t1|exact u1|exact row|exact (move _ pos)|exact raw|exact seg].
Defined.
Definition align G N rank B n D A t C U c u z (mn:derives G (conditions N))(T:observation G N rank n U t u)(F:observation G N rank n U C z)
 (outputs:derives G (ArithmeticFusedHigherReturnValue.result N B rank n D A t C U c)):derives G (typed N n D u z c).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact outputs];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 match goal with |-derives (?F0::?ctx) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 2 B G F0);pose (both:=here ctx F0) end.
 moved move mn ok conditions_rename. pose (w:=and_left _ _ _ both).
 eapply ArithmeticFusedOuterReadback.typed.
 - apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;exact ok|apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;exact ok|apply and_intro;apply reflexive]].
 - eapply T;[exact move|exact (and_left _ _ _ w)].
 - eapply F;[exact move|exact (and_left _ _ _ (and_right _ _ _ w))].
 - apply and_intro;[field w|apply and_intro;[field w|exact (and_right _ _ _ both)]].
Defined.
End ArithmeticFusedHigherObserved.
Print Assumptions ArithmeticFusedHigherObserved.align.
Print Assumptions ArithmeticFusedHigherObserved.checker.
