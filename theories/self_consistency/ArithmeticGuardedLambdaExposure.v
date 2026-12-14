(** Locate the genuine change of head shape on a selected greedy history.
    The transition supplies two adjacent digits of the original table and
    the exact suffix beginning at the newly exposed lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticBoundedDigits ArithmeticTypedEnvironmentSyntax ArithmeticRankedOccurrenceInduction ArithmeticRankedHistoryDescent
 ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile
 ArithmeticApplicationHistoryCases ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGuardedLambdaExposure.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation pass:=ArithmeticParallelPassObservation.actual.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation motive:=ArithmeticRankedOccurrenceInduction.motive.
Definition nonlambda:motive.
Proof.
 refine (ArithmeticRankedOccurrenceInduction.Motive (fun _ _ _ t _ _ _=>Not(lam t)) _ _ _ _).
 - intros;apply bounded_imp;[apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|constructor].
 - reflexivity.
 - intros;unfold Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename;reflexivity.
 - intros;unfold Not;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_subst;reflexivity.
Defined.
Definition fields (q:nat->term)n L len v (i:nat):=match i with 0=>q 0|1=>q 5|2=>n|3=>L|4=>len|5=>v|_=>Zero end.
Definition adjacent q n L len v k x y:=And (Le (Succ k) len)(And (digit L (Succ(q 0)) (Succ k) x)(And (digit L (Succ(q 0)) k y)
 (And (pass q n x y)(And (Not(lam x))(And (lam y)(prefix (q 0)(q 5)n y v k)))))).
Definition locate G q n t v len L goal (h:derives G (hist (q 0)(q 5)n t v len L))(initial:derives G (Not(lam t)))(last:derives G (lam v))
 (use:forall J f,mv G J f->forall k x y,derives J (adjacent (ren f q)(rn f n)(rn f L)(rn f len)(rn f v)k x y)->derives J (rename_formula f goal)):
 derives G goal.
Proof.
 pose (p:=fields q n L len v). eapply or_elim;[apply classical with (A:=goal)|apply here|].
 assert (law:ArithmeticRankedHistoryDescent.rule (Not goal::G) nonlambda p).
 { intros J f m k x y le dx dy edge old. apply imp_intro. pose (go:=fun F (proof:derives G F)=>under _ (lam y) _ (m _ (under _ (Not goal) _ proof))).
   pose proof (go _ h) as path;rewrite ArithmeticNormalHistorySyntax.history_rename in path.
   eapply imp_elim;[apply under;exact (m _ (here G (Not goal)))|].
   apply (use (lam y::J) f go k x y). unfold adjacent.
   apply and_intro;[apply under;exact le|]. apply and_intro;[apply under;exact dx|]. apply and_intro;[apply under;exact dy|].
   apply and_intro;[apply under;exact edge|]. apply and_intro;[apply under;exact old|]. apply and_intro;[apply here|].
   eapply (ArithmeticApplicationHistoryCases.suffix _ (ren f q));[exact path|apply under;exact le|apply under;exact dy]. }
 apply false_elim;eapply imp_elim;[exact (ArithmeticRankedHistoryDescent.descend _ nonlambda p t law (under _ (Not goal) _ h) (under _ (Not goal) _ initial))|apply under;exact last].
Defined.
End ArithmeticGuardedLambdaExposure.
Print Assumptions ArithmeticGuardedLambdaExposure.locate.
