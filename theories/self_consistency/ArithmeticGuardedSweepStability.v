(** A rank-one replacement which has actually succeeded settles the
    selected endpoint after the first pass, at every positive history
    length. Greedy fixedness accounts for all subsequent digits. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticRawReplacementProgram
 ArithmeticWorkerBodyZeroSyntax ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelNormalEndpoint ArithmeticLambdaWorkerProfile
 ArithmeticTypedSourceParallelContractum ArithmeticFusedOuterPassInduction ArithmeticFusedOuterPassSingleFrame ArithmeticFusedOuterPassSingle
 ArithmeticGuardedSweepRemainder ArithmeticGuardedArgumentEndpoint ArithmeticBinaryConstructors.
Module ArithmeticGuardedSweepStability.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation env:=ArithmeticHereditaryNormalSyntax.environment. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticTypedEnvironmentSyntax.replaced. Local Abbreviation one:=(Succ Zero). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation seed:=ArithmeticFusedOuterPassSingleFrame.seed. Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Ltac moved h src name law:=pose proof (h _ src) as name;rewrite law in name.
Definition pinned G N q n x z v k (mn:derives G (conditions N)) (mq:derives G (frm q)) (fixed:derives G (nf N n v))
 (same:derives G (Eq x v)) (rest:derives G (prefix (q 0)(q 5)n x z k)):derives G (Eq z v).
Proof.
 eapply transitivity;[eapply (ArithmeticParallelNormalEndpoint.from_normal G N q n x z k);[exact mn|exact mq| |exact rest]|exact same].
 eapply ArithmeticFactTransport.transport;[|exact fixed];split;[apply eq_reflexivity|split;[apply symmetry;exact same|exact tt]].
Defined.
Definition raw G K T q n E t x v z r k (mk:derives G (conditions K))
 (mr:derives G (ArithmeticRawReplacementProgram.model (worker_bound K)(syntax_table K)(Succ(syntax_bound K))T(Succ(worker_bound K))))
 (mq:derives G (frm q))(en:derives G (env K n E))(rep:derives G (ArithmeticWorkerBodyZeroSyntax.raw (worker_bound K)T n E t x))
 (w:derives G (row K one n E t v))(positive:derives G (Eq r (Succ k)))(history:derives G (prefix (q 0)(q 5)n x z r)):derives G (Eq z v).
Proof.
 pose (fixed:=ArithmeticHereditaryNormal.replace_normal _ _ _ _ _ _ _ mk w en).
 eapply (ArithmeticGuardedSweepRemainder.from_prefix G q n x z r k);[exact positive|exact history|].
 intros J f h y edge rest;moved h mk mk0 conditions_rename;moved h mq mq0 ArithmeticParallelPassObservation.frame_rename.
 moved h fixed nf0 ArithmeticHereditaryNormalSyntax.normal_rename;moved h mr mr0 ArithmeticRawReplacementProgram.model_rename.
 moved h w w0 ArithmeticTypedEnvironmentSyntax.replaced_rename;moved h en en0 ArithmeticHereditaryNormalSyntax.environment_rename.
 pose proof (h _ rep) as rr;unfold ArithmeticWorkerBodyZeroSyntax.raw in rr;rewrite ArithmeticRawReplacementProgram.fact_rename in rr.
 eapply (pinned J (rename_parameters f K) (ren f q) (rn f n)y(rn f z)(rn f v)(rn f k));[exact mk0|exact mq0|exact nf0| |exact rest].
 apply symmetry;eapply ArithmeticFusedOuterPassInduction.agree;[exact mk0|exact mr0|exact mq0|exact en0|exact rr|exact w0|apply or_right;exact edge].
Defined.
Definition contractum G P K N q n I U t x v z r k (s:derives G (seed P n I U t))(mk:derives G (conditions K))(mn:derives G (conditions N))
 (mq:derives G (frm q))(w:derives G (row K one n (ext I U)t v))(fixed:derives G (nf N n v))
 (given:derives G (ArithmeticParallelPassViewSyntax.contracted q t U x))(positive:derives G (Eq r (Succ k)))
 (hist:derives G (prefix (q 0)(q 5)n x z r)):derives G (Eq z v).
Proof.
 eapply (ArithmeticGuardedSweepRemainder.from_prefix G q n x z r k);[exact positive|exact hist|].
 intros J f h y edge rest;moved h s s0 ArithmeticFusedOuterPassSingleFrame.seed_ren;moved h mk mk0 conditions_rename;
 moved h mn mn0 conditions_rename;moved h mq mq0 ArithmeticParallelPassObservation.frame_rename;moved h fixed nf0 ArithmeticHereditaryNormalSyntax.normal_rename.
 moved h w w0 ArithmeticTypedEnvironmentSyntax.replaced_rename;rewrite ArithmeticBinaryConstructors.binary_rename in w0.
 moved h given g0 ArithmeticParallelPassViewSyntax.contracted_rename.
 eapply (pinned J (rename_parameters f N)(ren f q)(rn f n)y(rn f z)(rn f v)(rn f k));[exact mn0|exact mq0|exact nf0| |exact rest].
 eapply ArithmeticFusedOuterPassSingle.at_rows;[exact s0|exact mk0|exact mq0|exact g0|exact edge|exact w0].
Defined.
Definition single G P K N q n I U t L v z r k (s:derives G (seed P n I U t))(mk:derives G (conditions K))(mn:derives G (conditions N))
 (mq:derives G (frm q))(w:derives G (row K one n (ext I U)t v))(fixed:derives G (nf N n v))
 (positive:derives G (Eq r (Succ k)))(obs:derives G (ArithmeticTypedSourceParallelContractum.next q n t U L r z)):derives G (Eq z v).
Proof.
 eapply ArithmeticGuardedArgumentEndpoint.open_next;[exact obs|];intros J f x h selected.
 moved h s s0 ArithmeticFusedOuterPassSingleFrame.seed_ren;moved h mk mk0 conditions_rename;moved h mn mn0 conditions_rename;
 moved h mq mq0 ArithmeticParallelPassObservation.frame_rename;moved h fixed nf0 ArithmeticHereditaryNormalSyntax.normal_rename.
 moved h w w0 ArithmeticTypedEnvironmentSyntax.replaced_rename;rewrite ArithmeticBinaryConstructors.binary_rename in w0.
 eapply contractum;[exact s0|exact mk0|exact mn0|exact mq0|exact w0|exact nf0|eapply and_left;eapply and_right;exact selected|
 exact (h _ positive)|eapply and_right;eapply and_right;exact selected].
Defined.
End ArithmeticGuardedSweepStability.
Print Assumptions ArithmeticGuardedSweepStability.raw.
Print Assumptions ArithmeticGuardedSweepStability.single.
