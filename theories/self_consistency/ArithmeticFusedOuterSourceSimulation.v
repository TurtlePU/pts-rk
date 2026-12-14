(** Supply the two simulation runs from the original rule data. Every
    invocation uses the selected identity and the literal frame of the run. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticFusedOuterSourceAlign ArithmeticFusedOuterSourceSelect ArithmeticFusedOuterSourceCases
 ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticFusedOuterRootIdentity ArithmeticFusedOuterRootOutput
 ArithmeticFusedFutureFrameEntries ArithmeticFusedOuterRootSelect ArithmeticFusedOuterRootNames ArithmeticFusedFutureCompactChoice
 ArithmeticWorkerConstructionSetup ArithmeticTypedEnvironmentSyntax ArithmeticSourceBinderOffsets ArithmeticSelectedCodomainLeaves
 ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceSetup ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticParallelPassObservation.
Module ArithmeticFusedOuterSourceSimulation.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation one:=(Succ Zero). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation src:=ArithmeticTypedSingleSetup.source. Local Abbreviation single:=ArithmeticTypedSingleSetup.rename_parameters.
Local Abbreviation hs:=ArithmeticTypedSingleSetup.conditions. Local Abbreviation frame:=ArithmeticTypedSingleFrame.frame.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work.
Local Abbreviation pass:=ArithmeticParallelPassObservation.frame. Local Abbreviation sim:=ArithmeticFusedOuterSourceAlign.simulation.
Definition operation:=forall G H K q n D A U a av I t T,derives G (hs H)->derives G (conditions K)->derives G (pass q)->
 derives G (frame H one n D A U a av I)->derives G (ArithmeticTypedEnvironmentSyntax.typing (src H)(Succ n)(ext D A)t T)->
 sim G K q n (ext I U) t U.
Definition at_rows (cmp:operation) both G H s Q q n D A U a av I t B c
 (mh:derives G (hs H))(mk:derives G (conditions (ArithmeticWorkerConstructionSetup.source (worker s))))(mq:derives G (pass q))
 (fr:derives G (frame H one n D A U a av I))(rs:derives G (work both (src H)n D A t B c))
 (inc:ArithmeticFusedOuterSourceCases.price_only G s Q q n (ext I U)t B U):
 ArithmeticFusedOuterSourceCases.payments both G s Q q n (ext I U)t B U.
Proof.
 constructor;[exact inc|destruct both|].
 - eapply cmp;[exact mh|exact mk|exact mq|exact fr|exact (and_right _ _ _ (and_right _ _ _ rs))].
 - exact tt.
 - eapply cmp;[exact mh|exact mk|exact mq|exact fr|exact (and_left _ _ _ (and_left _ _ _ rs))].
Defined.
Definition ready (cmp:operation) both G P Q q n D A U a av e t B c
 (input:derives G (arg P n D U A a av))(low:derives G (Le av one))(rows:derives G (work both P n D A t B c))(mq:derives G (pass q))
 (price:ArithmeticFusedOuterSourceCases.issue ArithmeticFusedOuterSourceCases.price_only G P Q q n D A U e t B):
 ArithmeticFusedOuterSourceCases.required both G P Q q n D A U e t B.
Proof.
 intros J f R V IR IV IT IU IA tags move H setup L g next I bound id0 M h step W maps tabs R1 N cuts V1 Z E s priced paid.
 pose (inc:=price J f R V IR IV IT IU IA tags move setup L g next I bound id0 M h step W maps tabs R1 N cuts V1 Z priced paid).
 pose proof (next _ setup) as m2;rewrite ArithmeticTypedSingleSetup.conditions_rename in m2.
 pose proof (step _ m2) as m3;rewrite ArithmeticTypedSingleSetup.conditions_rename in m3.
 pose proof (move _ input) as i1;rewrite ArithmeticSourceBinderOffsets.input_ren in i1.
 pose proof (next _ i1) as i2;rewrite ArithmeticSourceBinderOffsets.input_ren in i2.
 pose proof (next _ (move _ low)) as d2.
 pose (fr:=ArithmeticFusedOuterRootIdentity.frame_at L (single g H)(rn g(rn f n))(rn g(rn f D))(rn g(rn f A))
 (rn g(rn f U))(rn g(rn f a))(rn g(rn f av))I m2 i2 d2 id0).
 pose proof (step _ fr) as fr3;rewrite ArithmeticTypedSingleFrame.frame_rename in fr3.
 pose proof (move _ rows) as r1;rewrite ArithmeticFusedOuterSourceSelect.work_ren in r1.
 pose proof (next _ r1) as r2;rewrite ArithmeticFusedOuterSourceSelect.work_ren in r2.
 pose proof (step _ r2) as r3;rewrite ArithmeticFusedOuterSourceSelect.work_ren in r3.
 pose proof (move _ mq) as q1;rewrite ArithmeticParallelPassObservation.frame_rename in q1.
 pose proof (next _ q1) as q2;rewrite ArithmeticParallelPassObservation.frame_rename in q2.
 pose proof (step _ q2) as q3;rewrite ArithmeticParallelPassObservation.frame_rename in q3.
 unfold ArithmeticFusedOuterRootOutput.selected in paid;pose (fund:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ paid))).
 eapply at_rows;[exact cmp|exact m3|exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ fund)))|exact q3|exact fr3|exact r3|exact inc].
Defined.
End ArithmeticFusedOuterSourceSimulation.
Print Assumptions ArithmeticFusedOuterSourceSimulation.ready.
