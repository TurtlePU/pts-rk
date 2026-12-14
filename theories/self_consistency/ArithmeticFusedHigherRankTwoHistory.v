(** The original two positive-length residual histories select precisely the
    typed body and classifier of a computed rank-two lambda application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourceTransfer ArithmeticSourceBinderOffsets ArithmeticFusedOuterSourceSelect ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum
 ArithmeticFusedHigherReturnValue ArithmeticFusedHigherReturnCost ArithmeticFusedHigherRankTwoReturn ArithmeticGuardedRankTwoSweep
 ArithmeticFusedOuterReadback ArithmeticSourceTypedEndpoint ArithmeticFusedZeroFrameWitnesses ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticFusedHigherRankTwoHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation one:=(Succ Zero). Local Abbreviation rn:=rename_term. Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Local Ltac moved mv d k rule:=pose proof (mv _ d) as k;rewrite rule in k.
Definition covers G P N v (mp:derives G (conditions P))(r:derives G (room N v))(bs:derives G (Le (syntax_bound P) v))(bn:derives G (Le (normal_bound P) v)):
 derives G (inc P N).
Proof. apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;exact mp|apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;field r|apply and_intro]];
 eapply transitive;[exact bs|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field r]|exact bn|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field r]]. Defined.
Definition align G N B q n D A t C U c u z L M r s i j
 (mn:derives G (conditions N))(mq:derives G (frm q))(nt:derives G (nf N (Succ n)t))(nc:derives G (nf N (Succ n)C))(nu:derives G (nf N n U))
 (body:derives G (next q n t U L r u))(bd:derives G (Eq r (Succ i)))(form:derives G (next q n C U M s z))(fd:derives G (Eq s (Succ j)))
 (out:derives G (ArithmeticFusedHigherReturnValue.result N B one n D A t C U c)):derives G (typed N n D u z c).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact out];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 match goal with |-derives (?F::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 B G F);pose (both:=here ctx F) end.
 moved mv mn nn conditions_rename;moved mv mq qq ArithmeticParallelPassObservation.frame_rename.
 moved mv nt normt ArithmeticHereditaryNormalSyntax.normal_rename;moved mv nc cc ArithmeticHereditaryNormalSyntax.normal_rename;moved mv nu uu ArithmeticHereditaryNormalSyntax.normal_rename.
 moved mv body bb ArithmeticTypedSourceParallelContractum.next_rename;moved mv form ff ArithmeticTypedSourceParallelContractum.next_rename.
 pose (worker:=and_left _ _ _ both). eapply ArithmeticFusedOuterReadback.typed.
 - apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;exact nn|apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;exact nn|apply and_intro;apply reflexive]].
 - eapply ArithmeticGuardedRankTwoSweep.identify;[exact nn|exact qq|exact normt|exact uu|field worker|exact (mv _ bd)|exact bb].
 - eapply ArithmeticGuardedRankTwoSweep.identify;[exact nn|exact qq|exact cc|exact uu|field worker|exact (mv _ fd)|exact ff].
 - apply and_intro;[field worker|apply and_intro;[field worker|exact (and_right _ _ _ both)]].
Defined.
Definition run G P N q n D A U a av t C c v u z L M r s i j (mp:derives G (conditions P))(budget:derives G (room N v))
 (bs:derives G (Le (syntax_bound P) v))(bn:derives G (Le (normal_bound P) v))(source:derives G (arg P n D U A a av))
 (low:derives G (Le av one))(rows:derives G (work true P n D A t C c))(mq:derives G (frm q))
 (body:derives G (next q n t U L r u))(bd:derives G (Eq r (Succ i)))(form:derives G (next q n C U M s z))(fd:derives G (Eq s (Succ j))):
 derives G (typed N n D u z c).
Proof.
 pose (up:=covers G P N v mp budget bs bn).
 pose (lift:=fun k x (d:derives G (nf P k x))=>ArithmeticTypedSourceTransfer.auxiliary G P N ArithmeticNormalizedProgram.Normal [k;x] up d).
 eapply (align G N _ q n D A t C U c u z L M r s i j);[field budget|exact mq|apply lift;field rows|apply lift;field (and_left _ _ _ rows)|
 apply lift;field (and_left _ _ _ source)|exact body|exact bd|exact form|exact fd|].
 exact (ArithmeticFusedHigherRankTwoReturn.run G P N n D A U a av t C c v mp budget bs bn source low rows).
Defined.
End ArithmeticFusedHigherRankTwoHistory.
Print Assumptions ArithmeticFusedHigherRankTwoHistory.run.
