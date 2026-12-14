(** Initial worker for a signed operand whose classifier requests are
    issued directly at its typed neutral occurrences. The original stamp
    may have either redex flag. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationVariableLaw ArithmeticFusedOccurrenceCopyHead StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticProjectedRawInput ArithmeticDevelopedSignedOrigin ArithmeticFusedSelectedIndexedWorker ArithmeticFusedSelectedIndexedWorkerPrice ArithmeticFusedSelectedIndexedBooked ArithmeticFusedSelectedIndexedEndpoint
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness ArithmeticArgumentPruning ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation.
Module ArithmeticFusedSelectedIndexedNeutralSigned.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation srt:=(unary TSort). Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pair:=ArithmeticFusedSelectedIndexedWorker.pair. Local Abbreviation rate:=ArithmeticFusedSelectedIndexedWorkerPrice.rate. Local Abbreviation actual:=ArithmeticFusedSelectedIndexedWorker.actual.
Local Abbreviation sources:=ArithmeticDevelopedSignedOrigin.sources. Local Abbreviation endpoint:=ArithmeticFusedSelectedIndexedEndpoint.use.
Definition charges G X n k C D T c u V i:=forall J f chart l h a z,mv G J f->
 rate J(ren f X)chart(pair(rn f n)(rn f k)(rn f C)(rn f D)(rn f T)(srt(rn f c))(rn f u)(rn f V)l h a z(rn f i)).
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Theorem at_sources G X v n k C D T c u V i d q y result (value:val G v n k u T y)
 (M:derives G(ready X))(bodyT:derives G(ty(obs X)(Succ n)C T(srt c)))(bodyN:derives G(nf(obs X)(Succ n)T))
 (argT:derives G(ty(obs X)n D u V))(rigid:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape true u)))(rates:charges G X n k C D T c u V i)(pass:derives G(frm q))(use:endpoint G X q n y d result):
 sources G X v n k C D T c u V i d q y value result.
Proof.
 intros J f chart l h a z m;cbn zeta;intros table body select operand.
 pose(Y:=ren f X);pose(r:=pair(rn f n)(rn f k)(rn f C)(rn f D)(rn f T)(srt(rn f c))(rn f u)(rn f V)l h a z(rn f i)).
 assert(inputs:derives J(actual Y chart r)).
 { pose proof(m _ bodyT)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ty0.
   unfold actual;repeat first[exact table|exact body|exact select|exact operand|exact ty0|solve[take m M ArithmeticSelectedStampLeaves.ready_ren]|
     solve[take m argT ArithmeticTypedEnvironmentSyntax.typing_rename]|solve[take m bodyN ArithmeticHereditaryNormalSyntax.normal_rename]|apply and_intro]. }
 eapply(ArithmeticFusedSelectedIndexedBooked.acquire J Y chart r(rn f d)(rn f y)_ _(rr f q)_);
 [eapply ArithmeticFusedSelectedIndexedWorkerPrice.at_worker;[exact inputs|pose proof(m _ rigid)as no0;unfold Not in no0;cbn[rename_formula]in no0;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no0;exact no0|exact(rates J f chart l h a z m)]|
 take m pass ArithmeticParallelPassObservation.frame_rename|exact(ArithmeticFusedSelectedIndexedEndpoint.later _ _ _ _ _ _ _ _ _ m use)].
Qed.
End ArithmeticFusedSelectedIndexedNeutralSigned.
Print Assumptions ArithmeticFusedSelectedIndexedNeutralSigned.at_sources.
