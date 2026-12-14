(** Complete the signed-start callback for a retained lambda. Its original
    product receipt and both selected marks come from the same reached
    substitution. The client receives the paid actual history and tree. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarations
 ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticSourceBinderOffsets ArithmeticRankedLookupInterfaces ArithmeticFusedPathDeclarationProductReceipt
 ArithmeticFusedPathDeclarationSignedStart ArithmeticFusedSelectedIndexedWorker ArithmeticFusedSelectedIndexedLambdaWorker ArithmeticFusedSelectedIndexedBooked
 ArithmeticFusedSelectedIndexedEndpoint ArithmeticSelectedStampStorage ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticParallelPassObservation.
Module ArithmeticFusedSelectedIndexedSigned.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw:=ArithmeticProjectedRawInput.value. Local Abbreviation scoped:=ArithmeticProjectedRawInput.scoped. Local Abbreviation clock:=ArithmeticParallelPassObservation.frame.
Local Abbreviation receipt:=ArithmeticFusedPathDeclarationProductReceipt.receipt. Local Abbreviation sources:=ArithmeticFusedPathDeclarationSignedStart.sources. Local Abbreviation endpoint:=ArithmeticFusedSelectedIndexedEndpoint.use.
Local Abbreviation pair:=ArithmeticFusedSelectedIndexedWorker.pair. Local Abbreviation paid:=ArithmeticFusedSelectedIndexedLambdaWorker.payment. Local Abbreviation actual:=ArithmeticFusedSelectedIndexedWorker.actual.
Definition root G X n k C D V A g:=forall J f B,mv G J f->derives J(Eq(rn f V)(pi(rn f A)B))->derives J(receipt(obs(ren f X))(rn f n)(rn f k)(rn f C)(rn f D)(rn f A)B(rn f g)).
Local Ltac take m h law:=let H:=fresh in pose proof(m _ h)as H;rewrite law in H;exact H.
Theorem lambda G X v n k C D T c u V i d q y A t g result (value:raw G v n k u T y)
 (M:derives G(ready X))(bodyT:derives G(ty(obs X)(Succ n)C T(srt c)))(bodyN:derives G(nf(obs X)(Succ n)T))
 (argT:derives G(ty(obs X)n D u V))(literal:derives G(Eq u(lam A t)))(rooted:root G X n k C D V A g)(pass:derives G(clock q))(use:endpoint G X q n y d result):
 sources G X v n k C D T c u V i d q y A value result.
Proof.
 intros J f chart l h B ca av cb bv mark m;cbn zeta;intros table body select eq grades max0 operand read.
 pose(Y:=ren f X);pose(r:=pair(rn f n)(rn f k)(rn f C)(rn f D)(rn f T)(srt(rn f c))(rn f u)(rn f V)l h mark(Succ Zero)(rn f i)).
 assert(inputs:derives J(actual Y chart r)).
 { change(derives J(And(ready Y)(And(ArithmeticFusedSelectedTypedMarkTable.model Y chart)(And(ty(obs Y)(rn f n)(rn f D)(rn f u)(rn f V))
    (And(ArithmeticFusedSelectedTypedMarkWitness.signed Y chart(rn f n)(rn f D)(rn f u)(rn f V)(rn f i)mark(Succ Zero))(And(ty(obs Y)(Succ(rn f n))(rn f C)(rn f T)(srt(rn f c)))
    (And(nf(obs Y)(Succ(rn f n))(rn f T))(And(ArithmeticFusedSelectedTypedMarkWitness.signed Y chart(Succ(rn f n))(rn f C)(rn f T)(srt(rn f c))Zero l h)
      (ArithmeticSelectedStampStorage.sel(obs Y)(selections Y)(Succ(rn f n))(rn f k)(rn f T)l(rn f i)))))))))).
   pose proof(m _ bodyT)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ty0.
   repeat first[exact table|exact body|exact select|exact operand|exact ty0|solve[take m M ArithmeticSelectedStampLeaves.ready_ren]|
      solve[take m argT ArithmeticTypedEnvironmentSyntax.typing_rename]|solve[take m bodyN ArithmeticHereditaryNormalSyntax.normal_rename]|apply and_intro]. }
 pose proof(m _ literal)as shape;cbn[rename_formula]in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 pose(coins:=ArithmeticFusedSelectedIndexedLambdaWorker.quote J Y r(rn f A)(rn f t)B(rn f g)ca av cb bv(rooted J f B m eq)shape grades read).
 pose(credit:=ArithmeticFusedSelectedIndexedEndpoint.later _ _ _ _ _ _ _ _ _ m use).
 eapply(ArithmeticFusedSelectedIndexedBooked.lambda J Y chart r(rn f d)(rn f y)_ _(rr f q)(paid(rn f A)(rn f t)B(rn f g)ca av cb bv)_(inputs)coins);
 [take m pass ArithmeticParallelPassObservation.frame_rename|exact credit].
Qed.
Theorem at_value G X S n k C D T c u V a i d v q y A t g result (M:derives G(ready X))
 (F:derives G(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)))(normal:derives G(nf(obs X)(Succ n)T))(typed:derives G(ty(obs X)(Succ n)C T(srt c)))
 (tr:derives G(ArithmeticSelectedDeclarations.tracks(prefixes X)(Succ n)C k i))(arg:derives G(ArithmeticSourceBinderOffsets.input(obs X)n D u V a i))
 (literal:derives G(Eq u(lam A t)))(cut:derives G(Le k n))(credit:derives G(Le i d))(scope:scoped G n u)(value:raw G v n k u T y)
 (pass:derives G(clock q))(rooted:root G X n k C D V A g)(use:endpoint G X q n y d result):derives G result.
Proof.
 eapply(ArithmeticFusedPathDeclarationSignedStart.at_value G X S n k C D T c u V a i d v q y A t result M F normal typed tr arg literal cut credit scope value pass).
 eapply lambda;[exact M|exact typed|exact normal|do 2 eapply and_left;exact arg|exact literal|exact rooted|exact pass|exact use].
Qed.
End ArithmeticFusedSelectedIndexedSigned.
Print Assumptions ArithmeticFusedSelectedIndexedSigned.at_value.
