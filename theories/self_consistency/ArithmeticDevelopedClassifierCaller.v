(** The caller fixes the normal product read by the actually substituted
    classifier on either side of the firing, including a reducing operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticDevelopedClassifierPrefix ArithmeticDevelopedReadbackAgreement ArithmeticDevelopedReadbackSupply ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticFusedSymbolicReadProduct ArithmeticFusedSymbolicReadPath ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct
 ArithmeticProjectedRawInput ArithmeticNormalHistorySyntax ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticBinaryConstructors
 ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopment ArithmeticSuperdevelopmentBinder
 ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation ArithmeticDomainSyntax ArithmeticGreedyBetaInterfaces ArithmeticGreedyProductGrades.
Module ArithmeticDevelopedClassifierCaller.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation pi:=(binary TPi). Local Abbreviation interface:=ArithmeticGreedyBetaInterfaces.interface.
Local Abbreviation product:=ArithmeticFusedSymbolicReadProduct.product. Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation std:=ArithmeticStandardProgram.fact.
Local Ltac lift m a law:=let h:=fresh in pose proof(m _ a) as h;rewrite law in h;exact h.
Definition output G n old new y Z:=forall J f Q d c,mv G J f->derives J(conditions Q)->derives J(Le c d)->
 derives J(read Q (rn f n)(rn f old)d(rn f y))->derives J(read Q (rn f n)(rn f new)c(rn f y))->derives J(rename_formula f Z).
Definition move_out G n old new y Z J f (m:mv G J f)(go:output G n old new y Z):
 output J (rn f n)(rn f old)(rn f new)(rn f y)(rename_formula f Z).
Proof.
 intros K g Q d c more mq cost l r;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in l,r.
 exact(go K (fun i=>g(f i))Q d c (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)mq cost l r).
Defined.
Definition forward G n B v old new y P d Z (ad:adv G n B v old new)(mp:derives G(conditions P))
 (rd:derives G(read P n old d y))(go:output G n old new y Z):derives G Z.
Proof.
 destruct ad as [W R mr sub E F D orig su edge sc sn].
 eapply (ArithmeticDevelopedReadbackSupply.forward G P true n old d y new E E F D Z mp rd orig su (or_right _ _ _ edge)).
 intros J f Q c m mq inc fee got;pose proof(m _ rd) as l;rewrite ArithmeticTypedSourcePackets.read_rename in l.
 eapply(go J f Q (rn f d)c m mq fee);[eapply ArithmeticTypedSourceTransfer.auxiliary;[exact inc|exact l]|exact got].
Qed.
Theorem at_product G n B v old new U t A C d terminal dom cod sh q D a b j L av bv Z
 (advance:adv G n B v old new)(path:product G n U t A C d old terminal dom cod sh)
 (caller:interface G q n D dom cod (pi a b) j L a b av bv)(go:output G n old new (pi a b)Z):derives G Z.
Proof.
 destruct caller as [frame walk P u sort1 k1 L1 [mp _ na fa ha] Q w sort2 k2 L2 [mq _ nb fb hb]].
 destruct path as [[W R mr raw1 raw2 A0 A1 A2 A3 R0 R1 R2 R3 ms steps fee before] shape shift sub1 sub2].
 assert(red:derives G(std A3 R3 n old steps(pi dom cod))) by (eapply ArithmeticFactTransport.transport;[|exact before];repeat first[split|apply eq_reflexivity|exact shape|exact tt]).
 eapply(ArithmeticDevelopedReadbackAgreement.product G P Q n a b Z mp mq na nb);intros J f K m mk nf.
 pose proof(m _ red) as r;rewrite ArithmeticStandardProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in r.
 pose proof(m _ walk) as h;rewrite ArithmeticNormalHistorySyntax.history_rename,!ArithmeticBinaryConstructors.binary_rename in h.
 pose(ad:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m advance).
 pose(sc:=ArithmeticFusedSymbolicClassifierAdvance.before_scope _ _ _ _ _ _ ad).
 eapply(ArithmeticDevelopedClassifierPrefix.through J K (ArithmeticParallelPassObservation.ren f q) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 mk ltac:(lift m frame ArithmeticParallelPassObservation.frame_rename) nf sc ltac:(lift m ms ArithmeticStandardChainSyntax.chain_rename) r h).
 intros X g S0 count more ms0 rd;pose(ad1:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ more ad).
 rewrite <- (ArithmeticBinaryConstructors.binary_rename TPi a b f) in rd.
 eapply (forward _ _ _ _ _ _ _ _ _ _ ad1 ms0 rd).
 exact(move_out _ _ _ _ _ _ _ _ more (move_out _ _ _ _ _ _ _ _ m go)).
Qed.
End ArithmeticDevelopedClassifierCaller.
Print Assumptions ArithmeticDevelopedClassifierCaller.at_product.
