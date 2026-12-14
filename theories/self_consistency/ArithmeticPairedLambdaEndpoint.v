(** Infer the two source endpoints from the three typed children of an
    actual lambda/classifier pair within the paid destination window. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticLambdaEndpointTyping ArithmeticSourceTypedEndpoint ArithmeticSourceBetaCommonRoom ArithmeticPairedBinderHistories ArithmeticFusedCompactVariableOrigin ArithmeticFactTransport
 ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticTypedSourceTransfer ArithmeticTypedSourceProductTyping ArithmeticLambdaClassifierComponents.
Module ArithmeticPairedLambdaEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation results:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation witness:=ArithmeticPairedBinderHistories.witness.
Local Abbreviation source:=ArithmeticLambdaClassifierComponents.source.
Local Opaque iterate.
Definition children Q n D (a b:nat->term) ca cb:=And (typed Q n D (a 3)(srt ca))
 (And (typed Q (Succ n)(extend D (a 3))(b 4)(srt cb)) (typed Q (Succ n)(extend D (a 3))(a 4)(b 4))).
Definition finish G P Q v W R p q n D A0 x A body C u z r ls rs c cv ca av cb bv
 (room:ArithmeticSourceBetaCommonRoom.room G P Q v n D)
 (env:derives G (source P (Succ n)(extend D A0) A body C cv ca av cb bv))
 (cert:derives G (witness W R p q n x A body C u z r ls rs)) (NC:derives G (raw P Natural [c;cv]))
 (B:derives G (And (Le u (iterate 301 v))(Le z (iterate 301 v)))) (T:derives G (children Q n D ls rs ca cb)):
 derives G (results Q n D u z c).
Proof.
 destruct room as [mp mq inc sw nw bs bn nn dd].
 pose proof (and_left _ _ _ cert) as hl;pose proof (and_left _ _ _ (and_right _ _ _ cert)) as hr.
 pose proof (and_right _ _ _ (and_right _ _ _ cert)) as agree.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hl)))) as eu.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hr)))) as ez.
 assert (zc:derives G (Eq z (Pi (ls 3)(rs 4)))) by (eapply transitivity;[exact ez|eapply binary_equal;[apply symmetry;do 2 eapply and_right;exact agree|apply eq_reflexivity]]).
 assert (bc:derives G (Le c v)) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Natural [c;cv] 0 NC)|exact sw]).
 assert (done:derives G (results Q n D (Lam (ls 3)(ls 4))(Pi (ls 3)(rs 4)) c)).
 { eapply (ArithmeticLambdaEndpointTyping.lambda G Q (iterate 301 v) n D (ls 3)(ls 4)(rs 4) ca av cb bv c cv).
   - exact mq.
   - rewrite <-iterate_add;eapply transitive;[apply (height_monotone (256+301) 1100);lia|exact bs].
   - rewrite <-iterate_add;eapply transitive;[apply (height_monotone (256+301) 1100);lia|exact bn].
   - eapply transitive;[exact nn|apply increasing].
   - eapply transitive;[exact dd|apply increasing].
   - eapply left_equality;[exact eu|eapply and_left;exact B].
   - eapply left_equality;[exact zc|eapply and_right;exact B].
   - eapply transitive;[exact bc|apply increasing].
   - eapply and_left;exact T.
   - eapply and_left;eapply and_right;exact T.
   - do 2 eapply and_right;exact T.
   - eapply ArithmeticTypedSourceTransfer.numeric;[exact inc|do 2 eapply and_left;exact env].
   - eapply ArithmeticTypedSourceTransfer.numeric;[exact inc|eapply and_left;eapply and_right;eapply and_left;exact env].
   - eapply ArithmeticTypedSourceTransfer.numeric;[exact inc|exact NC].
   - eapply ArithmeticTypedSourceTransfer.numeric;[exact inc|eapply and_left;do 2 eapply and_right;eapply and_left;exact env]. }
 pose proof (symmetry _ _ _ eu) as ue;pose proof (symmetry _ _ _ zc) as ze.
 apply and_intro;[|apply and_intro;[|apply and_intro]];eapply ArithmeticFactTransport.transport;
 [|eapply and_left;exact done| |eapply and_left;eapply and_right;exact done| |eapply and_left;do 2 eapply and_right;exact done| |do 3 eapply and_right;exact done];
 repeat first [split|exact tt|apply eq_reflexivity|assumption].
Qed.
End ArithmeticPairedLambdaEndpoint.
Print Assumptions ArithmeticPairedLambdaEndpoint.finish.
