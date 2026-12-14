From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion ArithmeticReadbackParallelExpansion ArithmeticReadbackParallelEndpoint ArithmeticReadbackIndependentHistory ArithmeticReadbackScopeSyntax ArithmeticReadbackFunctionSyntax ArithmeticNormalizedProgram ArithmeticParallelPassModels ArithmeticTowerRowSyntax ArithmeticBoundedDigitSubstitution ArithmeticNormalizedFacts ArithmeticParallelPassObservation ArithmeticParallelPassData ArithmeticParallelPassBounds ArithmeticBoundedDigits ArithmeticDigitTotality ArithmeticNormalHistorySyntax ArithmeticNormalReductionInvariant ArithmeticTowerSyntax ArithmeticParallelRoundResources ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticReadbackIndependentEndpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld.ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion.ArithmeticReadbackParallelCriterion.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation obs:=ArithmeticParallelPassObservation.frame.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation scope:=ArithmeticParallelPassData.scope.
Local Ltac carried m H law:=let e:=fresh in pose proof (m _ H) as e;rewrite law in e;exact e.
Definition input G p b n t d u (F:settings G p) (R:derives G (read p b n t d u)):derives G (scope (p 5) (tables p) n t).
Proof. eapply (ArithmeticReadbackParallelExpansion.scope G p (ArithmeticReadbackScopeSyntax.read_kind b) n t d u F);unfold ArithmeticReadbackParallelExpansion.given;rewrite ArithmeticReadbackScopeSyntax.read_operation;exact R. Defined.
Definition compare G p r b n t d u y L a K (F:settings G p) (N:derives G (viewed p)) (Q:derives G (obs r))
 (R:derives G (read p b n t d u)) (T:derives G (hist (r 0) (r 5) n t y (p 10) L)) (O:derives G (history p n t a K)) (Y:derives G (fixed p n y)):derives G (Eq y a).
Proof.
 eapply (eliminate 1 (p 7));[|exact (ArithmeticDigitTotality.total G (p 7) (p 6) (p 4))];unfold raise.
 match goal with |-derives ?C _=>assert (m:mv G C (fun j=>1+j)) by apply ArithmeticFusedZeroFrameWitnesses.raised end.
 pose (q:=ren (fun j=>1+j) p);pose proof (lift _ _ _ _ m F) as ff.
 eapply (ArithmeticReadbackIndependentHistory.endpoint _ (tables q) (ren (fun j=>1+j) r) (world q) (q 4) (q 5) (q 6) (q 7) (up 1 n) (up 1 t) (up 1 y) (q 10) (up 1 L) (up 1 a) (up 1 K) (q 8) (q 9) (q 4) (Var 0) (q 19) (q 20) (q 21) (q 18) (q 22)).
 - exact (prepared ff). - carried m Q ArithmeticParallelPassObservation.frame_rename. - apply (frame _ _ ff). - exact (segment _ _ ff).
 - exact (funded _ _ ff). - apply reflexive. - exact (front _ _ ff). - apply here.
 - exact (m _ (source_size _ _ _ _ _ _ _ F R)).
 - carried m (input _ _ _ _ _ _ _ F R) ArithmeticParallelPassData.scope_rename.
 - carried m T ArithmeticNormalHistorySyntax.history_rename. - carried m O history_rename.
 - carried m N viewed_rename. - carried m Y fixed_rename.
Defined.
Theorem independent G p r b n t d u y L (F:settings G p) (N:derives G (viewed p)) (Q:derives G (obs r))
 (R:derives G (read p b n t d u)) (T:derives G (hist (r 0) (r 5) n t y (p 10) L)) (Y:derives G (fixed p n y)):derives G (Eq y u).
Proof.
 eapply (choose G p b n t d u _ F R);intros K f m a L0 O;cbn [rename_formula].
 pose proof (lift _ _ _ _ m F) as ff;pose proof (m _ N) as nn;rewrite viewed_rename in nn;pose proof (m _ R) as rr;rewrite read_rename in rr;pose proof (m _ Y) as yy;rewrite fixed_rename in yy.
 assert (E:derives K (Eq (rename_term f y) a)).
 {eapply (compare K (ren f p) (ren f r) b (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u) (rename_term f y) (rename_term f L) a L0);[exact ff|exact nn|carried m Q ArithmeticParallelPassObservation.frame_rename|exact rr|carried m T ArithmeticNormalHistorySyntax.history_rename|exact O|exact yy]. }
 eapply transitivity;[exact E|];eapply (ArithmeticReadbackParallelEndpoint.endpoint _ _ b _ _ _ _ a L0 ff nn rr O).
 exact (ArithmeticNormalReductionInvariant.move _ _ _ _ _ _ _ (eq_reflexivity _ _) E yy).
Qed.
Definition slots (P:nat->term) U Z C R h M b T j w l N Q m F d i:=match i with
 |0=>U|1=>Z|2=>C|3=>R|4=>h|5=>M|6=>b|7=>T|8=>j|9=>w|10=>l
 |11=>P 0|12=>P 1|13=>P 2|14=>P 3|15=>P 4|16=>P 5|17=>P 6
 |18=>F|19=>N|20=>Q|21=>m|22=>d|_=>Zero end.
Theorem endpoint G P r U Z C R h M base T j w l N Q m F width b n t cert u y L
 (RM:derives G (model C R (Succ C))) (ReadModel:derives G (ArithmeticNormalizedFacts.model U R (Succ C) Z (Succ U)))
 (Prepared:derives G (ArithmeticParallelPassBounds.ready M P)) (Tower:derives G (ArithmeticTowerSyntax.segment h M base T)) (Room:derives G (Le (last j l) h))
 (Start:derives G (ArithmeticBoundedDigits.digitF T base j w)) (Size:derives G (Le (Add U U) w))
 (NormalModel:derives G (ArithmeticNormalizedFacts.model N Q m F width)) (PassModel:derives G (obs r))
 (Read:derives G (fact Z (Succ U) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op b)) [n;t;cert;u]))
 (History:derives G (hist (r 0) (r 5) n t y l L)) (Normal:derives G (ArithmeticNormalReductionInvariant.normal F width n y)):derives G (Eq y u).
Proof.
 pose (p:=slots P U Z C R h M base T j w l N Q m F width).
 eapply (independent G p r b n t cert u y L);[constructor;assumption|exact NormalModel|exact PassModel|exact Read|exact History|exact Normal].
Qed.
Theorem funded G r U Z C R h M base T j w l N Q m F width b n t cert u y L
 (RM:derives G (model C R (Succ C))) (ReadModel:derives G (ArithmeticNormalizedFacts.model U R (Succ C) Z (Succ U)))
 (Tower:derives G (ArithmeticTowerSyntax.segment h M base T)) (Room:derives G (Le (last j l) h))
 (Start:derives G (ArithmeticBoundedDigits.digitF T base j w)) (Size:derives G (Le (Add U U) w))
 (NormalModel:derives G (ArithmeticNormalizedFacts.model N Q m F width)) (PassModel:derives G (obs r))
 (Read:derives G (fact Z (Succ U) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op b)) [n;t;cert;u]))
 (History:derives G (hist (r 0) (r 5) n t y l L)) (Normal:derives G (ArithmeticNormalReductionInvariant.normal F width n y)):derives G (Eq y u).
Proof.
 eapply (ArithmeticParallelPassModels.all_tables G M);intros K f P mv _ prep;cbn [rename_formula].
 eapply (endpoint K P (ren f r) (rename_term f U) (rename_term f Z) (rename_term f C) (rename_term f R) (rename_term f h) (rename_term f M) (rename_term f base) (rename_term f T) (rename_term f j) (rename_term f w) (rename_term f l) (rename_term f N) (rename_term f Q) (rename_term f m) (rename_term f F) (rename_term f width) b (rename_term f n) (rename_term f t) (rename_term f cert) (rename_term f u) (rename_term f y) (rename_term f L)).
 - carried mv RM model_rename. - carried mv ReadModel ArithmeticNormalizedFacts.model_rename. - exact prep.
 - carried mv Tower ArithmeticTowerRowSyntax.segment_rename. - exact (mv _ Room). - carried mv Start ArithmeticBoundedDigitSubstitution.bounded_digit_rename. - exact (mv _ Size).
 - carried mv NormalModel ArithmeticNormalizedFacts.model_rename. - carried mv PassModel ArithmeticParallelPassObservation.frame_rename. - carried mv Read fact_rename.
 - carried mv History ArithmeticNormalHistorySyntax.history_rename. - carried mv Normal ArithmeticNormalReductionInvariant.normal_rename.
Qed.
End ArithmeticReadbackIndependentEndpoint.
Print Assumptions ArithmeticReadbackIndependentEndpoint.endpoint.
Print Assumptions ArithmeticReadbackIndependentEndpoint.funded.
