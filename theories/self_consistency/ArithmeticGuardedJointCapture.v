(** At an actual beta firing, project the body history directly from the
    function history in its original table. The firing body and argument
    may both reduce before their ordinary terminal substitution is normal. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelRoundResources ArithmeticTowerFixedIteration
 ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile
 ArithmeticProjectedRawInput ArithmeticCapturedBetaEndpoint ArithmeticCapturedArgumentEndpoint ArithmeticGreedyReturningApplication ArithmeticGreedyProductProjection
 ArithmeticFusedSymbolicFixedHistory ArithmeticFusedSymbolicPlateauSweep ArithmeticGuardedSubstitutionSweep ArithmeticGuardedJointHistoryInstance.
Module ArithmeticGuardedJointCapture.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation beta:=ArithmeticParallelPassViewSyntax.beta.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation seg:=ArithmeticTowerSyntax.segment.
Local Abbreviation last:=ArithmeticParallelRoundResources.last. Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition funds h M B T j w n k f a:=And (seg h M B T)(And (Le (last (adv 155 j) k)h)
 (And (digit T B j w)(And (Le (Add n f)w)(Le (Add n a)w)))).
Lemma funds_ren h M B T j w n k b a g:rename_formula g (funds h M B T j w n k b a)=
 funds (rn g h)(rn g M)(rn g B)(rn g T)(rn g j)(rn g w)(rn g n)(rn g k)(rn g b)(rn g a).
Proof. unfold funds,last;cbn [rename_formula rename_term];rewrite ArithmeticTowerRowSyntax.segment_rename,ArithmeticTowerFixedIteration.advance_rename,ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity. Qed.
Definition data N p q s (v:nat->term):=And (conditions N)(And (frame p)(And (frame q)(And (frame s)
 (And (funds (v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)(v 8)(v 9))
 (And (Eq (v 10)(lam (v 14)(v 15)))(And (raw (syntax_bound N)(syntax_table N)(v 15)(v 11)(v 16))
 (And (nf N (v 6)(v 16))(And (beta p (v 8)(v 9)(v 12))
 (And (pre (p 0)(p 5)(v 6)(v 12)(v 13)(v 7))
 (And (pre (q 0)(q 5)(v 6)(v 8)(v 10)(v 7))(pre (s 0)(s 5)(v 6)(v 9)(v 11)(v 7)))))))))))).
Lemma data_ren N p q s v f:rename_formula f (data N p q s v)=data (rename_parameters f N)(ren f p)(ren f q)(ren f s)(ren f v).
Proof. unfold data;cbn [rename_formula];rewrite conditions_rename,!frame_rename,funds_ren,binary_rename,ArithmeticGuardedSubstitutionSweep.raw_ren,
 ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticParallelPassViewSyntax.beta_rename,!ArithmeticLambdaWorkerProfile.prefix_rename;reflexivity. Qed.
Local Ltac field h:=first [exact h|let x:=constr:(and_left _ _ _ h) in field x|let x:=constr:(and_right _ _ _ h) in field x].
Local Ltac lift m e law:=let H:=fresh in pose proof (m _ e) as H;rewrite law in H;exact H.
Definition body_size G n f A b w (shape:derives G (Eq f(lam A b)))(size:derives G (Le (Add n f)w)):derives G (Le (Add (Succ n)b)w).
Proof.
 eapply transitive;[|exact size];eapply left_equality;[apply symmetry|].
 - eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply symmetry,arithmetic,addition_successor].
 - apply ArithmeticAdditionOrder.right_monotone;eapply right_equality;[apply symmetry;exact shape|apply second_bound].
Qed.
Definition at_body G N p q s v A b b' L (d:derives G (data N p q s v))(sf:sc G (v 6)(v 8))(sa:sc G (v 6)(v 9))
 (shape:derives G (Eq (v 8)(lam A b)))(sub:derives G (raw (p 2)(p 1)b(v 9)(v 12)))(eq:derives G (Eq b'(v 15)))
 (steps:derives G (hist (q 0)(q 5)(Succ(v 6))b b' (v 7)L)):derives G (Eq (v 13)(v 16)).
Proof.
 eapply (ArithmeticCapturedArgumentEndpoint.open_path G s (v 6)(v 9)(v 11)(v 7));[field d|];intros J f K m seq.
 pose proof (m _ d) as z;rewrite data_ren in z;pose (v0:=ren f v).
 pose proof (m _ shape) as e;cbn [rename_formula] in e;rewrite binary_rename in e.
 pose (body_sc:=ArithmeticCapturedBetaEndpoint.body_scope J (v0 6)(v0 8)(rn f A)(rn f b)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sf) e).
 eapply (ArithmeticGuardedJointHistoryInstance.agree J (rename_parameters f N)(ren f q)(ren f s)(ren f p)(v0 0)(v0 1)(v0 2)(v0 3)(v0 4)(v0 5)
 (v0 6)(v0 7)(rn f b)(rn f b')(v0 9)(v0 11)(rn f L)K(rn f(p 2))(rn f(p 1))(rn f (syntax_bound N))(rn f (syntax_table N))(v0 12)(v0 16)(v0 13));
 [|exact body_sc|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)].
 constructor;first [field z|exact seq|lift m steps ArithmeticNormalHistorySyntax.history_rename|lift m sub ArithmeticGuardedSubstitutionSweep.raw_ren|
 solve [eapply original_model;field z]|solve [eapply (body_size _ _ _ _ _ _ e);field z]|idtac].
 eapply ArithmeticFactTransport.transport;[|match type of z with derives ?C _=>assert (H:derives C (raw (rn f(syntax_bound N))(rn f(syntax_table N))(v0 15)(v0 11)(v0 16))) by field z;exact H end];
 repeat first [split|apply eq_reflexivity|exact (symmetry _ _ _ (m _ eq))|exact tt].
Qed.
Definition at_lambda G N p q s v A b (d:derives G (data N p q s v))(sf:sc G (v 6)(v 8))(sa:sc G (v 6)(v 9))
 (shape:derives G (Eq (v 8)(lam A b)))(sub:derives G (raw (p 2)(p 1)b(v 9)(v 12))):derives G (Eq (v 13)(v 16)).
Proof.
 eapply (ArithmeticCapturedArgumentEndpoint.open_path G q (v 6)(v 8)(v 10)(v 7));[field d|];intros J f H m src.
 pose proof (m _ d) as z;rewrite data_ren in z.
 pose proof (m _ shape) as e;cbn [rename_formula] in e;rewrite binary_rename in e.
 pose (same:=ArithmeticFusedSymbolicPlateauSweep.rename_history J (ren f q) _ _ _ _ _ _ _ e (eq_reflexivity _ _) src).
 pose (head:=ArithmeticFusedSymbolicFixedHistory.project true J (ren f q)(rn f (v 6))(rn f A)(rn f b)(rn f(v 10))(rn f(v 7)) H ltac:(field z) same).
 eapply (ArithmeticGreedyProductProjection.Binder.open_projected TLam);[exact head|];intros C g a1 b1 L K move view.
 pose proof (move _ z) as d0;rewrite data_ren in d0. pose proof (move _ e) as e0;cbn [rename_formula] in e0;rewrite binary_rename in e0.
 pose proof (m _ sub) as sub0;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in sub0.
 eapply (at_body C _ (ren g (ren f p))(ren g (ren f q))(ren g (ren f s))(ren g (ren f v))(rn g(rn f A))(rn g(rn f b))b1 K d0).
 - apply (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sf)).
 - apply (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)).
 - exact e0.
 - lift move sub0 ArithmeticGuardedSubstitutionSweep.raw_ren.
 - eapply binary_second;eapply transitivity;[apply symmetry;eapply and_left;exact view|field d0].
 - do 2 eapply and_right;exact view.
Qed.
Theorem agree G N p q s v (d:derives G (data N p q s v))(sf:sc G (v 6)(v 8))(sa:sc G (v 6)(v 9)):derives G (Eq (v 13)(v 16)).
Proof. eapply (ArithmeticGreedyReturningApplication.open_beta G p (v 8)(v 9)(v 12));[field d|];intros J f A b m e rw.
 eapply (at_lambda J _ (ren f p)(ren f q)(ren f s)(ren f v) A b);[lift m d data_ren|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sf)|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)|exact e|exact rw].
Qed.
End ArithmeticGuardedJointCapture.
Print Assumptions ArithmeticGuardedJointCapture.agree.
