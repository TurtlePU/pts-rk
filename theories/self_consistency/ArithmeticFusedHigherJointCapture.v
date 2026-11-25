(** Read the positive suffix of a real application capture. When its
    firing-time body is already normal, any number of outstanding operand
    sweeps is compatible with the successful rank-one singleton. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile
 ArithmeticProjectedRawInput ArithmeticCapturedBetaEndpoint ArithmeticCapturedArgumentEndpoint ArithmeticGreedyProductProjection ArithmeticFusedSymbolicFixedHistory ArithmeticFusedSymbolicPlateauSweep
 ArithmeticFusedOuterPassSingleFrame ArithmeticFusedHigherSweepWorker ArithmeticFusedHigherSweepTerminal ArithmeticGuardedJointCapture ArithmeticFusedHigherNormalDigit
 ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistoryFrames ArithmeticFusedHigherJointEndpoint ArithmeticFusedHigherJointWorker ArithmeticApplicationResidualCases.
Module ArithmeticFusedHigherJointCapture.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture. Local Abbreviation funds:=ArithmeticGuardedJointCapture.funds. Local Abbreviation one:=(Succ Zero).
Local Abbreviation sf:=ArithmeticFusedOuterPassSingleFrame.work.
Definition capture p q s (v:nat->term):=And (frame p)(And (frame q)(And (frame s)
 (And (funds (v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)(v 8)(v 9))
 (And (Eq (v 7)(Succ(v 17)))(And (Eq (v 8)(lam (v 14)(v 15)))
 (cap p q s (v 6)(v 18)(v 13)(v 10)(v 11)(v 7)(v 12)(v 8)(v 9))))))).
Lemma capture_ren p q s v f:rename_formula f (capture p q s v)=capture (ren f p)(ren f q)(ren f s)(ren f v).
Proof. unfold capture,cap;cbn [rename_formula];rewrite !frame_rename,ArithmeticGuardedJointCapture.funds_ren,binary_rename,ArithmeticParallelPassViewSyntax.beta_rename,!ArithmeticLambdaWorkerProfile.prefix_rename;reflexivity. Qed.
Definition data N p q s v:=And (capture p q s v)(And (conditions N)(And (nf N (Succ(v 6))(v 15))
 (And (nf N (v 6)(v 11))(sf N ArithmeticHereditaryProgram.SubstituteForm [one;Zero;v 6;v 15;v 11;v 16])))).
Lemma data_ren N p q s v f:rename_formula f (data N p q s v)=data (rename_parameters f N)(ren f p)(ren f q)(ren f s)(ren f v).
Proof. unfold data,sf;cbn [rename_formula];rewrite capture_ren,conditions_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Local Ltac field h:=first [exact h|let x:=constr:(and_left _ _ _ h) in field x|let x:=constr:(and_right _ _ _ h) in field x].
Local Ltac lift m h law:=let z:=fresh in pose proof (m _ h) as z;rewrite law in z;exact z.
Definition terminal G N p q s v b L K (d:derives G (data N p q s v))(sb:sc G (Succ(v 6))(v 15))(sa:sc G (v 6)(v 9))(sy:sc G (v 6)(v 11))
 (body:derives G (hist (q 0)(q 5)(Succ(v 6))(v 15)b(v 7)L))(arg:derives G (hist (s 0)(s 5)(v 6)(v 9)(v 11)(v 7)K)):derives G (Eq (v 13)(v 16)).
Proof.
 eapply (ArithmeticFusedHigherJointWorker.choose G N (v 6)(v 15)(v 11)(v 16));[field d|field d|field d|exact sb|exact sy|field d|].
 intros J f e t m me rw end0;pose proof (m _ d) as d0;rewrite data_ren in d0;pose (v0:=ren f v).
 pose proof (m _ body) as h;rewrite ArithmeticNormalHistorySyntax.history_rename in h.
 pose proof (m _ arg) as a;rewrite ArithmeticNormalHistorySyntax.history_rename in a.
 assert (P:derives J (Le one (v0 7))).
 { eapply right_equality;[apply symmetry;assert (same:derives J (Eq (v0 7)(Succ(v0 17)))) by field d0;exact same|apply ArithmeticSuccessorDeductions.successor_monotone,zero]. }
 pose (digit:=ArithmeticFusedHigherNormalDigit.at_digit J (rename_parameters f N)(ren f q)(Succ(v0 6))(v0 15)(rn f b)(v0 7)(rn f L)one ltac:(field d0)ltac:(field d0)ltac:(field d0)h P).
 eapply (ArithmeticFusedHigherJointEndpoint.agree J (rename_parameters f N)(ren f q)(ren f s)(ren f p)e (v0 0)(v0 1)(v0 2)(v0 3)(v0 4)(v0 5)
 (v0 6)(v0 7)(v0 17)(v0 15)(rn f b)(v0 9)(v0 11)(rn f L)(rn f K)(v0 15)(v0 12)t(v0 16)(v0 13));
 [|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)].
 constructor;first [field d0|exact me|exact h|exact a|exact digit|exact rw|solve [apply or_right;exact end0]|
 solve [eapply (ArithmeticFusedHigherJointWorker.normal J (rename_parameters f N)(v0 6)(v0 15)(v0 11)(v0 16));field d0]|
 solve [eapply (ArithmeticFusedHigherSweepTerminal.body J (ren f p)(v0 8)(v0 9)(v0 12)(v0 14)(v0 15));field d0]|
 solve [eapply (ArithmeticGuardedJointCapture.body_size J (v0 6)(v0 8)(v0 14)(v0 15)(v0 5));field d0]].
Qed.
Definition at_body G N p q s v b L (d:derives G (data N p q s v))(sb:sc G (Succ(v 6))(v 15))(sa:sc G (v 6)(v 9))(sy:sc G (v 6)(v 11))
 (body:derives G (hist (q 0)(q 5)(Succ(v 6))(v 15)b(v 7)L)):derives G (Eq (v 13)(v 16)).
Proof.
 eapply (ArithmeticCapturedArgumentEndpoint.open_path G s (v 6)(v 9)(v 11)(v 7));[field d|];intros J f K m a.
 eapply (terminal J (rename_parameters f N)(ren f p)(ren f q)(ren f s)(ren f v)(rn f b)(rn f L) K);
 [lift m d data_ren|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sy)|lift m body ArithmeticNormalHistorySyntax.history_rename|exact a].
Defined.
Definition project G N p q s v (d:derives G (data N p q s v))(sb:sc G (Succ(v 6))(v 15))(sa:sc G (v 6)(v 9))(sy:sc G (v 6)(v 11)):derives G (Eq (v 13)(v 16)).
Proof.
 eapply (ArithmeticCapturedArgumentEndpoint.open_path G q (v 6)(v 8)(v 10)(v 7));[field d|];intros J f H m path.
 pose proof (m _ d) as d0;rewrite data_ren in d0;pose (u:=ren f v).
 assert (start:derives J (Eq (u 8)(lam (u 14)(u 15)))) by field d0.
 pose (h:=ArithmeticFusedSymbolicPlateauSweep.rename_history J (ren f q) _ _ _ _ _ _ _ start (eq_reflexivity _ _) path).
 pose (ends:=ArithmeticFusedSymbolicFixedHistory.project true J (ren f q)(u 6)(u 14)(u 15)(u 10)(u 7) H ltac:(field d0) h).
 eapply (ArithmeticGreedyProductProjection.Binder.open_projected TLam);[exact ends|];intros C g A b K L more seen.
 eapply (at_body C _ (ren g (ren f p))(ren g (ren f q))(ren g (ren f s))(ren g u)b L).
 - lift more d0 data_ren.
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)).
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)).
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sy)).
 - do 2 eapply and_right;exact seen.
Qed.
Theorem agree G N p q s v (d:derives G (data N p q s v))(sf:sc G (v 6)(v 8))(sa:sc G (v 6)(v 9)):derives G (Eq (v 13)(v 16)).
Proof.
 pose (sb:=ArithmeticCapturedBetaEndpoint.body_scope G (v 6)(v 8)(v 14)(v 15)sf ltac:(field d)).
 eapply (ArithmeticFusedHigherSweepWorker.scoped G N (v 6)(v 11));[field d|field d|];intros J f m sy.
 eapply (project J (rename_parameters f N)(ren f p)(ren f q)(ren f s)(ren f v));[lift m d data_ren|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)|exact sy].
Qed.
End ArithmeticFusedHigherJointCapture.
Print Assumptions ArithmeticFusedHigherJointCapture.agree.
