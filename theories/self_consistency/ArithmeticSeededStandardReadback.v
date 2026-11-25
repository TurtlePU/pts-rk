(** Read back the source of a counted Standard prefix whose endpoint
    starts an original contextual history ending in a normal form. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticModelCarrier
 ArithmeticRelativeModelCarrier ArithmeticSuccessorDeductions ArithmeticGreedyStandardReadback ArithmeticGreedySeparateReadback ArithmeticGreedyStandardAdvance
 ArithmeticGreedyStandardCount ArithmeticGreedyStandardHistorySyntax ArithmeticSeededStandardHistory ArithmeticTermTowerBounds ArithmeticReplacementCodeBudget
 ArithmeticRawExponentBudget ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAffineIterationEnvelope ArithmeticConstructedStandardReadbackSyntax
 ArithmeticConstructedStandardReadback ArithmeticOriginalStepProgram ArithmeticNormalHistorySyntax ArithmeticStandardBoundedPrefix ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSeededStandardReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation common:=ArithmeticStandardChainSyntax.common.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain.
Local Abbreviation bound:=ArithmeticGreedySeparateReadback.budget.
Local Abbreviation cap:=ArithmeticGreedyStandardCount.count.
Local Abbreviation out:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation sf:=ArithmeticStandardProgram.fact.
Local Abbreviation orig:=ArithmeticOriginalStepProgram.model.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation norm:=ArithmeticNormalizedFacts.fact.
Local Abbreviation normal_model:=ArithmeticNormalizedFacts.model.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Local Ltac part:=first [apply reflexive|apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[|apply ArithmeticDigitBounds.extend_left];part].
Definition clock G V j:derives G (Le j (cap V j)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.product_lower,ArithmeticRawExponentBudget.successor_positive|apply ArithmeticReplacementCodeBudget.exponent_lower]. Defined.
Definition quote G p (M:derives G (common (p 0) (p 1) (p 2) (p 3) (p 4))) (H:derives G (ArithmeticGreedyStandardHistorySyntax.goal p))
 (N:derives G (norm (p 2) (Succ(p 0)) ArithmeticNormalizedProgram.Normal [p 13;p 15])):derives G (out (p 0) (p 13) (p 14) (p 15)).
Proof.
 pose proof (and_right _ _ _ H) as h;unfold ArithmeticStandardBoundedPrefix.result in h;eapply ex_elim;[exact h|];unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename.
 match goal with |-derives (?A::?K) _=>assert (m:ArithmeticFusedZeroFrameWitnesses.move G (A::K) S) by (intros F X;apply under,renaming;exact X) end.
 eapply (ArithmeticConstructedStandardReadback.from_point _ (shift_term(p 0)) (shift_term(p 1)) (shift_term(p 2)) (shift_term(p 3))
 (shift_term(p 4)) (shift_term(p 13)) (shift_term(p 14)) (Var 0) (shift_term(p 15)));apply and_intro;[carry m M ArithmeticStandardChainSyntax.common_rename|
 apply and_intro;[eapply and_right;apply here|carry m N ArithmeticNormalizedFacts.fact_rename]].
Defined.
Definition tables G W V I J N NI HI VI R Q A0 F0 H0 S0 T C n s j y u l L B A F H S X
 (Width:derives G (Le (bound W V I J N n s (Add j l)) B)) (MR:derives G (model W R (Succ W))) (MQ:derives G (orig V R (Succ W) Q))
 (PI:derives G (chain I NI HI VI A0 F0 H0 S0)) (SI:derives G (fact A0 (Succ I) Scope [n;s])) (Seed:derives G (sf VI S0 n s j y))
 (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N))) (T0:derives G (hist V Q n y u l L))
 (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;u])) (M:derives G (common B A F H S)) (OX:derives G (orig B A (Succ B) X)):
 derives G (out B n s u).
Proof.
 pose (p:=ArithmeticGreedyStandardReadback.slots W V N R Q C Zero n s u (Add j l) L B A F H S X).
 assert (width:derives G (Le (ArithmeticGreedyStandardReadback.carrier W V N n s (Add j l)) B)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact Width]).
 assert (i:derives G (Le I B)) by (eapply transitive;[|exact Width];unfold bound;part).
 assert (j0:derives G (Le J B)) by (eapply transitive;[|exact Width];unfold bound;part).
 assert (n0:derives G (Le N B)) by (eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier;part).
 pose proof (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ M) as mo.
 pose proof (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ PI) as mi.
 pose proof (ArithmeticModelCarrier.original_fact G I B A0 A Scope [n;s] i mi mo SI) as sc.
 assert (Budget:ArithmeticSeededStandardHistory.resources G p).
 {constructor;[constructor;[exact M|exact sc|unfold p,ArithmeticGreedyStandardReadback.slots,ArithmeticGreedyStandardReadback.data;part|
 unfold p,ArithmeticGreedyStandardReadback.slots,ArithmeticGreedyStandardReadback.data;part|eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier,p,ArithmeticGreedyStandardReadback.slots;part]|
 exact MR|exact MQ|exact OX|eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier;part|
 eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier;part|unfold p,ArithmeticGreedyStandardReadback.slots,ArithmeticGreedyStandardReadback.data;part]. }
 eapply (quote G p);[exact M|eapply (ArithmeticSeededStandardHistory.append G p y l j);[exact Budget|exact T0|apply reflexive|]|].
 - eapply (ArithmeticGreedyStandardAdvance.recover G p n s y (cap V j) j I NI HI VI A0 F0 H0 S0);[exact (ArithmeticSeededStandardHistory.core _ _ Budget)|exact PI|exact SI|exact Seed|apply clock|].
   eapply transitive;[apply ArithmeticAffineIterationEnvelope.monotone,ArithmeticAdditionCancellation.extend_right|exact (ArithmeticSeededStandardHistory.count_room _ _ Budget)].
 - eapply (ArithmeticRelativeModelCarrier.two_model_fact _ N B J B T A C F);[exact n0|exact j0|exact MJ|exact mo|exact MN|exact (ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ M)|exact NF].
Defined.
Theorem read G W V I J N NI HI VI R Q A0 F0 H0 S0 T C n s j y u l L B
 (Width:derives G (Le (bound W V I J N n s (Add j l)) B)) (MR:derives G (model W R (Succ W))) (MQ:derives G (orig V R (Succ W) Q))
 (PI:derives G (chain I NI HI VI A0 F0 H0 S0)) (SI:derives G (fact A0 (Succ I) Scope [n;s])) (Seed:derives G (sf VI S0 n s j y))
 (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N))) (T0:derives G (hist V Q n y u l L))
 (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;u])):derives G (out B n s u).
Proof.
 eapply (ArithmeticGreedySeparateReadback.observers G B);intros K f m A F H S X M OX;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename.
 eapply (tables K (rename_term f W) (rename_term f V) (rename_term f I) (rename_term f J) (rename_term f N) (rename_term f NI) (rename_term f HI) (rename_term f VI)
 (rename_term f R) (rename_term f Q) (rename_term f A0) (rename_term f F0) (rename_term f H0) (rename_term f S0) (rename_term f T) (rename_term f C)
 (rename_term f n) (rename_term f s) (rename_term f j) (rename_term f y) (rename_term f u) (rename_term f l) (rename_term f L) (rename_term f B) A F H S X).
 - pose proof (m _ Width) as z;cbn [rename_formula] in z;rewrite ArithmeticGreedySeparateReadback.budget_rename in z;exact z.
 - carry m MR model_rename. - carry m MQ ArithmeticOriginalStepProgram.model_rename. - carry m PI ArithmeticStandardChainSyntax.chain_rename.
 - carry m SI fact_rename. - carry m Seed ArithmeticStandardProgram.fact_rename. - carry m MJ model_rename.
 - carry m MN ArithmeticNormalizedFacts.model_rename. - carry m T0 ArithmeticNormalHistorySyntax.history_rename. - carry m NF ArithmeticNormalizedFacts.fact_rename.
 - exact M. - exact OX.
Qed.
End ArithmeticSeededStandardReadback.
Print Assumptions ArithmeticSeededStandardReadback.read.
