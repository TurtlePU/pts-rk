(** Chain a counted Standard reduction into the literal greedy suffix.
    Every table in the prefix may differ from those in the suffix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGreedyResidualReadback
 ArithmeticGreedySeparateReadback ArithmeticGreedySweepHistorySyntax ArithmeticGreedySweepHistory ArithmeticSeededStandardReadback
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalStepProgram ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticConstructedStandardReadbackSyntax ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile ArithmeticFusedZeroFrameWitnesses ArithmeticAdditionOrder.
Module ArithmeticSeededGreedyReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation slots:=ArithmeticGreedyResidualReadback.slots.
Local Abbreviation width:=ArithmeticGreedySweepHistorySyntax.carrier.
Local Abbreviation fee:=ArithmeticGreedySweepHistorySyntax.fee.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation orig:=ArithmeticOriginalStepProgram.model.
Local Abbreviation norm:=ArithmeticNormalizedFacts.fact.
Local Abbreviation normal_model:=ArithmeticNormalizedFacts.model.
Local Abbreviation out:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition start (z:nat->term) n s j y:=And (ArithmeticStandardChainSyntax.chain (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7))
 (And (fact (z 4) (Succ(z 0)) Scope [n;s]) (ArithmeticStandardProgram.fact (z 3) (z 7) n s j y)).
Lemma start_ren z n s j y f:rename_formula f (start z n s j y)=start (ren f z) (rename_term f n) (rename_term f s) (rename_term f j) (rename_term f y).
Proof. unfold start;cbn [rename_formula];rewrite ArithmeticStandardChainSyntax.chain_rename,fact_rename,ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Definition budget q I J N n s j r:=let p:=slots q n Zero Zero r Zero Zero in ArithmeticGreedySeparateReadback.budget (q 2) (width p) I J N n s (Add j (fee p r)).
Lemma budget_ren q I J N n s j r f:rename_term f (budget q I J N n s j r)=budget (ren f q) (rename_term f I) (rename_term f J)
 (rename_term f N) (rename_term f n) (rename_term f s) (rename_term f j) (rename_term f r).
Proof. unfold budget;rewrite ArithmeticGreedySeparateReadback.budget_rename;reflexivity. Qed.
Definition with_walk G q z J T N C n s j y v r L Q k (JK:derives G (Le j k)) (M:derives G (frame q)) (Qm:derives G (orig (width (slots q n y v r L Q)) (q 1) (Succ(q 2)) Q))
 (A:derives G (start z n s j y)) (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N)))
 (H:derives G (hist (q 0) (q 5) n y v r L)) (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;v])):
 derives G (out (budget q (z 0) J N n s k r) n s v).
Proof.
 pose (p:=slots q n y v r L Q);assert (mm:derives G (ArithmeticGreedySweepHistorySyntax.models p)) by (apply and_intro;[exact M|exact Qm]).
 pose proof (ArithmeticGreedySweepHistory.serialize G p mm H) as D.
 eapply (eliminate 2 _);[|exact D];unfold raise;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,budget_ren.
 match goal with |-derives (?A0::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticNormalHistorySyntax.storage (width p)) G A0) as m end.
 set (f:=fun i=>2+i);pose (q':=ren f q);pose (z':=ren f z);pose proof (m _ A) as a;rewrite start_ren in a.
 eapply (ArithmeticSeededStandardReadback.read _ (q' 2) (up 2 (width p)) (z' 0) (up 2 J) (up 2 N) (z' 1) (z' 2) (z' 3)
 (q' 1) (up 2 Q) (z' 4) (z' 5) (z' 6) (z' 7) (up 2 T) (up 2 C) (up 2 n) (up 2 s) (up 2 j) (up 2 y) (up 2 v) (Var 1) (Var 0)).
 - apply ArithmeticGreedySeparateReadback.monotone,ArithmeticAdditionOrder.monotone;[exact (m _ JK)|eapply and_left;apply here].
 - pose proof (m _ M) as m1;rewrite ArithmeticParallelPassObservation.frame_rename in m1;eapply and_left;exact m1.
 - carry m Qm ArithmeticOriginalStepProgram.model_rename. - eapply and_left;exact a. - eapply and_left;eapply and_right;exact a. - do 2 eapply and_right;exact a.
 - carry m MJ model_rename. - carry m MN ArithmeticNormalizedFacts.model_rename. - eapply and_right;apply here. - carry m NF ArithmeticNormalizedFacts.fact_rename.
Defined.
Definition from_trace G q z J T N C n s j y v r L k (JK:derives G (Le j k)) (M:derives G (frame q)) (A:derives G (start z n s j y))
 (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N)))
 (H:derives G (hist (q 0) (q 5) n y v r L)) (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;v])):
 derives G (out (budget q (z 0) J N n s k r) n s v).
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalStepProgram.exists_model G (width (slots q n y v r L Zero)) (q 1) (Succ(q 2)))|].
 unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,budget_ren.
 match goal with |-derives (?A0::?K) _=>assert (m:move G (A0::K) S) by (intros X D;apply under,renaming;exact D) end.
 eapply (with_walk _ (ren S q) (ren S z) (shift_term J) (shift_term T) (shift_term N) (shift_term C) _ _ _ _ _ _ (shift_term L) (Var 0) (shift_term k));[exact (m _ JK)| | | | | | |].
 - carry m M ArithmeticParallelPassObservation.frame_rename. - eapply and_right;apply here. - carry m A start_ren. - carry m MJ model_rename.
 - carry m MN ArithmeticNormalizedFacts.model_rename. - carry m H ArithmeticNormalHistorySyntax.history_rename. - carry m NF ArithmeticNormalizedFacts.fact_rename.
Defined.
Theorem from_prefix_at G q z J T N C n s j y v r k (JK:derives G (Le j k)) (M:derives G (frame q)) (A:derives G (start z n s j y))
 (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N)))
 (H:derives G (prefix (q 0) (q 5) n y v r)) (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;v])):
 derives G (out (budget q (z 0) J N n s k r) n s v).
Proof.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,budget_ren.
 match goal with |-derives (?A0::?K) _=>assert (m:move G (A0::K) S) by (intros X D;apply under,renaming;exact D) end.
 eapply (from_trace _ (ren S q) (ren S z) (shift_term J) (shift_term T) (shift_term N) (shift_term C) _ _ _ _ _ _ (Var 0) (shift_term k));[exact (m _ JK)| | | | | |].
 - carry m M ArithmeticParallelPassObservation.frame_rename. - carry m A start_ren. - carry m MJ model_rename.
 - carry m MN ArithmeticNormalizedFacts.model_rename. - eapply and_right;apply here. - carry m NF ArithmeticNormalizedFacts.fact_rename.
Qed.
Theorem from_prefix G q z J T N C n s j y v r (M:derives G (frame q)) (A:derives G (start z n s j y))
 (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N)))
 (H:derives G (prefix (q 0) (q 5) n y v r)) (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;v])):
 derives G (out (budget q (z 0) J N n s j r) n s v).
Proof. exact (from_prefix_at G q z J T N C n s j y v r j (reflexive _ _) M A MJ MN H NF). Qed.
End ArithmeticSeededGreedyReadback.
Print Assumptions ArithmeticSeededGreedyReadback.from_prefix.
