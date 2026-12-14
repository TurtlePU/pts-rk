(** An actual finite history of greedy sweeps to an observed normal term
    constructs a literal ReadN certificate of its input in elementary
    arithmetic. The sweep count is an argument to a fixed elementary bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
 ArithmeticGreedyWalkWitness ArithmeticGreedySweepHistorySyntax ArithmeticGreedySweepHistory ArithmeticGreedyStandardReadback ArithmeticGreedyStandardCount
 ArithmeticAffineIterationEnvelope ArithmeticTermTowerBounds ArithmeticCommonStandardChain ArithmeticFiniteSetActions ArithmeticConstructedStandardReadbackSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalStepProgram
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation.
Module ArithmeticGreedySweepReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticGreedySweepHistorySyntax.ArithmeticGreedySweepHistorySyntax.
Local Abbreviation out:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation read_budget:=ArithmeticGreedyStandardReadback.carrier.
Local Abbreviation traced:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation norm:=ArithmeticNormalizedFacts.fact.
Local Abbreviation normal_model:=ArithmeticNormalizedFacts.model.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Ltac carry m H law:=let x:=fresh in pose proof (m _ H) as x;rewrite law in x;exact x.
Definition read_bound G W V N n t l j (H:derives G (Le l j)):derives G (Le (read_budget W V N n t l) (read_budget W V N n t j)).
Proof. unfold read_budget,ArithmeticGreedyStandardReadback.data;do 4 apply ArithmeticAdditionOrder.right_monotone;apply ArithmeticTermTowerBounds.monotone;
 do 2 apply ArithmeticAdditionOrder.right_monotone;apply ArithmeticAffineIterationEnvelope.monotone;exact H. Defined.
Definition read_at G W V N R Q C n t u l L B (Cost:derives G (Le (read_budget W V N n t l) B))
 (MR:derives G (model W R (Succ W))) (MQ:derives G (ArithmeticOriginalStepProgram.model V R (Succ W) Q))
 (MN:derives G (normal_model N R (Succ W) C (Succ N))) (Scope0:derives G (fact R (Succ W) Scope [n;t]))
 (H:derives G (traced V Q n t u l L)) (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;u])):derives G (out B n t u).
Proof.
 pose proof (ArithmeticCommonStandardChain.construct G B) as Tables;unfold ArithmeticCommonStandardChain.package in Tables.
 eapply (eliminate 4 _);[|exact Tables];unfold raise;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename.
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 4 (ArithmeticFiniteSetActions.capacity (Succ B)) G A) as h end.
 eapply (ArithmeticGreedyStandardReadback.choose_step _ (up 4 W) (up 4 V) (up 4 N) (up 4 R) (up 4 Q) (up 4 C)
 (up 4 n) (up 4 t) (up 4 u) (up 4 l) (up 4 L) (up 4 B) (Var 3) (Var 2) (Var 1) (Var 0)).
 - pose proof (h _ Cost) as c;cbn [rename_formula] in c;rewrite ArithmeticGreedyStandardReadback.carrier_rename in c;exact c.
 - carry h MR model_rename. - carry h MQ ArithmeticOriginalStepProgram.model_rename.
 - carry h MN ArithmeticNormalizedFacts.model_rename. - carry h Scope0 fact_rename.
 - carry h H ArithmeticNormalHistorySyntax.history_rename. - carry h NF ArithmeticNormalizedFacts.fact_rename. - apply here.
Defined.
Definition budget (p:nat->term) N:=read_budget (p 2) (carrier p) N (p 8) (p 9) (fee p (p 11)).
Definition read_with_table G p N C (M:derives G (models p)) (H:derives G (trace p))
 (MN:derives G (normal_model N (p 1) (Succ (p 2)) C (Succ N))) (Scope0:derives G (fact (p 1) (Succ(p 2)) Scope [p 8;p 9]))
 (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [p 8;p 10])):derives G (out (budget p N) (p 8) (p 9) (p 10)).
Proof.
 pose proof (ArithmeticGreedySweepHistory.serialize G p M H) as W.
 eapply (eliminate 2 _);[|exact W];unfold raise;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename.
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticNormalHistorySyntax.storage (carrier p)) G A) as h end.
 pose (q:=ren (fun i=>2+i) p).
 pose proof (h _ M) as mm;rewrite models_rename in mm.
 eapply (read_at _ (q 2) (carrier q) (up 2 N) (q 1) (q 13) (up 2 C) (q 8) (q 9) (q 10) (Var 1) (Var 0)).
 - unfold budget;rewrite ArithmeticGreedyStandardReadback.carrier_rename;apply read_bound;eapply and_left;apply here.
 - eapply and_left;eapply and_left;exact mm. - eapply and_right;exact mm.
 - carry h MN ArithmeticNormalizedFacts.model_rename. - carry h Scope0 fact_rename.
 - eapply and_right;apply here. - carry h NF ArithmeticNormalizedFacts.fact_rename.
Defined.
Definition choose (p:nat->term) X i:=match i with 13=>X|_=>p i end.
Theorem construct G p N C (M:derives G (frame p)) (H:derives G (trace p))
 (MN:derives G (normal_model N (p 1) (Succ (p 2)) C (Succ N))) (Scope0:derives G (fact (p 1) (Succ(p 2)) Scope [p 8;p 9]))
 (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [p 8;p 10])):derives G (out (budget p N) (p 8) (p 9) (p 10)).
Proof.
 pose proof (ArithmeticOriginalStepProgram.exists_model G (carrier p) (p 1) (Succ(p 2))) as X.
 eapply ex_elim;[exact X|];unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename;unfold budget;rewrite ArithmeticGreedyStandardReadback.carrier_rename.
 match goal with |-derives (?A::?K) _=>assert (h:ArithmeticFusedZeroFrameWitnesses.move G (A::K) S) by (intros F Y;apply under,renaming;exact Y) end.
 eapply (read_with_table _ (choose (ren S p) (Var 0)) (shift_term N) (shift_term C)).
 - apply and_intro;[carry h M ArithmeticParallelPassObservation.frame_rename|eapply and_right;apply here].
 - carry h H trace_rename. - carry h MN ArithmeticNormalizedFacts.model_rename. - carry h Scope0 fact_rename.
 - carry h NF ArithmeticNormalizedFacts.fact_rename.
Qed.
End ArithmeticGreedySweepReadback.
Print Assumptions ArithmeticGreedySweepReadback.construct.
