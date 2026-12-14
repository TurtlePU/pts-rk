(** Read back a residual of the actual source redex. The first sweep
    computes the raw substitution. Only the following sweeps are serialized.
    The source, pass, and endpoint observers may all be distinct. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticGreedyWalkBudget ArithmeticGreedyWalkWitness ArithmeticGreedySweepHistorySyntax ArithmeticGreedySweepHistory ArithmeticGreedySeparateReadback
 ArithmeticGreedyContractumScope ArithmeticConstructedStandardReadbackSyntax ArithmeticTermTowerBounds ArithmeticAdditionOrder ArithmeticDigitSubstitution
 ArithmeticGreedyStandardReadback ArithmeticParallelPassViewSyntax ArithmeticParallelPassObservation ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticLambdaWorkerProfile ArithmeticTypedSourceParallelContractum ArithmeticNormalHistorySyntax ArithmeticFusedZeroFrameWitnesses
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionRules ArithmeticDomainSyntax.
Module ArithmeticGreedyResidualReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation out:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation cap:=ArithmeticGreedySeparateReadback.budget.
Local Abbreviation width:=ArithmeticGreedySweepHistorySyntax.carrier.
Local Abbreviation fee:=ArithmeticGreedySweepHistorySyntax.fee.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation orig:=ArithmeticOriginalStepProgram.model.
Local Abbreviation norm:=ArithmeticNormalizedFacts.fact.
Local Abbreviation normal_model:=ArithmeticNormalizedFacts.model.
Local Abbreviation subbed:=ArithmeticParallelPassViewSyntax.contracted.
Local Ltac carry m H law:=let e:=fresh in pose proof (m _ H) as e;rewrite law in e;exact e.
Definition slots (q:nat->term) n t v r L Q i:=match i with 8=>n|9=>t|10=>v|11=>r|12=>L|13=>Q|_=>q i end.
Definition budget (q:nat->term) I J N n r:=let p:=slots q n Zero Zero r Zero Zero in cap (q 2) (width p) I J N n (q 0) (fee p r).
Lemma budget_ren q I J N n r f:rename_term f (budget q I J N n r)=budget (ren f q) (rename_term f I) (rename_term f J) (rename_term f N) (rename_term f n) (rename_term f r).
Proof. unfold budget;rewrite ArithmeticGreedySeparateReadback.budget_rename;reflexivity. Qed.
Definition source_cost G W V I J N n t u l (H:derives G (Le t u)):derives G (Le (cap W V I J N n t l) (cap W V I J N n u l)).
Proof. apply ArithmeticAdditionOrder.left_monotone;unfold ArithmeticGreedyStandardReadback.carrier;do 4 apply ArithmeticAdditionOrder.right_monotone;
 apply ArithmeticTermTowerBounds.monotone,ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.left_monotone;exact H. Defined.
Definition with_walk G q I U J T N C n t v r L Q (M:derives G (frame q)) (Qm:derives G (orig (width (slots q n t v r L Q)) (q 1) (Succ(q 2)) Q))
 (MI:derives G (model I U (Succ I))) (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N)))
 (Bound:derives G (Le t (q 0))) (SC:derives G (fact U (Succ I) Scope [n;t])) (H:derives G (hist (q 0) (q 5) n t v r L))
 (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;v])):derives G (out (budget q I J N n r) n t v).
Proof.
 pose (p:=slots q n t v r L Q).
 assert (mm:derives G (ArithmeticGreedySweepHistorySyntax.models p)) by (apply and_intro;[exact M|exact Qm]).
 pose proof (ArithmeticGreedySweepHistory.serialize G p mm H) as D.
 eapply (eliminate 2 _);[|exact D];unfold raise;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,budget_ren.
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticNormalHistorySyntax.storage (width p)) G A) as h end.
 pose (q':=ren (fun i=>2+i) q).
 eapply (ArithmeticGreedySeparateReadback.read_at _ (q' 2) (up 2 (width p)) (up 2 I) (up 2 J) (up 2 N) (q' 1)
 (up 2 Q) (up 2 U) (up 2 T) (up 2 C) (up 2 n) (up 2 t) (up 2 v) (Var 1) (Var 0)).
 - eapply transitive;[apply ArithmeticGreedySeparateReadback.monotone;eapply and_left;apply here|apply source_cost;exact (h _ Bound)].
 - pose proof (h _ M) as f;rewrite ArithmeticParallelPassObservation.frame_rename in f;eapply and_left;exact f.
 - carry h Qm ArithmeticOriginalStepProgram.model_rename. - carry h MI model_rename. - carry h MJ model_rename.
 - carry h MN ArithmeticNormalizedFacts.model_rename. - carry h SC fact_rename. - eapply and_right;apply here.
 - carry h NF ArithmeticNormalizedFacts.fact_rename.
Defined.
Definition from_trace G q I U J T N C n t v r L (M:derives G (frame q)) (MI:derives G (model I U (Succ I)))
 (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N)))
 (Bound:derives G (Le t (q 0))) (SC:derives G (fact U (Succ I) Scope [n;t])) (H:derives G (hist (q 0) (q 5) n t v r L))
 (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;v])):derives G (out (budget q I J N n r) n t v).
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalStepProgram.exists_model G (width (slots q n t v r L Zero)) (q 1) (Succ(q 2)))|].
 unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,budget_ren.
 match goal with |-derives (?A::?K) _=>assert (h:move G (A::K) S) by (intros F Y;apply under,renaming;exact Y) end.
 eapply (with_walk _ (ren S q) (shift_term I) (shift_term U) (shift_term J) (shift_term T) (shift_term N) (shift_term C) _ _ _ _ (shift_term L) (Var 0)).
 - carry h M ArithmeticParallelPassObservation.frame_rename. - eapply and_right;apply here.
 - carry h MI model_rename. - carry h MJ model_rename. - carry h MN ArithmeticNormalizedFacts.model_rename.
 - exact (h _ Bound). - carry h SC fact_rename. - carry h H ArithmeticNormalHistorySyntax.history_rename. - carry h NF ArithmeticNormalizedFacts.fact_rename.
Defined.
Definition from_prefix G q I U J T N C n t v r (M:derives G (frame q)) (MI:derives G (model I U (Succ I)))
 (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N)))
 (Bound:derives G (Le t (q 0))) (SC:derives G (fact U (Succ I) Scope [n;t])) (H:derives G (prefix (q 0) (q 5) n t v r))
 (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;v])):derives G (out (budget q I J N n r) n t v).
Proof.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,budget_ren.
 match goal with |-derives (?A::?K) _=>assert (h:move G (A::K) S) by (intros F Y;apply under,renaming;exact Y) end.
 eapply (from_trace _ (ren S q) (shift_term I) (shift_term U) (shift_term J) (shift_term T) (shift_term N) (shift_term C) _ _ _ _ (Var 0)).
 - carry h M ArithmeticParallelPassObservation.frame_rename. - carry h MI model_rename. - carry h MJ model_rename.
 - carry h MN ArithmeticNormalizedFacts.model_rename. - exact (h _ Bound). - carry h SC fact_rename.
 - eapply and_right;apply here. - carry h NF ArithmeticNormalizedFacts.fact_rename.
Defined.
End ArithmeticGreedyResidualReadback.
Print Assumptions ArithmeticGreedyResidualReadback.from_prefix.
