From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGreedyWalkSyntax ArithmeticGreedyWalkCombine ArithmeticGreedyWalkBudget ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticReplacementCodeBudget ArithmeticOriginalStepProgram ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticStandardProgressSetup ArithmeticCheckerProgram ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticNormalHistorySyntax ArithmeticFusedZeroFrameWitnesses ArithmeticSuccessorDeductions.
Module ArithmeticGreedyWalkGraft.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticGreedyWalkSyntax.ArithmeticGreedyWalkSyntax ArithmeticGreedyWalkBudget.ArithmeticGreedyWalkBudget.
Local Abbreviation step:=ArithmeticOriginalStepProgram.fact. Local Abbreviation model:=ArithmeticOriginalStepProgram.model.
Local Abbreviation walk:=ArithmeticNormalHistorySyntax.result.
Definition place (left:bool) q:=if left then Left q else Right q.
Definition depth (left:bool) q n:=if left then n else next q n.
Lemma depth_rename left q n f:rename_term f (depth left q n)=depth left q (rename_term f n). Proof. destruct left;[reflexivity|apply next_rename]. Qed.
Definition rebase G B A R m S Q n x y (Room:derives G (Le B A)) (M:derives G (model B R m S)) (N:derives G (model A R m Q)) (E:derives G (step B S n x y)):derives G (step A Q n x y).
Proof. apply and_intro;[eapply transitive;[eapply and_left;exact E|apply ArithmeticSuccessorDeductions.successor_monotone;exact Room]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[eapply (ArithmeticRelativeModelCarrier.included_models _ ArithmeticOriginalStepProgram.program B A R m R m S Q);[exact Room|apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|exact M|exact N]|eapply and_left;exact E|eapply and_right;exact E].
Defined.
Definition edge G V t a q left R m S Q n s x y (D:derives G (Le (Succ a) t)) (N:derives G (Le n V)) (T:derives G (Le s V))
 (MS:derives G (model (region V a) R m S)) (MQ:derives G (model (region V t) R m Q)) (E:derives G (step (region V a) S (depth left q n) x y)):
 derives G (step (region V t) Q n (lift (place left q) s x) (lift (place left q) s y)).
Proof.
 pose proof (small G V a) as sm;pose proof (ArithmeticReplacementCodeBudget.input_lower G Zero (price V a)) as gain.
 pose proof (transitive _ _ _ _ sm gain) as z.
 pose proof (padded _ _ _ sm (member _ _ a _ T)) as ss.
 pose proof (padded _ _ _ sm (reflects _ _ _ (field_bound G S (Succ(region V a)) Context [depth left q n;x;y] 1 E))) as xx.
 pose proof (padded _ _ _ sm (reflects _ _ _ (field_bound G S (Succ(region V a)) Context [depth left q n;x;y] 2 E))) as yy.
 pose proof (rebase G _ _ R m S Q _ x y (monotone _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ D)) MS MQ E) as child.
 destruct left;[eapply ArithmeticOriginalStepProgram.left|eapply ArithmeticOriginalStepProgram.right];[exact MQ|exact child| |exact MQ|exact child|];
 eapply (room G V a t n _ _ D (member _ _ a _ N));apply mixed;assumption.
Defined.
Definition graft G V t a q left R m S Q n s x y end0 j (D:derives G (Le (Succ a) t)) (N:derives G (Le n V)) (T:derives G (Le s V))
 (MS:derives G (model (region V a) R m S)) (MQ:derives G (model (region V t) R m Q))
 (Child:derives G (walk (region V a) S (depth left q n) x y a))
 (Tail:derives G (walk (region V t) Q n (lift (place left q) s y) end0 j)) (Amount:derives G (Le (Add j a) (region V t))):
 derives G (walk (region V t) Q n (lift (place left q) s x) end0 (Add j a)).
Proof.
 eapply ArithmeticGreedyWalkCombine.combine;[exact Child|exact Tail|exact Amount|].
 intros K f h b c e;cbn [ArithmeticGreedyWalkCombine.values] in e|-*;rewrite depth_rename in e.
 pose proof (h _ MS) as mm;rewrite ArithmeticOriginalStepProgram.model_rename in mm;pose proof (h _ MQ) as nn;rewrite ArithmeticOriginalStepProgram.model_rename in nn.
 eapply (edge K (rename_term f V) (rename_term f t) (rename_term f a) q left (rename_term f R) (rename_term f m) (rename_term f S) (rename_term f Q) (rename_term f n) (rename_term f s) b c);[exact (h _ D)|exact (h _ N)|exact (h _ T)|exact mm|exact nn|exact e].
Defined.
End ArithmeticGreedyWalkGraft.
Print Assumptions ArithmeticGreedyWalkGraft.graft.
