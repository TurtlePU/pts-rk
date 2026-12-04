(** Actual normal-step constructors and query bounds. Right-child guards are the existing normal-form facts; the application left guard is purely syntactic. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHornProofs ArithmeticHornModelSubstitution ArithmeticFiniteComprehension ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction ArithmeticHornInstanceSyntax ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases ArithmeticScopeConstructors ArithmeticNormalStepProgram ArithmeticPairDeductions.
Module ArithmeticNormalStepConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornProofs.ArithmeticHornProofs ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticNormalStepProgram.ArithmeticNormalStepProgram.

Definition field G V op xs i (H:derives G (Le (query op xs) V)) : derives G (Le (nth i xs Zero) V).
Proof. eapply transitive;[exact (call_field G (slot op) xs i)|exact H]. Defined.
Definition fact_field G V T op xs i (H:derives G (fact V T op xs)) : derives G (Le (nth i xs Zero) V).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ V) (slot op) xs i H). Defined.
Definition weak G V N m T n t d u (HM:derives G (model V N m T))
 (HF:derives G (ArithmeticNormalizedFacts.fact N m ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]))
 (BD:derives G (Le d V)) (HB:derives G (Le (query Step [n;t;u]) V)) : derives G (fact V T Step [n;t;u]).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program weak_rule 0 V N m T (Succ V)
 (fun i=>match i with 0=>n|1=>t|2=>d|_=>u end) (query Step [n;t;u]));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity| |apply successor_monotone;exact HB].
 - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia);cbn.
   + exact (field G V Step [n;t;u] 0 HB).
   + exact (field G V Step [n;t;u] 1 HB).
   + exact BD.
   + exact (field G V Step [n;t;u] 2 HB).
 - change (derives G (And (inst (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]) (predicate N m)) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HF|apply eq_reflexivity].
Defined.
Definition leaf G variable V N m T a (HM:derives G (model V N m T))
 (HB:derives G (Le (query NonLambda [unary (leaf_tag variable) a]) V)) : derives G (fact V T NonLambda [unary (leaf_tag variable) a]).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (nonlambda_leaf variable) (if variable then 8 else 7) V N m T (Succ V)
 (fun _=>a) (query NonLambda [unary (leaf_tag variable) a]));
 [destruct variable;reflexivity|exact HM| |destruct variable;apply eq_reflexivity|destruct variable;apply eq_reflexivity|destruct variable;apply eq_reflexivity|destruct variable;apply eq_reflexivity|apply successor_monotone;exact HB].
 intros z Hz;eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact (field G V NonLambda [unary (leaf_tag variable) a] 0 HB)].
Defined.
Definition node G application V N m T a b (HM:derives G (model V N m T))
 (HB:derives G (Le (query NonLambda [binary (nonlambda_tag application) a b]) V)) : derives G (fact V T NonLambda [binary (nonlambda_tag application) a b]).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (nonlambda_node application) (if application then 10 else 9) V N m T (Succ V)
 (fun i=>match i with 0=>a|_=>b end) (query NonLambda [binary (nonlambda_tag application) a b]));
 [destruct application;reflexivity|exact HM| |destruct application;apply eq_reflexivity|destruct application;apply eq_reflexivity|destruct application;apply eq_reflexivity|destruct application;apply eq_reflexivity|apply successor_monotone;exact HB].
 intros [|[|z]] Hz;try (destruct application;cbn in Hz;exfalso;lia).
 - eapply transitive;[apply forget_successor,first_bound|exact (field G V NonLambda [binary (nonlambda_tag application) a b] 0 HB)].
 - eapply transitive;[apply forget_successor,second_bound|exact (field G V NonLambda [binary (nonlambda_tag application) a b] 0 HB)].
Defined.
Definition left G q V N m T n a b c (HM:derives G (model V N m T))
 (HS:derives G (fact V T Step [n;a;c])) (HG:derives G (left_guard q V T a))
 (HB:derives G (Le (query Step [n;binary (tag q) a b;binary (tag q) c b]) V)) : derives G (fact V T Step [n;binary (tag q) a b;binary (tag q) c b]).
Proof.
 pose proof (field G V Step [n;binary (tag q) a b;binary (tag q) c b] 1 HB) as BS.
 pose proof (field G V Step [n;binary (tag q) a b;binary (tag q) c b] 2 HB) as BT.
 eapply (ArithmeticRelativeHornConstruction.instance G program (left_rule q) (match q with PiNode=>1|LamNode=>3|AppNode=>5 end) V N m T (Succ V) (fun i=>match i with 0=>n|1=>a|2=>b|_=>c end) (query Step [n;binary (tag q) a b;binary (tag q) c b]));
 [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| |destruct q;apply eq_reflexivity|apply successor_monotone;exact HB].
 - intros [|[|[|[|k]]]] HK;try (destruct q;cbn in HK;exfalso;lia);cbn.
   + exact (field G V Step [n;binary (tag q) a b;binary (tag q) c b] 0 HB).
   + eapply transitive;[apply forget_successor,first_bound|exact BS].
   + eapply transitive;[apply forget_successor,second_bound|exact BS].
   + eapply transitive;[apply forget_successor,first_bound|exact BT].
 - destruct q.
   + change (derives G (And (inst (query Step [n;a;c]) (predicate T (Succ V))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact HS|apply eq_reflexivity].
   + change (derives G (And (inst (query Step [n;a;c]) (predicate T (Succ V))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact HS|apply eq_reflexivity].
   + change (derives G (And (inst (query Step [n;a;c]) (predicate T (Succ V))) (And (inst (query NonLambda [a]) (predicate T (Succ V))) (Eq Zero Zero))));rewrite !predicate_inst.
     apply and_intro;[exact HS|apply and_intro;[exact HG|apply eq_reflexivity]].
Defined.
Definition right G q V N m T n a b c (HM:derives G (model V N m T))
 (HS:derives G (fact V T Step [next q n;b;c])) (HG:derives G (ArithmeticNormalizedFacts.fact N m (normal_op (first_normal q)) [n;a]))
 (HB:derives G (Le (query Step [n;binary (tag q) a b;binary (tag q) a c]) V)) : derives G (fact V T Step [n;binary (tag q) a b;binary (tag q) a c]).
Proof.
 pose proof (field G V Step [n;binary (tag q) a b;binary (tag q) a c] 1 HB) as BS.
 pose proof (field G V Step [n;binary (tag q) a b;binary (tag q) a c] 2 HB) as BT.
 eapply (ArithmeticRelativeHornConstruction.instance G program (right_rule q) (match q with PiNode=>2|LamNode=>4|AppNode=>6 end) V N m T (Succ V) (fun i=>match i with 0=>n|1=>a|2=>b|_=>c end) (query Step [n;binary (tag q) a b;binary (tag q) a c]));
 [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| | |apply successor_monotone;exact HB].
 - intros [|[|[|[|k]]]] HK;try (destruct q;cbn in HK;exfalso;lia);cbn.
   + exact (field G V Step [n;binary (tag q) a b;binary (tag q) a c] 0 HB).
   + eapply transitive;[apply forget_successor,first_bound|exact BS].
   + eapply transitive;[apply forget_successor,second_bound|exact BS].
   + eapply transitive;[apply forget_successor,second_bound|exact BT].
 - destruct q;match type of HS with derives _ (fact _ _ Step ?xs)=>change (derives G (And (inst (query Step xs) (predicate T (Succ V))) (Eq Zero Zero))) end;rewrite predicate_inst;(apply and_intro;[exact HS|apply eq_reflexivity]).
 - destruct q;match type of HG with derives _ (ArithmeticNormalizedFacts.fact _ _ ?op ?xs)=>change (derives G (And (inst (ArithmeticNormalizedProgram.query op xs) (predicate N m)) (Eq Zero Zero))) end;rewrite predicate_inst;(apply and_intro;[exact HG|apply eq_reflexivity]).
Defined.

End ArithmeticNormalStepConstructors.
