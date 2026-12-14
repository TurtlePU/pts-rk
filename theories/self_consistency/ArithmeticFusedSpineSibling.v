(** Consume the completed operand of a separate application branch in the
    original flat spine. When its value is a variable, the whole local
    typing entry is reconstructed; for general values the excluded lambda
    follows in the later source observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticSupportedLiftResult ArithmeticJointEnvironment ArithmeticFusedWorkerRow
 ArithmeticFusedSpineTelescope ArithmeticFusedSpineAdvance ArithmeticFusedSpineAllowance ArithmeticFusedSpineBudget
 ArithmeticFusedSpineLength ArithmeticFusedSpineIteration ArithmeticFusedSpineVariableResult ArithmeticFusedSpineImages ArithmeticFusedSpineReplay ArithmeticFusedCompactVariableOrigin
 ArithmeticFusedRetainedLambda ArithmeticTypedLiftFresh ArithmeticFactTransport ArithmeticFusedRankOneReplaceBound ArithmeticWorkerBodyRankOneResult ArithmeticFusedZeroSelection
 ArithmeticFusedDataEnvironment ArithmeticContextLookupModelSyntax ArithmeticNormalCallBounds ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticFusedZeroVisibleBudget
 ArithmeticUniformRawReplacement ArithmeticBinaryConstructors.
Module ArithmeticFusedSpineSibling.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation var:=(unary TVar).
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation run N op xs:=(ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) op xs).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition spine O P N m (f:nat->term):=let K:=src P in
 And (ArithmeticSupportedLiftResult.shifted K (f 4) (f 5)) (And (ArithmeticFusedSpineTelescope.context O (f 0) (f 1))
 (And (ArithmeticJointEnvironment.environment O K K m Zero (f 0) (f 1) (f 2) (f 3) (f 4)) (And (wf K (f 2) (f 3))
 (And (run N SubstituteForm [Zero;Zero;f 2;f 10;f 6;f 13]) (run N SubstituteForm [Zero;Zero;f 2;f 12;f 6;f 14]))))).
Definition finish G O P N m f (F:derives G (spine O P N m f)) (T:derives G (typed (src P) (f 2) (f 3) (f 6) (f 11))) (L:derives G (Not (lambda (f 6)))):
 derives G (ArithmeticFusedSpineAdvance.operation O P N m f).
Proof. unfold ArithmeticFusedSpineAdvance.operation;do 7 (apply and_intro;[first [assumption|get F]|]);get F. Defined.
Definition classified_input G O P N S m f (F:derives G (spine O P N m f)) (T:derives G (typed (src P) (f 2) (f 3) (f 6) (f 11)))
 (S0:derives G (conditions S)) (TS:derives G (typed S (f 2) (f 3) (f 6) (f 11))) (CL:derives G (classified S Zero (f 2) (f 3) (f 11))):
 derives G (ArithmeticFusedSpineAdvance.operation O P N m f).
Proof. exact (finish _ _ _ _ _ _ F T (ArithmeticFusedRetainedLambda.argument _ _ _ _ _ _ S0 TS CL)). Defined.
Definition visible w z D:=sum [z;D;ArithmeticWorkerBodyRankOneResult.code w;ArithmeticUniformRawReplacement.size z].
Definition heads w z n D:=let v:=visible w z D in sum [ArithmeticContextLookupModelSyntax.completion_limit (ArithmeticFusedDataEnvironment.context_limit n D);
 invoke Natural [v;v];invoke Scope [v;v];ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [v;v;v;v];ArithmeticNormalCallBounds.both_head v v].
Definition sibling K S w z n D:=And (conditions S) (And (Le (syntax_bound K) (syntax_bound S)) (And (Le (heads w z n D) (syntax_bound K)) (Le (heads w z n D) (normal_bound K)))).
Definition variable_room G K S w z n D a A (M:derives G (conditions K)) (V:derives G (sibling K S w z n D))
 (BN:derives G (Le n z)) (BA:derives G (Le (var a) (ArithmeticWorkerBodyRankOneResult.code w))) (BD:derives G (Le A (ArithmeticUniformRawReplacement.size z))):
 derives G (ArithmeticFusedSpineVariableResult.room K S n D a A).
Proof.
 pose (v:=visible w z D).
 assert (N:derives G (Le n v)) by (eapply transitive;[exact BN|unfold v,visible;ArithmeticFusedZeroSelection.pick]).
 assert (E:derives G (Le D v)) by (unfold v,visible;ArithmeticFusedZeroSelection.pick).
 assert (U:derives G (Le (var a) v)) by (eapply transitive;[exact BA|unfold v,visible;ArithmeticFusedZeroSelection.pick]).
 assert (C:derives G (Le A v)) by (eapply transitive;[exact BD|unfold v,visible;ArithmeticFusedZeroSelection.pick]).
 assert (I:derives G (Le a v)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact U]).
 assert (pay:forall x B,derives G (Le x (heads w z n D))->derives G (Le (heads w z n D) B)->derives G (Le x B)) by (intros; eapply transitive;eassumption).
 unfold ArithmeticFusedSpineVariableResult.room;apply and_intro;[exact M|apply and_intro;[get V|apply and_intro;[get V|]]].
 apply and_intro;[eapply pay;[unfold heads;ArithmeticFusedZeroSelection.pick|get V]|].
 apply and_intro;[eapply transitive with (t:=invoke Natural [v;v]);[|eapply pay;[unfold heads;ArithmeticFusedZeroSelection.pick|get V]]|].
 { unfold invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 apply and_intro;[eapply transitive with (t:=invoke Scope [v;v]);[|eapply pay;[unfold heads;ArithmeticFusedZeroSelection.pick|get V]]|].
 { unfold invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 apply and_intro;[eapply transitive with (t:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [v;v;v;v]);[|eapply pay;[unfold heads;ArithmeticFusedZeroSelection.pick|get V]]|
 eapply transitive with (t:=ArithmeticNormalCallBounds.both_head v v);[|eapply pay;[unfold heads;ArithmeticFusedZeroSelection.pick|get V]]].
 - unfold ArithmeticNormalizedProgram.query,invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
 - unfold ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query,invoke;apply ArithmeticAdditionOrder.monotone;
   repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition variable G I P O S N T z m B f w root j W R V H n k E t Q a
 (M:derives G (ArithmeticFusedSpineBudget.rooms I P O S N T z m B f)) (A:derives G (ArithmeticFusedSpineAdvance.earlier O P T z f)) (F:derives G (spine O P N m f))
 (dest:derives G (ArithmeticFusedSpineAllowance.fits O (src P) S m f)) (ST:derives G (ArithmeticFusedSpineLength.state w root j (f 7) (f 1) (f 4)))
 (ARG:derives G (ArithmeticFusedRankOneReplaceBound.input W R V H w n k E t (f 6))) (data:derives G (Le w B)) (start:derives G (Le root B)) (Z:derives G (Le (ArithmeticFusedSpineLength.limit w root) z))
 (small:derives G (sibling (src P) Q w z (f 2) (f 3))) (EQU:derives G (Eq (var a) (f 6))) (TY:derives G (typing Q (f 2) (f 3) (f 6) (f 11))):
 derives G (ArithmeticFusedSpineIteration.result O P S m f w root j).
Proof.
 pose (K:=src P). pose proof (ArithmeticFusedRankOneReplaceBound.bound _ _ _ _ _ _ _ _ _ _ _ ARG) as U.
 pose proof (ArithmeticFusedSpineReplay.discover _ O K T z (f 2) (f 0) (f 1) (f 4) (f 5) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (and_left _ _ _ M) A (and_left _ _ _ F)) as OLD.
 assert (width:derives G (ArithmeticFusedZeroVisibleBudget.fields z (f 2) (f 0) (f 4) (f 7) (f 8))) by (get A).
 assert (X:derives G (ArithmeticFusedSpineVariableResult.room K Q (f 2) (f 3) a (f 11))).
 { apply (variable_room G K Q w z);[do 3 eapply and_left;exact M|exact small|get width|eapply left_equality;[apply symmetry;exact EQU|exact U]|
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|do 2 eapply and_right;exact OLD]]. }
 assert (T0:derives G (typing Q (f 2) (f 3) (var a) (f 11))).
 { eapply ArithmeticFactTransport.transport;[|exact TY];do 2 (split;[apply eq_reflexivity|]);split;[apply symmetry;exact EQU|split;[apply eq_reflexivity|exact tt]]. }
 pose proof (ArithmeticFusedSpineVariableResult.variable _ K Q _ _ a _ X ltac:(get F) T0) as LOCAL.
 eapply (ArithmeticFusedSpineBudget.attach _ _ _ _ _ _ _ _ _ _ _ _ _ _ M A);[apply finish;[exact F|apply and_intro|]|exact dest|exact ST|exact U|exact data|exact start|exact Z].
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;exact LOCAL];do 2 (split;[apply eq_reflexivity|]);split;[exact EQU|split;[apply eq_reflexivity|exact tt]].
 - eapply ArithmeticFactTransport.transport;[|eapply and_right;exact LOCAL];split;[apply eq_reflexivity|split;[exact EQU|exact tt]].
 - apply (ArithmeticFusedSpineImages.transfer G (var a) _ EQU),ArithmeticTypedLiftFresh.variable_not_lambda.
Defined.
End ArithmeticFusedSpineSibling.
Print Assumptions ArithmeticFusedSpineSibling.classified_input.
Print Assumptions ArithmeticFusedSpineSibling.variable.
