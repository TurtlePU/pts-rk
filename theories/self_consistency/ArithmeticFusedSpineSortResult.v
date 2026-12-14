(** A nested sibling whose computed operand is a sort. Recover the encoded
    rank and reinstall its original sort typing and normality in the chosen
    flat environment observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedWorkerRow ArithmeticFusedCompactVariableOrigin ArithmeticNormalCallBounds
 ArithmeticNaturalHeadRecovery ArithmeticScopeConstructors ArithmeticNormalConstructors ArithmeticTypedSortRule ArithmeticTypingLeafValues ArithmeticTypingInversion
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticStructuralCallBounds
 ArithmeticAdditionOrder ArithmeticFusedZeroSelection ArithmeticFusedSpineSibling ArithmeticFusedSpineAdvance ArithmeticFusedSpineBudget ArithmeticFusedSpineLength
 ArithmeticFusedSpineIteration ArithmeticFusedSpineAllowance ArithmeticFusedSpineImages ArithmeticFusedRankOneReplaceBound ArithmeticWorkerBodyRankOneResult
 ArithmeticWorkerConstructionSetup ArithmeticTypedSort ArithmeticFusedZeroVisibleBudget.
Module ArithmeticFusedSpineSortResult.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation s0:=(srt (nc 0)).
Local Abbreviation orig K op xs:=(ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) op xs).
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition room K S n D a:=And (conditions K) (And (conditions S)
 (And (Le (invoke Natural [a;a]) (syntax_bound K)) (And (Le (invoke Scope [n;srt a]) (syntax_bound K))
 (And (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;srt a;s0]) (normal_bound K))
 (Le (ArithmeticNormalCallBounds.both_head n (srt a)) (normal_bound K)))))).
Lemma room_ren K S n D a g:rename_formula g (room K S n D a)=room (rename_parameters g K) (rename_parameters g S) (rename_term g n) (rename_term g D) (rename_term g a).
Proof. unfold room,ArithmeticNormalizedProgram.query;cbn [rename_formula];rewrite !conditions_rename,!ArithmeticCallSyntax.invoke_rename,ArithmeticNormalCallBounds.both_rename;
 cbn [map];rewrite !ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition at_index G K S n D a v (M:derives G (room K S n D a)) (WF:derives G (wf K n D)) (N:derives G (orig S Natural [a;v])):
 derives G (typed K n D (srt a) s0).
Proof.
 assert (MK:derives G (conditions K)) by (get M). assert (MS:derives G (conditions S)) by (get M).
 assert (NK:derives G (orig K Natural [a;v])) by (eapply (ArithmeticNaturalHeadRecovery.bounded _ _ _ _ _ _ _ a);
 [exact (original_model _ _ MS)|exact (original_model _ _ MK)|get M|exact N|apply reflexive]).
 assert (SC:derives G (orig K Scope [n;srt a])) by (eapply (ArithmeticScopeConstructors.leaf _ false);[exact (original_model _ _ MK)|exact NK|apply eq_reflexivity|get M]).
 apply and_intro.
 - eapply ArithmeticTypedSortRule.sort;[exact (original_model _ _ MK)|exact (normal_model _ _ MK)|exact WF|exact NK|get M].
 - eapply ArithmeticNormalConstructors.atomic;[exact (normal_model _ _ MK)| |eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ true n (srt a))|get M]].
   eapply (ArithmeticNormalConstructors.leaf _ false);[exact (normal_model _ _ MK)|exact SC|eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ false n (srt a))|get M]].
Defined.
Definition sort G K S n D a A (M:derives G (room K S n D a)) (WF:derives G (wf K n D)) (TY:derives G (typing S n D (srt a) A)):
 derives G (typed K n D (srt a) A).
Proof.
 pose (V:=normal_bound S);pose (R:=syntax_table S);pose (d:=Succ (syntax_bound S));pose (T:=normal_table S).
 assert (E:derives G (Eq s0 A)) by (eapply ArithmeticTypingLeafValues.sort_value;[eapply (normal_model _ S);get M|exact TY]).
 pose proof (push 4 V G _ M) as P;unfold raise in P;rewrite room_ren in P.
 pose proof (push 4 V G _ WF) as W;unfold raise,wf in W;rewrite ArithmeticCheckerFacts.fact_rename in W.
 pose proof (push 4 V G _ E) as PE;unfold raise in PE;cbn [rename_formula] in PE.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TSort V R d T (Succ V) n D a A (normal_model G S ltac:(get M)) TY)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename.
 match goal with |-derives ?L _=>let rule:=constr:(ArithmeticNormalizedProgram.typing_sort) in let op:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
 let xs:=constr:([n;D;srt a;A]) in
 pose proof (ArithmeticRelativeHornArguments.argument L rule R d T (Succ V) op [Var 0;Var 1;srt (Var 2);s0] xs 2 eq_refl (here _ _)) as ea;
 pose proof (ArithmeticRelativeHornArguments.external_premise L rule R d T (Succ V) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing xs)
 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as natf end.
 cbn [nth] in ea;unfold up in ea;rewrite ArithmeticArgumentPruning.unary_rename in ea.
 match goal with |-derives ?L _=>assert (X:derives L (typed (up_parameters 4 K) (up 4 n) (up 4 D) (srt (up 4 a)) s0)) end.
 { eapply (at_index _ (up_parameters 4 K) (up_parameters 4 S) _ _ _ (Var 3));[apply under;exact P|apply under;exact W|].
   eapply ArithmeticFactTransport.transport;[|exact natf];split;[eapply ArithmeticTreeDeductions.unary_injective;exact ea|split;[apply eq_reflexivity|exact tt]]. }
 apply and_intro;[|eapply and_right;exact X].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;exact X];do 3 (split;[apply eq_reflexivity|]);split;[apply under;exact PE|exact tt].
Defined.
Definition bound w z D:=sum [z;D;ArithmeticWorkerBodyRankOneResult.code w;s0].
Definition heads w z D:=let b:=bound w z D in sum [invoke Natural [b;b];invoke Scope [b;b];
 ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [b;b;b;b];ArithmeticNormalCallBounds.both_head b b].
Definition sibling K Q w z D:=And (conditions Q) (And (Le (heads w z D) (syntax_bound K)) (Le (heads w z D) (normal_bound K))).
Definition priced G K Q w z n D a (MK:derives G (conditions K)) (R:derives G (sibling K Q w z D)) (Bn:derives G (Le n z)) (Bu:derives G (Le (srt a) (ArithmeticWorkerBodyRankOneResult.code w))):
 derives G (room K Q n D a).
Proof.
 pose (b:=bound w z D).
 assert (N:derives G (Le n b)) by (eapply transitive;[exact Bn|unfold b,bound;ArithmeticFusedZeroSelection.pick]).
 assert (C:derives G (Le D b)) by (unfold b,bound;ArithmeticFusedZeroSelection.pick).
 assert (U:derives G (Le (srt a) b)) by (eapply transitive;[exact Bu|unfold b,bound;ArithmeticFusedZeroSelection.pick]).
 assert (I:derives G (Le a b)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact U]).
 assert (Z:derives G (Le s0 b)) by (unfold b,bound;ArithmeticFusedZeroSelection.pick).
 assert (pay:forall x B,derives G (Le x (heads w z D))->derives G (Le (heads w z D) B)->derives G (Le x B)) by (intros;eapply transitive;eassumption).
 unfold room;apply and_intro;[exact MK|apply and_intro;[get R|]].
 apply and_intro;[eapply transitive with (t:=invoke Natural [b;b]);[|eapply pay;[unfold heads;ArithmeticFusedZeroSelection.pick|get R]]|].
 { unfold invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 apply and_intro;[eapply transitive with (t:=invoke Scope [b;b]);[|eapply pay;[unfold heads;ArithmeticFusedZeroSelection.pick|get R]]|].
 { unfold invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 apply and_intro;[eapply transitive with (t:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [b;b;b;b]);[|eapply pay;[unfold heads;ArithmeticFusedZeroSelection.pick|get R]]|
 eapply transitive with (t:=ArithmeticNormalCallBounds.both_head b b);[|eapply pay;[unfold heads;ArithmeticFusedZeroSelection.pick|get R]]].
 - unfold ArithmeticNormalizedProgram.query,invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
 - unfold ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query,invoke;apply ArithmeticAdditionOrder.monotone;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition nested G I P O S N T z m B f w root j W R V H n k E t Q a
 (M:derives G (ArithmeticFusedSpineBudget.rooms I P O S N T z m B f)) (A:derives G (ArithmeticFusedSpineAdvance.earlier O P T z f)) (F:derives G (ArithmeticFusedSpineSibling.spine O P N m f))
 (dest:derives G (ArithmeticFusedSpineAllowance.fits O (src P) S m f)) (ST:derives G (ArithmeticFusedSpineLength.state w root j (f 7) (f 1) (f 4)))
 (ARG:derives G (ArithmeticFusedRankOneReplaceBound.input W R V H w n k E t (f 6))) (data:derives G (Le w B)) (start:derives G (Le root B)) (Z:derives G (Le (ArithmeticFusedSpineLength.limit w root) z))
 (small:derives G (sibling (src P) Q w z (f 3))) (EQU:derives G (Eq (srt a) (f 6))) (TY:derives G (typing Q (f 2) (f 3) (f 6) (f 11))):
 derives G (ArithmeticFusedSpineIteration.result O P S m f w root j).
Proof.
 pose (K:=src P). pose proof (ArithmeticFusedRankOneReplaceBound.bound _ _ _ _ _ _ _ _ _ _ _ ARG) as U.
 assert (width:derives G (ArithmeticFusedZeroVisibleBudget.fields z (f 2) (f 0) (f 4) (f 7) (f 8))) by (get A).
 assert (RM:derives G (room K Q (f 2) (f 3) a)) by (eapply (priced _ K Q w z);[do 3 eapply and_left;exact M|exact small|get width|eapply left_equality;[apply symmetry;exact EQU|exact U]]).
 assert (T0:derives G (typing Q (f 2) (f 3) (srt a) (f 11))).
 { eapply ArithmeticFactTransport.transport;[|exact TY];do 2 (split;[apply eq_reflexivity|]);split;[apply symmetry;exact EQU|split;[apply eq_reflexivity|exact tt]]. }
 pose proof (sort _ K Q _ _ a _ RM ltac:(get F) T0) as LOCAL.
 eapply (ArithmeticFusedSpineBudget.attach _ _ _ _ _ _ _ _ _ _ _ _ _ _ M A);[apply ArithmeticFusedSpineSibling.finish;[exact F|apply and_intro|]|exact dest|exact ST|exact U|exact data|exact start|exact Z].
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;exact LOCAL];do 2 (split;[apply eq_reflexivity|]);split;[exact EQU|split;[apply eq_reflexivity|exact tt]].
 - eapply ArithmeticFactTransport.transport;[|eapply and_right;exact LOCAL];split;[apply eq_reflexivity|split;[exact EQU|exact tt]].
 - apply (ArithmeticFusedSpineImages.transfer G (srt a) _ EQU),ArithmeticTypedSort.not_lambda.
Defined.
End ArithmeticFusedSpineSortResult.
Print Assumptions ArithmeticFusedSpineSortResult.sort.
Print Assumptions ArithmeticFusedSpineSortResult.nested.
