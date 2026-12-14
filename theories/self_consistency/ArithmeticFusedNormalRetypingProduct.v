(** Downward retyping of a normal product. Both recursive calls use the
    same bounded induction row and the same earlier observer; the codomain
    call uses the actual declaration just checked there. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticInductionSyntax
 ArithmeticFusedNormalRetyping ArithmeticFusedWorkerRow ArithmeticFusedSpineLength ArithmeticFusedSpineIteration ArithmeticFusedSpineProductGrades ArithmeticTypedSourcePackets
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticFusedZeroBinderTyping ArithmeticNormalConstructors
 ArithmeticTypingLocalConstructors ArithmeticNormalizedProgram ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticRawExponentBudget ArithmeticNormalCallBounds.
Module ArithmeticFusedNormalRetypingProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation natf:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation query:=ArithmeticNormalizedProgram.query.
Local Abbreviation lim:=ArithmeticFusedSpineLength.limit.
Local Abbreviation cap:=ArithmeticFusedSpineProductGrades.capacity.
Local Abbreviation prior S K w root r t:=(before (ArithmeticFusedNormalRetyping.property S K w root r) t).
Local Abbreviation input:=ArithmeticFusedNormalRetyping.input.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition room S K w root r:=And (conditions S) (And (conditions K) (And (Le (cap r) (syntax_bound K))
 (And (Le (ArithmeticPolynomialWorkerScope.capacity root) (syntax_bound K)) (And (Le (ArithmeticFusedDomainQuotation.capacity root) (normal_bound K))
 (And (Le (query ArithmeticNormalizedProgram.Wf [Succ root;ext (lim w root) root]) (normal_bound K))
 (And (Le (ArithmeticNormalCallBounds.both_head root root) (normal_bound K))
 (Le (query ArithmeticNormalizedProgram.Typing [root;lim w root;root;srt (cap r)]) (normal_bound K)))))))).
Lemma lim_ren w root f:rename_term f (lim w root)=lim (rename_term f w) (rename_term f root).
Proof. unfold lim;cbn [rename_term];rewrite ArithmeticRawExponentBudget.exponent_rename,ArithmeticFusedSpineIteration.seed_ren;reflexivity. Qed.
Lemma room_ren S K w root r f:rename_formula f (room S K w root r)=room (rename_parameters f S) (rename_parameters f K) (rename_term f w) (rename_term f root) (rename_term f r).
Proof. unfold room,query;cbn [rename_formula];rewrite !conditions_rename,ArithmeticFusedSpineProductGrades.capacity_ren,ArithmeticPolynomialWorkerScope.capacity_rename,
 ArithmeticFusedDomainQuotation.capacity_rename,ArithmeticNormalCallBounds.both_rename,!ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename,
 !lim_ren,ArithmeticFusedSpineProductGrades.capacity_ren;reflexivity. Qed.
Local Ltac fields := repeat first [assumption|apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone|apply ArithmeticStructuralCallBounds.pair_monotone].
Definition step G S K w root r n D U V c cv a av b bv
 (M:derives G (room S K w root r)) (IH:derives G (prior S K w root r (pi U V)))
 (H:derives G (input S K w root r (pi U V) n D c cv))
 (P:derives G (ArithmeticFusedSpineProductGrades.point S K n D U V r c cv a av b bv)):
 derives G (typed K n D (pi U V) (srt c)).
Proof.
 pose (F:=and_left _ _ _ H);pose (X:=and_left _ _ _ P);pose (N:=and_left _ _ _ (and_right _ _ _ P));pose (L:=and_right _ _ _ (and_right _ _ _ P)).
 pose proof (ArithmeticFusedNormalRetyping.bounds _ _ _ _ _ _ F) as sizes.
 assert (BN:derives G (Le n root)) by (get sizes). assert (BP:derives G (Le (pi U V) root)) by (get sizes).
 assert (BD:derives G (Le D (lim w root))) by (get sizes).
 pose proof (ArithmeticBinaryConstructors.first_bound G TPi U V) as AU;pose proof (ArithmeticBinaryConstructors.second_bound G TPi U V) as BV.
 assert (BU:derives G (Le U root)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact AU|exact BP]).
 assert (BC:derives G (Le c (cap r))) by (get L).
 assert (MK:derives G (conditions K)) by (get M).
 assert (HU:derives G (input S K w root r U n D a av)).
 { apply and_intro;[exact (ArithmeticFusedNormalRetyping.smaller _ _ _ _ _ _ _ AU F)|].
   apply and_intro;[eapply transitive;[apply ArithmeticCallBounds.forget_successor;get L|get H]|].
   apply and_intro;[get X|apply and_intro;[get H|apply and_intro;get X]]. }
 pose proof (ArithmeticFusedNormalRetyping.earlier _ _ _ _ _ _ _ _ _ _ _ _ IH AU HU) as TA.
 assert (WF:derives G (ArithmeticFusedWorkerRow.wf K (Succ n) (ext D U))).
 { eapply (ArithmeticTypingLocalConstructors.wf_extension _ _ _ _ _ n D U a av);[exact (normal_model _ _ MK)|exact (original_model _ _ MK)|get TA|get TA|get N|].
   eapply transitive with (t:=query ArithmeticNormalizedProgram.Wf [Succ root;ext (lim w root) root]);[|get M];unfold query,invoke,ext,binary;fields. }
 assert (HV:derives G (input S K w root r V (Succ n) (ext D U) b bv)).
 { apply and_intro;[exact (ArithmeticFusedNormalRetyping.binder _ _ _ _ _ _ _ _ BV AU F)|].
   apply and_intro;[eapply transitive;[get L|get H]|].
   apply and_intro;[get X|apply and_intro;[exact WF|apply and_intro;get X]]. }
 pose proof (ArithmeticFusedNormalRetyping.earlier _ _ _ _ _ _ _ _ _ _ _ _ IH BV HV) as TB.
 apply and_intro.
 - eapply (ArithmeticFusedZeroBinderTyping.product _ K n D U V a av b bv root);[exact MK|get M|get M|exact BN|exact BU|get TA|get TA|get TB|get N|get N|get N|get N|].
   eapply transitive with (t:=query ArithmeticNormalizedProgram.Typing [root;lim w root;root;srt (cap r)]);[|get M];unfold query,invoke,srt,unary;fields.
 - assert (BOTH:derives G (Le (ArithmeticNormalCallBounds.both_head n (pi U V)) (normal_bound K))) by
   (eapply transitive with (t:=ArithmeticNormalCallBounds.both_head root root);[|get M];unfold ArithmeticNormalCallBounds.both_head,query,invoke;
   apply ArithmeticAdditionOrder.monotone;fields).
   eapply ArithmeticNormalConstructors.atomic;[exact (normal_model _ _ MK)| |eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ true _ _)|exact BOTH]].
   eapply (ArithmeticNormalConstructors.node _ ArithmeticBinaryConstructors.PiNode);[exact (normal_model _ _ MK)|get TA|get TB|].
   eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ false _ _)|exact BOTH].
Defined.
Definition product G S K w root r n D U V c cv (M:derives G (room S K w root r)) (IH:derives G (prior S K w root r (pi U V)))
 (H:derives G (input S K w root r (pi U V) n D c cv)):derives G (typed K n D (pi U V) (srt c)).
Proof.
 pose (W:=cap r).
 pose proof (push 4 W G _ M) as PM;unfold raise in PM;rewrite room_ren in PM.
 pose proof (push 4 W G _ IH) as PI;unfold raise in PI;rewrite ArithmeticFusedNormalRetyping.prior_ren,ArithmeticBinaryConstructors.binary_rename in PI.
 pose proof (push 4 W G _ H) as PH;unfold raise in PH;rewrite ArithmeticFusedNormalRetyping.input_ren,ArithmeticBinaryConstructors.binary_rename in PH.
 eapply (eliminate 4 W);[|eapply (ArithmeticFusedSpineProductGrades.product _ S K n D U V r c cv);[get M|get M|get M|get H|get H|get H|get H]].
 unfold raise;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 eapply (step _ (up_parameters 4 S) (up_parameters 4 K) (up 4 w) (up 4 root) (up 4 r) _ _ _ _ _ (up 4 cv) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under;exact PM|apply under;exact PI|apply under;exact PH|apply here].
Defined.
End ArithmeticFusedNormalRetypingProduct.
Print Assumptions ArithmeticFusedNormalRetypingProduct.product.
