(** Typing of an environment image at all actual target prefixes, inside one
    fixed final normalized table. Extending the prefix shifts both displayed
    expressions. It consumes no typing evidence about the current expression
    in any smaller normalized table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseRenaming ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticRelativeModelCarrier
 ArithmeticFixedOriginSyntax ArithmeticFixedOriginOperations ArithmeticFixedOriginInterpretation ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetResults ArithmeticTypingOffsetTypeScope ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftExtension.
Module ArithmeticFusedFutureTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation prefix:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation shift:=ArithmeticTypingOffsetOrigin.shifted.
Local Abbreviation offset:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation scope:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation origin:=ArithmeticTypingOffsetOrigin.origin.
Local Abbreviation ready:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation valid:=ArithmeticHereditaryNormalSetup.conditions.
Local Abbreviation renameJ:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Abbreviation substJ:=ArithmeticHereditaryNormalSetup.subst_parameters.
Local Abbreviation upJ:=ArithmeticHereditaryNormalSetup.up_parameters.
Local Abbreviation ns:=ArithmeticHereditaryNormalSetup.syntax_bound.
Local Abbreviation nn:=ArithmeticHereditaryNormalSetup.normal_bound.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition possible P n D t A d E u V:=And (Le d (amount P)) (And (Le E (seed P))
 (And (prefix P n D d E) (And (offset P Zero d t u) (offset P Zero d A V)))).
Definition point P J n D t A d E u V:=Imp (possible P n D t A d E u V) (typed J (Add n d) E u V).
Definition box P:=Add (amount P) (Add (seed P) (offset_bound P)).
Definition all_prefixes P J n D t A:=alls 4 (box P) (point (up_parameters 4 P) (upJ 4 J) (up 4 n) (up 4 D) (up 4 t) (up 4 A) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma possible_ren P n D t A d E u V f:rename_formula f (possible P n D t A d E u V)=possible (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A) (rename_term f d) (rename_term f E) (rename_term f u) (rename_term f V).
Proof. unfold possible;cbn [rename_formula];rewrite ArithmeticFixedOriginInterpretation.seed_rename,ArithmeticTypedOffsetPrefix.state_rename,!ArithmeticTypingOffsetOrigin.offset_rename;reflexivity. Qed.
Lemma possible_sub P n D t A d E u V f:subst_formula f (possible P n D t A d E u V)=possible (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A) (subst_term f d) (subst_term f E) (subst_term f u) (subst_term f V).
Proof. unfold possible;cbn [subst_formula];rewrite ArithmeticTypedOffsetPrefix.state_subst,!ArithmeticTypingOffsetOrigin.offset_subst;reflexivity. Qed.
Lemma point_ren P J n D t A d E u V f:rename_formula f (point P J n D t A d E u V)=point (rename_parameters f P) (renameJ f J) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A) (rename_term f d) (rename_term f E) (rename_term f u) (rename_term f V).
Proof. unfold point;cbn [rename_formula];rewrite possible_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Lemma point_sub P J n D t A d E u V f:subst_formula f (point P J n D t A d E u V)=point (subst_parameters f P) (substJ f J) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A) (subst_term f d) (subst_term f E) (subst_term f u) (subst_term f V).
Proof. unfold point;cbn [subst_formula];rewrite possible_sub,ArithmeticTypedEnvironmentSyntax.typing_subst;reflexivity. Qed.
Lemma all_bounded P J n D t A:bounded (all_prefixes P J n D t A).
Proof. unfold all_prefixes,point,possible;apply ArithmeticBoundedQuantifierBlocks.alls_bounded, bounded_imp;[|apply ArithmeticTypedEnvironmentSyntax.typing_bounded].
 do 2 (apply bounded_and;[constructor|]);apply bounded_and;[apply ArithmeticTypedOffsetPrefix.state_bounded|apply bounded_and;apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Lemma all_ren P J n D t A f:rename_formula f (all_prefixes P J n D t A)=all_prefixes (rename_parameters f P) (renameJ f J) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A).
Proof. unfold all_prefixes;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,ArithmeticHereditaryNormalSetup.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition support P J n D t A d u V:=And (scope P n t) (And (scope P n A)
 (And (offset P Zero d t u) (And (offset P Zero d A V) (all_prefixes P J n D t A)))).
Lemma support_bounded P J n D t A d u V:bounded (support P J n D t A d u V).
Proof. unfold support;do 4 (apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|]);apply all_bounded. Qed.
Lemma all_sub P J n D t A f:subst_formula f (all_prefixes P J n D t A)=all_prefixes (subst_parameters f P) (substJ f J) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A).
Proof. unfold all_prefixes;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,ArithmeticHereditaryNormalSetup.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma support_ren P J n D t A d u V f:rename_formula f (support P J n D t A d u V)=support (rename_parameters f P) (renameJ f J) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A) (rename_term f d) (rename_term f u) (rename_term f V).
Proof. unfold support;cbn [rename_formula];rewrite !ArithmeticTypingOffsetOrigin.type_scope_rename,!ArithmeticTypingOffsetOrigin.offset_rename,all_ren;reflexivity. Qed.
Lemma support_sub P J n D t A d u V f:subst_formula f (support P J n D t A d u V)=support (subst_parameters f P) (substJ f J) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A) (subst_term f d) (subst_term f u) (subst_term f V).
Proof. unfold support,scope;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst,!ArithmeticTypingOffsetOrigin.offset_subst,all_sub;reflexivity. Qed.
Definition interpretation P J:=And (ready P) (And (valid J) (And (Le (out_bound P) (ns J)) (Le (out_aux_bound P) (nn J)))).
Lemma interpretation_ren P J f:rename_formula f (interpretation P J)=interpretation (rename_parameters f P) (renameJ f J).
Proof. unfold interpretation;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticHereditaryNormalSetup.conditions_rename;reflexivity. Qed.
Definition originally G P J n D t A d E u V (M:derives G (interpretation P J)) (H:derives G (origin P n D t A)) (F:derives G (possible P n D t A d E u V)):
 derives G (typed J (Add n d) E u V).
Proof.
 assert (MP:derives G (ready P)) by (get M). assert (MJ:derives G (valid J)) by (get M).
 assert (R:derives G (ArithmeticFixedOriginSyntax.entry P n D d u V)) by (eapply (ArithmeticFixedOriginSyntax.introduce _ _ _ _ _ _ _ t A);apply and_intro;[exact H|apply and_intro;get F]).
 pose proof (ArithmeticFixedOriginInterpretation.typed G P n D d E u V MP ltac:(get F) ltac:(get F) ltac:(get F) R) as T.
 eapply (ArithmeticRelativeModelCarrier.two_model_fact G (out_aux_bound P) (nn J) (out_bound P) (ns J) (out_original P) (ArithmeticHereditaryNormalSetup.syntax_table J) (out_aux P) (ArithmeticHereditaryNormalSetup.normal_table J) ArithmeticNormalizedProgram.Typing [Add n d;E;u;V]);
 [get M|get M|exact (ArithmeticTypingOffsetModels.target_original _ P MP)|exact (ArithmeticHereditaryNormalSetup.original_model _ J MJ)|exact (ArithmeticTypingOffsetSetup.target_auxiliary _ P MP)|exact (ArithmeticHereditaryNormalSetup.normal_model _ J MJ)|get T].
Defined.
Definition all_original G P J n D t A (M:derives G (interpretation P J)) (H:derives G (origin P n D t A)):derives G (all_prefixes P J n D t A).
Proof. pose proof (push 4 (box P) G _ M) as PM;unfold raise in PM;rewrite interpretation_ren in PM.
 pose proof (push 4 (box P) G _ H) as PH;unfold raise in PH;rewrite ArithmeticTypingOffsetOrigin.origin_rename in PH.
 apply introduce,imp_intro;eapply originally;[apply under;exact PM|apply under;exact PH|apply here]. Defined.
Definition install G P J n D t A (M:derives G (ready P)) (S:derives G (scope P n t)) (T:derives G (scope P n A))
 (H:derives G (all_prefixes P J n D t A)):derives G (support P J n D t A Zero t A).
Proof. unfold support;apply and_intro;[exact S|apply and_intro;[exact T|]].
 apply and_intro;[exact (ArithmeticFixedOriginOperations.zero_offset _ P n t M S)|apply and_intro;[exact (ArithmeticFixedOriginOperations.zero_offset _ P n A M T)|exact H]]. Defined.
Definition initial G P J n D t A (M:derives G (interpretation P J)) (H:derives G (origin P n D t A)):derives G (support P J n D t A Zero t A).
Proof. eapply install;[get M|eapply ArithmeticFixedOriginOperations.subject_scope;[get M|exact H]|eapply ArithmeticTypingOffsetTypeScope.derive;[get M|exact H]|exact (all_original _ _ _ _ _ _ _ M H)]. Defined.
Definition advance G P J n D t A d u V z W (M:derives G (ready P)) (B:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (H:derives G (support P J n D t A d u V)) (S:derives G (shift P Zero u z)) (T:derives G (shift P Zero V W)):derives G (support P J n D t A (Succ d) z W).
Proof. apply and_intro;[get H|apply and_intro;[get H|]]. apply and_intro;[|apply and_intro;[|get H]];
 eapply ArithmeticOffsetShiftExtension.advance;[exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ M)|exact B|apply zero|get H|get H|exact S|
 exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ M)|exact B|apply zero|get H|get H|exact T]. Defined.
Definition use G P J n D t A d E u V (H:derives G (support P J n D t A d u V))
 (D0:derives G (Le d (amount P))) (BE:derives G (Le E (seed P))) (X:derives G (prefix P n D d E)):derives G (typed J (Add n d) E u V).
Proof.
 assert (Z:derives G (Le (offset_bound P) (box P))) by (unfold box;eapply transitive;apply ArithmeticDigitBounds.extend_left).
 assert (size:forall a b,derives G (offset P Zero d a b)->derives G (Le b (box P))) by
 (intros a b O;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Shift [Zero;d;a;b] 3 O)|exact Z]).
 pose (s:=fun i=>match i with 0=>V|1=>u|2=>E|_=>d end).
 assert (bounds:forall i,i<4->derives G (Le (s i) (box P))).
 { intros [|[|[|[|i]]]] Hi;cbn [s];try lia.
   - eapply (size A);get H.
   - eapply (size t);get H.
   - eapply transitive;[exact BE|unfold box;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]].
   - eapply transitive;[exact D0|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticUniversalBlocks.assigned 4 G (box P) _ s bounds ltac:(get H)) as F;
 rewrite point_sub,ArithmeticTypingOffsetParameters.parameters_assign,ArithmeticHereditaryNormalSetup.parameters_assign,!ArithmeticLocalAssignments.assign_up in F;cbn [subst_term] in F.
 eapply imp_elim;[exact F|unfold possible;apply and_intro;[exact D0|apply and_intro;[exact BE|apply and_intro;[exact X|apply and_intro;get H]]]].
Defined.
End ArithmeticFusedFutureTyping.
Print Assumptions ArithmeticFusedFutureTyping.initial.
Print Assumptions ArithmeticFusedFutureTyping.advance.
Print Assumptions ArithmeticFusedFutureTyping.use.
