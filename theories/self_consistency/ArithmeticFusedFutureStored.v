(** Rebase both kinds of stored term at an actual prefix.  An accepted
    direct offset supplies scope of its output in the raw checker. The
    visible head bound recovers that scope in the local source checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram ArithmeticScopePolynomialRecovery ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetTypeScope ArithmeticTypingOffsetReamount
 ArithmeticFixedOriginOperations ArithmeticFixedOriginSyntax ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureTyping ArithmeticFusedFutureEntry ArithmeticFusedFutureRebase ArithmeticFusedFutureOffsetComposition.
Module ArithmeticFusedFutureStored.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module F:=ArithmeticFusedFutureTyping.ArithmeticFusedFutureTyping.
Module E:=ArithmeticFusedFutureEntry.ArithmeticFusedFutureEntry.
Module A:=ArithmeticFusedFutureRebase.ArithmeticFusedFutureRebase.
Module K:=ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Module R:=ArithmeticTypingOffsetReamount.ArithmeticTypingOffsetReamount.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation off Q d t u:=(ArithmeticTypingOffsetOrigin.offset Q Zero d t u).
Local Abbreviation sub:=P.substitutions.
Local Abbreviation nr:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Abbreviation rn:=rename_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition data P0 J n D d X h data u V:=And (A.anchor P0 n D d X h) (And (F.interpretation P0 J)
 (And (Le (ArithmeticScopePolynomialRecovery.capacity data) (U.source_bound (sub P0))) (And (Le (invoke Scope [Add n d;u]) data) (Le (invoke Scope [Add n d;V]) data)))).
Definition local_value P0 J n d X h I u V:=And (sc P0 (Add n d) u) (And (sc P0 (Add n d) V) (F.all_prefixes (R.at_amount P0 h I) J (Add n d) X u V)).
Lemma data_ren P0 J n D d X h t u V f:rename_formula f (data P0 J n D d X h t u V)=data (P.rename_parameters f P0) (nr f J) (rn f n) (rn f D) (rn f d) (rn f X) (rn f h) (rn f t) (rn f u) (rn f V).
Proof. unfold data;cbn [rename_formula];rewrite A.anchor_ren,F.interpretation_ren,ArithmeticScopePolynomialRecovery.capacity_rename,!ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma local_ren P0 J n d X h I u V f:rename_formula f (local_value P0 J n d X h I u V)=local_value (P.rename_parameters f P0) (nr f J) (rn f n) (rn f d) (rn f X) (rn f h) (rn f I) (rn f u) (rn f V).
Proof. unfold local_value;cbn [rename_formula];rewrite !ArithmeticTypingOffsetOrigin.type_scope_rename,F.all_ren,R.at_amount_rename;reflexivity. Qed.
Definition scoped G P0 n d t u data0 (M:derives G (ArithmeticTypingOffsetSetup.conditions P0)) (B:derives G (Le d (U.source_bound (sub P0))))
 (C:derives G (Le (ArithmeticScopePolynomialRecovery.capacity data0) (U.source_bound (sub P0)))) (H:derives G (Le (invoke Scope [Add n d;u]) data0))
 (S:derives G (sc P0 n t)) (T:derives G (off P0 d t u)):derives G (sc P0 (Add n d) u).
Proof.
 pose proof (K.substitution_conditions _ _ M) as Q.
 eapply (ArithmeticScopePolynomialRecovery.recover _ (U.raw_source_bound (sub P0)) (U.raw_source_table (sub P0)) _ _ data0);
 [exact (U.raw_source_model _ _ Q)|exact (U.source_model _ _ Q)|exact C|exact (ArithmeticOffsetSubstitutionCarrier.offset_scope _ (sub P0) n Zero d t u Q B (zero _ _) S T)|exact H].
Defined.
Definition lift_readout G P0 J n D t A0 d u V (M:derives G (F.interpretation P0 J)) (H:derives G (F.support P0 (E.readout P0) n D t A0 d u V)):derives G (F.support P0 J n D t A0 d u V).
Proof.
 unfold F.support;do 4 (apply and_intro;[field H|]).
 pose (b:=F.box P0);pose proof (push 4 b G _ M) as MM;unfold raise in MM;rewrite F.interpretation_ren in MM.
 pose proof (push 4 b G _ H) as HH;unfold raise in HH;rewrite F.support_ren in HH.
 apply introduce,imp_intro;pose (Q:=P.up_parameters 4 P0).
 match goal with |-derives (?z::?j) _=>pose proof (here j z) as possible end.
 assert (mq:derives _ (ArithmeticTypingOffsetSetup.conditions Q)) by (apply under;field MM).
 assert (mj:derives _ (ArithmeticHereditaryNormalSetup.conditions (ArithmeticHereditaryNormalSetup.up_parameters 4 J))) by (apply under;field MM).
 eapply (ArithmeticRelativeModelCarrier.two_model_fact _ (P.out_aux_bound Q) _ (P.out_bound Q) _ (P.out_original Q) _ (P.out_aux Q) _ ArithmeticNormalizedProgram.Typing);
 [apply under;field MM|apply under;field MM|exact (K.target_original _ _ mq)|exact (ArithmeticHereditaryNormalSetup.original_model _ _ mj)|exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ mq)|exact (ArithmeticHereditaryNormalSetup.normal_model _ _ mj)|].
 eapply (F.use _ Q (E.readout Q) (up 4 n) (up 4 D) (up 4 t) (up 4 A0));[|field possible|field possible|field possible].
 unfold F.support;repeat first [solve [apply under;field HH]|field possible|apply and_intro].
Defined.
Definition realize G P0 J n D d X h t0 u V I t A0 (H:derives G (data P0 J n D d X h t0 u V)) (S:derives G (F.support P0 J n D t A0 d u V)):
 derives G (local_value P0 J n d X h I u V).
Proof.
 pose proof (and_left _ _ _ H) as root;pose proof (and_left _ _ _ root) as M.
 assert (B:derives G (Le d (U.source_bound (sub P0)))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[field root|exact (K.amount_input_bound _ _ M)]]).
 assert (su:derives G (sc P0 (Add n d) u)) by (eapply (scoped _ P0 n d t u t0);[exact M|exact B|field H|field H|field S|field S]).
 assert (sv:derives G (sc P0 (Add n d) V)) by (eapply (scoped _ P0 n d A0 V t0);[exact M|exact B|field H|field H|field S|field S]).
 unfold local_value;apply and_intro;[exact su|apply and_intro;[exact sv|]].
 eapply (A.future _ P0 J n D d X h t A0 u V I);unfold A.value,ArithmeticFusedFutureOffsetComposition.start.
 repeat first [exact root|exact M|exact su|exact sv|exact (K.substitution_conditions _ _ M)|field S|apply and_intro].
Defined.
Definition fixed_point G P0 J n D d X h t0 u V I t A0 (H:derives G (data P0 J n D d X h t0 u V)) (S:derives G (ArithmeticFixedOriginSyntax.point P0 n D d u V t A0)):
 derives G (local_value P0 J n d X h I u V).
Proof. pose proof (and_left _ _ _ (and_right _ _ _ H)) as interp;pose proof (and_left _ _ _ interp) as M;pose proof (and_left _ _ _ S) as O.
 eapply (realize _ _ _ _ _ _ _ _ _ _ _ _ t A0 H);unfold F.support.
 apply and_intro;[exact (ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ M O)|apply and_intro;[exact (ArithmeticTypingOffsetTypeScope.derive _ _ _ _ _ _ M O)|apply and_intro;[field S|apply and_intro;[field S|exact (F.all_original _ _ _ _ _ _ _ interp O)]]]].
Defined.
Definition fixed G P0 J n D d X h t0 u V I (H:derives G (data P0 J n D d X h t0 u V)) (S:derives G (ArithmeticFixedOriginSyntax.entry P0 n D d u V)):
 derives G (local_value P0 J n d X h I u V).
Proof. pose proof (push 2 (P.src_bound P0) G _ H) as HH;unfold raise in HH;rewrite data_ren in HH.
 eapply (eliminate 2 (P.src_bound P0));[|exact S];unfold raise;rewrite local_ren;eapply fixed_point;[apply under;exact HH|apply here]. Defined.
Definition computed G P0 J n D d X h t0 u V I (H:derives G (data P0 J n D d X h t0 u V)) (S:derives G (E.entry P0 n D d u V)):
 derives G (local_value P0 J n d X h I u V).
Proof. pose proof (push 2 (P.src_bound P0) G _ H) as HH;unfold raise in HH;rewrite data_ren in HH.
 eapply (eliminate 2 (P.src_bound P0));[|exact S];unfold raise;rewrite local_ren;eapply (realize _ (P.up_parameters 2 P0) (ArithmeticHereditaryNormalSetup.up_parameters 2 J) (up 2 n) (up 2 D) (up 2 d)
 (up 2 X) (up 2 h) (up 2 t0) (up 2 u) (up 2 V) (up 2 I) (Var 1) (Var 0));[apply under;exact HH|].
 eapply lift_readout;[apply under;field HH|apply here].
Defined.
End ArithmeticFusedFutureStored.
Print Assumptions ArithmeticFusedFutureStored.fixed.
Print Assumptions ArithmeticFusedFutureStored.computed.
