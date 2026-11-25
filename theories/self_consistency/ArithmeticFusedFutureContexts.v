(** Every affordable prefix depth is inhabited in EA. Append the original
    declaration U0 at each step. Context codes are bounded by a single
    elementary expression in the starting context and the maximum depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticScopeConstructors
 ArithmeticNumericConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalConstructors ArithmeticTypedSortRule ArithmeticNumericEnvelopes ArithmeticEnvironmentCodeBudget
 ArithmeticRawExponentBudget ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier
 ArithmeticTypingOffsetInsertion ArithmeticTypedOffsetPrefix ArithmeticFixedOriginInterpretation ArithmeticFusedFuturePopulation.
Module ArithmeticFusedFutureContexts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation h:=amount.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation sort0:=(unary TSort Zero).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation prefix:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation ready:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation wf P n D:=(ArithmeticCheckerFacts.fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]).
Local Abbreviation call:=ArithmeticNormalizedProgram.query.
Local Abbreviation inhabited:=ArithmeticFusedFuturePopulation.context_at.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition width D:=ArithmeticNumericEnvelopes.ambient (Add D sort0).
Definition length D d X:=ArithmeticEnvironmentCodeBudget.result Zero Zero (width D) d X.
Definition ceiling D h:=Exp (ArithmeticRawExponentBudget.exponent Zero (width D) (Add Zero h)).
Definition finances P n D:=let top:=Add n (h P) in And (ready P) (And (wf P n D)
 (And (Le (ceiling D (h P)) (seed P)) (And (Le (invoke Natural [Zero;Zero]) (scope_bound P))
 (And (Le (invoke Scope [top;sort0]) (scope_bound P)) (And (Le (call ArithmeticNormalizedProgram.AtomicNormal [top;sort0]) (out_aux_bound P))
 (And (Le (call ArithmeticNormalizedProgram.Normal [top;sort0]) (out_aux_bound P))
 (Le (call ArithmeticNormalizedProgram.Typing [top;seed P;sort0;sort0]) (out_aux_bound P)))))))).
Local Opaque ArithmeticCheckerFacts.fact.
Lemma finances_ren P n D f:rename_formula f (finances P n D)=finances (rename_parameters f P) (rename_term f n) (rename_term f D).
Proof. unfold finances,call;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,?ArithmeticCheckerFacts.fact_rename,?ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Local Transparent ArithmeticCheckerFacts.fact.
Definition small G D d x (B:derives G (Le x (Add D sort0))):derives G (ArithmeticRawExponentBudget.result Zero (width D) d x).
Proof. apply ArithmeticRawExponentBudget.input;unfold width,ArithmeticPairEnvelope.envelope;eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact B|apply ArithmeticNumericEnvelopes.value_envelope]. Defined.
Definition bound G P n D d X (M:derives G (finances P n D)) (B:derives G (Le d (h P))) (Z:derives G (length D d X)):derives G (Le X (seed P)).
Proof. eapply transitive with (t:=ceiling D (h P));[|get M]. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply (ArithmeticCallEnvelope.enlarge G _ (ArithmeticRawExponentBudget.exponent Zero (width D) (Add Zero (h P))));
 [apply ArithmeticRawExponentBudget.monotone,ArithmeticAdditionOrder.right_monotone;exact B|exact Z]. Defined.
Definition value P n D d X:=And (length D d X) (prefix P n D d X).
Definition witness P n D d:=BEx (seed P) (value (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (shift_term d) (Var 0)).
Definition row P n D d:=Imp (Le d (h P)) (witness P n D d).
Definition property P n D:=row (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (Var 0).
Lemma value_ren P n D d X g:rename_formula g (value P n D d X)=value (rename_parameters g P) (rename_term g n) (rename_term g D) (rename_term g d) (rename_term g X).
Proof. unfold value,length;cbn [rename_formula];rewrite ArithmeticEnvironmentCodeBudget.result_rename,ArithmeticTypedOffsetPrefix.state_rename;reflexivity. Qed.
Lemma value_sub P n D d X g:subst_formula g (value P n D d X)=value (subst_parameters g P) (subst_term g n) (subst_term g D) (subst_term g d) (subst_term g X).
Proof. unfold value,length;cbn [subst_formula];rewrite ArithmeticEnvironmentCodeBudget.result_subst,ArithmeticTypedOffsetPrefix.state_subst;reflexivity. Qed.
Lemma witness_ren P n D d g:rename_formula g (witness P n D d)=witness (rename_parameters g P) (rename_term g n) (rename_term g D) (rename_term g d).
Proof. unfold witness,BEx;cbn [rename_formula rename_term];rewrite value_ren,parameters_shift,!rename_shift;reflexivity. Qed.
Local Lemma liftP P g:subst_parameters (lift_subst g) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters g P).
Proof. exact (up_parameters_subst 1 P g). Qed.
Lemma row_sub P n D d g:subst_formula g (row P n D d)=row (subst_parameters g P) (subst_term g n) (subst_term g D) (subst_term g d).
Proof. unfold row,witness,BEx;cbn [subst_formula subst_term];rewrite value_sub,liftP,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma row_ren P n D d g:rename_formula g (row P n D d)=row (rename_parameters g P) (rename_term g n) (rename_term g D) (rename_term g d).
Proof. unfold row;cbn [rename_formula];rewrite witness_ren;reflexivity. Qed.
Lemma row_bound P n D d:bounded (row P n D d).
Proof. apply bounded_imp;[constructor|apply bounded_ex,bounded_and;[constructor|apply ArithmeticTypedOffsetPrefix.state_bounded]]. Qed.
Lemma prop_inst P n D d:inst d (property P n D)=row P n D d.
Proof. unfold property,inst;rewrite row_sub,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_next P n D:subst_formula next_subst (property P n D)=row (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (Succ (Var 0)).
Proof. unfold property;rewrite row_sub,!ArithmeticOrderDeductions.next_shift;f_equal. unfold subst_parameters,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro x;apply ArithmeticOrderDeductions.next_shift. Qed.
Definition pack G P n D d X (M:derives G (finances P n D)) (B:derives G (Le d (h P))) (V:derives G (value P n D d X)):derives G (witness P n D d).
Proof. apply (ex_intro _ _ X);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite value_sub,parameters_inst,!instantiate_shift_term;cbn [subst_term].
 apply and_intro;[eapply bound;[exact M|exact B|get V]|exact V]. Defined.
Definition initial G P n D (M:derives G (finances P n D)):derives G (row P n D Zero).
Proof. apply imp_intro;eapply (pack _ P n D Zero D);[apply under;exact M|apply here|apply and_intro].
 - apply small,ArithmeticAdditionCancellation.extend_right.
 - eapply ArithmeticTypedOffsetPrefix.initial;apply under;get M.
Defined.
Definition extend G P n D d X (M:derives G (finances P n D)) (B:derives G (Le (Succ d) (h P))) (V:derives G (value P n D d X)):derives G (witness P n D (Succ d)).
Proof.
 assert (P0:derives G (ready P)) by (get M). assert (BN:derives G (Le d (h P))) by (apply ArithmeticCallBounds.forget_successor;exact B).
 assert (H:derives G (Le (Add n d) (Add n (h P)))) by (apply ArithmeticAdditionOrder.right_monotone;exact BN).
 assert (BX:derives G (Le X (seed P))) by (eapply bound;[exact M|exact BN|get V]).
 assert (L:derives G (length D (Succ d) (ext X sort0))) by (apply ArithmeticEnvironmentCodeBudget.extension;[get V|apply small,ArithmeticDigitBounds.extend_left]).
 pose proof (ArithmeticTypingOffsetModels.scope_original _ P P0) as MS;pose proof (ArithmeticTypingOffsetModels.target_original _ P P0) as MT.
 pose proof (ArithmeticTypingOffsetSetup.target_auxiliary _ P P0) as MN.
 pose proof (ArithmeticNumericConstructors.zero _ (scope_bound P) (scope_table P) MS ltac:(get M)) as N0.
 pose proof (ArithmeticTypingOffsetInsertion.scope_fact _ P Natural [Zero;Zero] P0 N0) as top0.
 assert (S0:derives G (ArithmeticCheckerFacts.fact (scope_table P) (Succ (scope_bound P)) Scope [Add n d;sort0])).
 { eapply (ArithmeticScopeConstructors.leaf _ false _ _ _ Zero Zero);[exact MS|exact N0|apply eq_reflexivity|].
   eapply transitive with (t:=invoke Scope [Add n (h P);sort0]);[|get M]. unfold invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 pose proof (ArithmeticTypingOffsetInsertion.scope_fact _ P Scope [Add n d;sort0] P0 S0) as SS.
 assert (NN:derives G (ArithmeticNormalizedFacts.fact (out_aux P) (Succ (out_aux_bound P)) ArithmeticNormalizedProgram.Normal [Add n d;sort0])).
 { eapply ArithmeticNormalConstructors.atomic;[exact MN|eapply (ArithmeticNormalConstructors.leaf _ false _ _ _ _ _ Zero);[exact MN|exact SS|]|].
   - eapply transitive with (t:=call ArithmeticNormalizedProgram.AtomicNormal [Add n (h P);sort0]);[|get M];unfold call,invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
   - eapply transitive with (t:=call ArithmeticNormalizedProgram.Normal [Add n (h P);sort0]);[|get M];unfold call,invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 assert (VX:derives G (prefix P n D d X)) by (get V).
 assert (TS:derives G (ArithmeticNormalizedFacts.fact (out_aux P) (Succ (out_aux_bound P)) ArithmeticNormalizedProgram.Typing [Add n d;X;sort0;sort0])).
 { eapply (ArithmeticTypedSortRule.sort _ (out_bound P) (out_aux_bound P) (out_original P) (out_aux P) _ _ Zero Zero);[exact MT|exact MN|get VX|exact top0|].
   eapply transitive with (t:=call ArithmeticNormalizedProgram.Typing [Add n (h P);seed P;sort0;sort0]);[|get M];unfold call,invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 eapply (pack _ P n D (Succ d) (ext X sort0));[exact M|exact B|apply and_intro;[exact L|]].
 eapply (ArithmeticTypedOffsetPrefix.extension _ P n D d X sort0 Zero Zero (scope_bound P) (scope_table P));
 [exact P0|eapply transitive;[exact B|exact (ArithmeticTypingOffsetModels.amount_input_bound _ P P0)]|eapply ArithmeticTypingOffsetCarrier.wf_scope;[exact P0|get M]|
 exact VX|exact MS|exact (ArithmeticTypingOffsetModels.scope_context_bound _ P P0)|exact S0|exact TS|exact NN|exact top0|eapply bound;[exact M|exact B|exact L]].
Defined.
Definition next G P n D d (M:derives G (finances P n D)) (I:derives G (row P n D d)):derives G (row P n D (Succ d)).
Proof.
 apply imp_intro. pose (C:=Le (Succ d) (h P)::G).
 pose proof (imp_elim C _ _ (under _ _ _ I) (ArithmeticCallBounds.forget_successor C d (h P) (here _ _))) as X.
 pose proof (renaming C _ Datatypes.S (under _ _ _ M)) as PM;rewrite finances_ren in PM.
 pose proof (renaming C _ Datatypes.S (here G (Le (Succ d) (h P)))) as PB.
 eapply ex_elim;[exact X|];unfold shift_formula;rewrite witness_ren.
 eapply (extend _ (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (shift_term d) (Var 0));[apply under;exact PM|apply under;exact PB|eapply and_right;apply here].
Defined.
Definition every G P n D (M:derives G (finances P n D)):derives G (All (property P n D)).
Proof. apply induct;[apply row_bound|rewrite prop_inst;apply initial,M|]. pose proof (renaming _ _ Datatypes.S M) as PM;rewrite finances_ren in PM.
 apply all_intro,imp_intro;rewrite prop_next;eapply next;[apply under;exact PM|apply here]. Defined.
Definition forget G P n D d (H:derives G (witness P n D d)):derives G (inhabited P n D d).
Proof. eapply ex_elim;[exact H|];unfold shift_formula;rewrite ArithmeticFusedFuturePopulation.context_at_ren.
 apply (ex_intro _ _ (Var 0));unfold inst;cbn [subst_formula subst_term replace_zero];rewrite ArithmeticTypedOffsetPrefix.state_subst,parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[eapply and_left;apply here|do 2 eapply and_right;apply here]. Defined.
Definition populate G P n D (M:derives G (finances P n D)):derives G (ArithmeticFusedFuturePopulation.populated P n D).
Proof. pose proof (renaming _ _ Datatypes.S M) as PM;rewrite finances_ren in PM.
 apply all_intro,imp_intro;apply forget.
 match goal with |-derives ?C _=>pose proof (all_elim C _ (Var 0) (every C (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (under _ _ _ PM))) as T end.
 rewrite prop_inst in T;eapply imp_elim;[exact T|apply here].
Defined.
End ArithmeticFusedFutureContexts.
Print Assumptions ArithmeticFusedFutureContexts.populate.
