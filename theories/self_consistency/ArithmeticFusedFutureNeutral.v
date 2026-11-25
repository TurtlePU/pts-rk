(** A directly shifted variable stays typed in every actual suffix prefix.
    The suffix map moves its lookup, and the literal variable-offset clause
    identifies its output numeral and index. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticStructuralCallBounds
 ArithmeticIndexOffset ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftIndexSyntax ArithmeticOffsetLookupSyntax ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticAuxiliaryTypingConstructors ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOperations ArithmeticTypingOffsetReamount ArithmeticTypingOffsetLeaves ArithmeticFixedOriginInterpretation ArithmeticFusedFutureTyping ArithmeticFusedLookupIndex.
Module ArithmeticFusedFutureNeutral.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Module F:=ArithmeticFusedFutureTyping.ArithmeticFusedFutureTyping.
Module K:=ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Module O:=ArithmeticTypingOffsetOperations.ArithmeticTypingOffsetOperations.
Module R:=ArithmeticTypingOffsetReamount.ArithmeticTypingOffsetReamount.
Local Abbreviation sub:=P.substitutions.
Local Abbreviation sp P0 op xs:=(fact (P.scope_table P0) (Succ (P.scope_bound P0)) op xs).
Local Abbreviation obs P0 op xs:=(fact (U.offset_syntax (sub P0)) (Succ (P.offset_bound P0)) op xs).
Local Abbreviation view P0 e i v b j:=(ArithmeticOffsetShiftIndexSyntax.point (U.offset_syntax (sub P0)) (Succ (P.offset_bound P0)) Zero e i v b j).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation rn:=rename_term.
Local Abbreviation nr:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Local Ltac pair:=apply ArithmeticStructuralCallBounds.pair_monotone.
Definition start P0 J n D u A a i h:=And (F.interpretation P0 J) (And (sp P0 Context [n;D]) (And (Eq u (unary TVar a))
 (And (obs P0 Natural [a;i]) (And (sp P0 Lookup [D;i;A]) (Le h (U.source_bound (sub P0))))))).
Lemma start_ren P0 J n D u A a i h f:rename_formula f (start P0 J n D u A a i h)=start (P.rename_parameters f P0) (nr f J) (rn f n) (rn f D)
 (rn f u) (rn f A) (rn f a) (rn f i) (rn f h).
Proof. unfold start;cbn [rename_formula];rewrite F.interpretation_ren,!fact_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition typed G P0 J n D u A a i h I e X v V b j (S:derives G (start P0 J n D u A a i h))
 (W:derives G (F.possible (R.at_amount P0 h I) n D u A e X v V)) (Z:derives G (view P0 e i v b j)):derives G (ty J (Add n e) X v V).
Proof.
 pose proof (and_left _ _ _ S) as IN;pose proof (and_left _ _ _ IN) as M;pose proof (and_left _ _ _ (and_right _ _ _ IN)) as MJ.
 assert (eb:derives G (Le e (U.source_bound (sub P0)))) by (eapply transitive;[exact (and_left _ _ _ W)|field S]).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ W))) as st.
 assert (LU:derives G (fact (P.out_original P0) (Succ (P.out_bound P0)) Lookup [X;j;V])).
 { eapply (ArithmeticOffsetLookupSyntax.use_map _ (sub P0) (P.scope_bound P0) (P.scope_table P0) (P.out_bound P0) (P.out_original P0) D X Zero e i A j V);
   [field st|exact eb|field S|field Z|field W]. }
 assert (head:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [Add n e;X;v;V]) (P.out_aux_bound P0))).
 { eapply transitive;[|exact (ArithmeticTypingOffsetSetup.typing_head_capacity _ _ M)].
   pair;[apply reflexive|pair;[|pair;[|pair;[|pair;[|apply reflexive]]]]].
   - eapply transitive;[eapply (ArithmeticTypedOffsetPrefix.depth _ P0 n D e M);[field S|exact eb]|exact (ArithmeticTypedOffsetPrefix.seed_context _ _ M)].
   - eapply transitive;[field W|exact (ArithmeticTypedOffsetPrefix.seed_context _ _ M)].
   - eapply transitive;[apply (ArithmeticOffsetSubstitutionSyntax.field G (sub P0) Zero e u v 3);field W|exact (ArithmeticTypingOffsetSetup.offset_context_capacity _ _ M)].
   - eapply transitive;[apply (ArithmeticOffsetSubstitutionSyntax.field G (sub P0) Zero e A V 3);field W|exact (ArithmeticTypingOffsetSetup.offset_context_capacity _ _ M)].
 }
 eapply (ArithmeticRelativeModelCarrier.two_model_fact _ (P.out_aux_bound P0) _ (P.out_bound P0) _ (P.out_original P0) _ (P.out_aux P0) _ ArithmeticNormalizedProgram.Typing);
 [field IN|field IN|exact (K.target_original _ _ M)|exact (ArithmeticHereditaryNormalSetup.original_model _ _ MJ)|exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ M)|exact (ArithmeticHereditaryNormalSetup.normal_model _ _ MJ)|].
 eapply ArithmeticTypingOffsetLeaves.values_transport;[exact (and_left _ _ _ Z)|apply eq_reflexivity|].
 eapply ArithmeticAuxiliaryTypingConstructors.variable;[exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ M)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ _ M)|field st|
 exact (O.offset_syntax_fact _ _ Natural _ M (and_left _ _ _ (and_right _ _ _ Z)))|exact LU| |].
 - exact (ArithmeticFusedLookupIndex.bound _ _ _ (Add n e) X j V (K.target_original _ _ M) (and_left _ _ _ st) LU).
 - eapply ArithmeticTypingOffsetLeaves.values_bound;[exact (and_left _ _ _ Z)|apply eq_reflexivity|exact head].
Defined.
Definition at_world G P0 J n D u A a i h I e X v V (S:derives G (start P0 J n D u A a i h))
 (W:derives G (F.possible (R.at_amount P0 h I) n D u A e X v V)):derives G (ty J (Add n e) X v V).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ S)) as M.
 assert (sh:derives G (ArithmeticOffsetSubstitutionSyntax.offset (sub P0) Zero e (unary TVar a) v)).
 { eapply ArithmeticFactTransport.transport;[|field W];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[field S|split;[apply eq_reflexivity|exact tt]]]]. }
 pose proof (ArithmeticOffsetShiftIndexView.variable_view _ (P.offset_bound P0) _ _ Zero e a i v (O.offset_original _ _ M) (O.offset_model _ _ M) ltac:(field S) sh) as ww.
 pose (b:=P.offset_bound P0);pose proof (push 2 b G _ S) as SS;unfold raise in SS;rewrite start_ren in SS.
 pose proof (push 2 b G _ W) as WW;unfold raise in WW;rewrite F.possible_ren,R.at_amount_rename in WW.
 eapply (eliminate 2 b);[|exact ww];unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply (typed _ (P.up_parameters 2 P0) (ArithmeticHereditaryNormalSetup.up_parameters 2 J) (up 2 n) (up 2 D) (up 2 u) (up 2 A) (up 2 a) (up 2 i)
 (up 2 h) (up 2 I) (up 2 e) (up 2 X) (up 2 v) (up 2 V) (Var 1) (Var 0));[apply under;exact SS|apply under;exact WW|apply here].
Defined.
Definition future G P0 J n D u A a i h I (S:derives G (start P0 J n D u A a i h)):
 derives G (F.all_prefixes (R.at_amount P0 h I) J n D u A).
Proof. pose (b:=F.box (R.at_amount P0 h I));pose proof (push 4 b G _ S) as SS;unfold raise in SS;rewrite start_ren in SS.
 apply introduce,imp_intro;eapply (at_world _ (P.up_parameters 4 P0) (ArithmeticHereditaryNormalSetup.up_parameters 4 J) (up 4 n) (up 4 D) (up 4 u) (up 4 A) (up 4 a) (up 4 i)
 (up 4 h) (up 4 I));[apply under;exact SS|apply here].
Defined.
End ArithmeticFusedFutureNeutral.
Print Assumptions ArithmeticFusedFutureNeutral.future.
