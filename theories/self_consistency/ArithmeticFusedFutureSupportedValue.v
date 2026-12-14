(** Every existing prefix support constructor supplies the future required
    by a new frame.  A fresh variable recovers its literal numeral and
    lookup, including when the source and destination observers differ. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticArgumentPruning ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticNaturalHeadRecovery
 ArithmeticScopeConstructors ArithmeticScopePolynomialRecovery ArithmeticFusedContextRecovery ArithmeticOriginalModelExistence ArithmeticContextLookupRecovery ArithmeticModelCarrier
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetOperations ArithmeticTypingOffsetReamount
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticHereditaryNormalSetup ArithmeticPrefixVariableSyntax ArithmeticPrefixTypingSupport
 ArithmeticFusedFutureTyping ArithmeticFusedFutureStored ArithmeticFusedFutureAnchor ArithmeticFusedFutureNeutral ArithmeticFusedFuturePrefixComposition ArithmeticFusedFutureRebase.
Module ArithmeticFusedFutureSupportedValue.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module A:=ArithmeticFusedFutureAnchor.ArithmeticFusedFutureAnchor.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Module S:=ArithmeticFusedFutureStored.ArithmeticFusedFutureStored.
Module K:=ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Local Abbreviation sub:=P.substitutions.
Local Abbreviation out:=P.out_bound.
Local Abbreviation ot:=P.out_original.
Local Abbreviation b:=P.scope_bound.
Local Abbreviation r:=P.scope_table.
Local Abbreviation mb:=ArithmeticFusedContextRecovery.capacity.
Local Abbreviation box:=ArithmeticScopePolynomialRecovery.capacity.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation var:=ArithmeticPrefixVariableSyntax.point.
Local Abbreviation loc:=S.local_value.
Local Abbreviation rn:=rename_term.
Local Abbreviation nr:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Local Ltac pair:=apply ArithmeticStructuralCallBounds.pair_monotone.
Definition start P0 J n D d X h c s u V:=And (A.start P0 n D d X h c) (And (ArithmeticFusedFutureTyping.interpretation P0 J)
 (And (Le (box s) (U.source_bound (sub P0))) (And (Le (invoke Scope [Add n d;u]) s) (Le (invoke Scope [Add n d;V]) s)))).
Lemma start_ren P0 J n D d X h c s u V f:rename_formula f (start P0 J n D d X h c s u V)=start (P.rename_parameters f P0) (nr f J) (rn f n) (rn f D)
 (rn f d) (rn f X) (rn f h) (rn f c) (rn f s) (rn f u) (rn f V).
Proof. unfold start;cbn [rename_formula];rewrite A.start_ren,ArithmeticFusedFutureTyping.interpretation_ren,ArithmeticScopePolynomialRecovery.capacity_rename,!ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition stored G P0 J n D d X h c s u V (H:derives G (start P0 J n D d X h c s u V)):derives G (S.data P0 J n D d X h s u V).
Proof. apply and_intro;[eapply A.construct;field H|exact (and_right _ _ _ H)]. Defined.
Definition variable P0 n X u V a i:=And (Eq u (unary TVar a))
 (And (Le (Succ i) n) (And (fact (r P0) (Succ (b P0)) Context [n;X])
 (And (fact (r P0) (Succ (b P0)) Lookup [X;i;V])
 (And (fact (U.source_table (sub P0)) (Succ (U.source_bound (sub P0))) Natural [a;i])
 (And (sc P0 n u) (sc P0 n V)))))).
Lemma variable_ren P0 n X u V a i f:rename_formula f (variable P0 n X u V a i)=
 variable (P.rename_parameters f P0) (rn f n) (rn f X) (rn f u) (rn f V) (rn f a) (rn f i).
Proof. unfold variable;cbn [rename_formula];rewrite !fact_rename,ArithmeticArgumentPruning.unary_rename,!ArithmeticTypingOffsetOrigin.type_scope_rename;reflexivity. Qed.
Definition variable_data G P0 J n D d X l h c s u V a i R (H:derives G (start P0 J n D d X h c s u V)) (eq:derives G (Eq l (Add n d)))
 (C:derives G (A.ready P0 n D d X h c R)) (T:derives G (var (out P0) (ot P0) l X u V a i)):derives G (variable P0 (Add n d) X u V a i).
Proof.
 pose proof (and_left _ _ _ H) as w;pose proof (and_left _ _ _ w) as M;pose proof (K.substitution_conditions _ _ M) as m.
 assert (g:derives G (Le (Succ i) (Add n d))) by (eapply right_equality;[exact eq|field T]).
 assert (cc:derives G (fact (r P0) (Succ (b P0)) Context [Add n d;X])).
 { eapply (ArithmeticModelCarrier.original_fact _ (mb c) (b P0) R (r P0));[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field w]|field C|exact (K.scope_original _ _ M)|field C]. }
 assert (lc:derives G (fact (r P0) (Succ (b P0)) Lookup [X;i;V])).
 { eapply (ArithmeticContextLookupRecovery.recover _ (mb c) R (b P0) (r P0) (out P0) (ot P0) (Add n d));[field C|exact (K.scope_original _ _ M)|exact (K.target_original _ _ M)|
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|field w]|exact (ArithmeticTypingOffsetInsertion.scope_target _ _ M)|field C|exact g|field T]. }
 assert (depth:derives G (Le (Add n d) s)) by (eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope [Add n d;u] 0)|field H]).
 assert (code:derives G (Le a s)).
 { eapply transitive;[|eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope [Add n d;u] 1)|field H]].
   eapply right_equality;[apply symmetry;field T|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 assert (nat0:derives G (fact (U.source_table (sub P0)) (Succ (U.source_bound (sub P0))) Natural [a;i])).
 { eapply (ArithmeticNaturalHeadRecovery.recover _ (out P0) (ot P0));[exact (K.target_original _ _ M)|exact (U.source_model _ _ m)|field T|].
   eapply transitive;[|exact (ArithmeticScopePolynomialRecovery.numeral_cover G s _ ltac:(field H))].
   pair;[apply reflexive|pair;[exact code|pair;[exact (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ g) depth)|apply reflexive]]]. }
 assert (su:derives G (sc P0 (Add n d) u)).
 { eapply ArithmeticCheckerFacts.two_equal;[apply eq_reflexivity|apply symmetry;field T|].
   eapply (ArithmeticScopeConstructors.leaf _ true _ _ (Add n d) a i);[exact (U.source_model _ _ m)|exact nat0|exact g|].
   eapply left_equality;[eapply ArithmeticCallCongruence.call_two_equal;[apply eq_reflexivity|field T]|].
   eapply transitive;[field H|exact (ArithmeticScopePolynomialRecovery.data_cover G s _ ltac:(field H))]. }
 pose proof (ArithmeticFusedFuturePrefixComposition.scoped G P0 (Add n d) X i V M cc lc) as sv.
 unfold variable;repeat first [field T|exact g|exact cc|exact lc|exact nat0|exact su|exact sv|apply and_intro].
Defined.
Definition neutral_point G P0 J n D d X l h c s u V I a i R (H:derives G (start P0 J n D d X h c s u V)) (eq:derives G (Eq l (Add n d)))
 (C:derives G (A.ready P0 n D d X h c R)) (T:derives G (var (out P0) (ot P0) l X u V a i)):derives G (loc P0 J n d X h I u V).
Proof.
 pose proof (variable_data G P0 J n D d X l h c s u V a i R H eq C T) as data.
 pose proof (and_left _ _ _ H) as w;pose proof (and_left _ _ _ w) as M;pose proof (K.substitution_conditions _ _ M) as m.
 apply and_intro;[field data|apply and_intro;[field data|]].
 eapply (ArithmeticFusedFutureNeutral.future _ P0 J (Add n d) X u V a i h I);unfold ArithmeticFusedFutureNeutral.start.
 apply and_intro;[field H|apply and_intro;[field data|apply and_intro;[field T|apply and_intro;[|apply and_intro;[field data|]]]]].
 - eapply (ArithmeticModelCarrier.original_fact _ (U.source_bound (sub P0)) (P.offset_bound P0));[exact (ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ m)|exact (U.source_model _ _ m)|exact (ArithmeticTypingOffsetOperations.offset_original _ _ M)|field data].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[field w|exact (K.amount_input_bound _ _ M)]].
Defined.
Definition with_model G P0 J n D d X l h c s u V I L R (H:derives G (start P0 J n D d X h c s u V)) (eq:derives G (Eq l (Add n d)))
 (C:derives G (A.ready P0 n D d X h c R)) (T:derives G (ArithmeticPrefixVariableSyntax.entry (out P0) (ot P0) L l X u V)):derives G (loc P0 J n d X h I u V).
Proof. pose proof (push 2 L G _ H) as HH;unfold raise in HH;rewrite start_ren in HH. pose proof (push 2 L G _ eq) as EE.
 pose proof (push 2 L G _ C) as CC;unfold raise in CC;rewrite A.ready_ren in CC.
 eapply (eliminate 2 L);[|exact T];unfold raise;rewrite S.local_ren;eapply neutral_point;[apply under;exact HH|apply under;exact EE|apply under;exact CC|apply here].
Defined.
Definition neutral G P0 J n D d X l h c s u V I L (H:derives G (start P0 J n D d X h c s u V)) (eq:derives G (Eq l (Add n d)))
 (T:derives G (ArithmeticPrefixVariableSyntax.entry (out P0) (ot P0) L l X u V)):derives G (loc P0 J n d X h I u V).
Proof. pose proof (renaming _ _ Datatypes.S H) as HH;rewrite start_ren in HH. pose proof (renaming _ _ Datatypes.S eq) as EE.
 pose proof (renaming _ _ Datatypes.S T) as TT;rewrite ArithmeticPrefixVariableSyntax.entry_rename in TT.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (mb c) (Succ (mb c)))|];unfold shift_formula;rewrite S.local_ren.
 eapply with_model;[apply under;exact HH|apply under;exact EE|eapply A.compact;[apply under;field HH|]|apply under;exact TT].
 match goal with |-derives (?w::?J0) _=>pose proof (and_right _ _ _ (here J0 w)) as M;unfold shift_term in M;cbn [rename_term] in M;rewrite ArithmeticFusedContextRecovery.capacity_rename in M;exact M end.
Defined.
Definition all G P0 J n D d X l h c s u V I L (H:derives G (start P0 J n D d X h c s u V)) (eq:derives G (Eq l (Add n d)))
 (T:derives G (ArithmeticPrefixTypingSupport.support P0 L n D d l X u V)):derives G (loc P0 J n d X h I u V).
Proof. pose proof (stored _ _ _ _ _ _ _ _ _ _ _ _ H) as W.
 eapply or_elim;[exact T|eapply S.fixed;[apply under;exact W|apply here]|]. eapply or_elim;[apply here|eapply neutral;[do 2 apply under;exact H|do 2 apply under;exact eq|apply here]|eapply S.computed;[do 2 apply under;exact W|apply here]].
Defined.
End ArithmeticFusedFutureSupportedValue.
Print Assumptions ArithmeticFusedFutureSupportedValue.all.
