(** Original entries and fresh variables remain typed in retained-binder
    worlds. Computed prefix-only entries require a separate stronger proof. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds
 ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticFactTransport
 ArithmeticNaturalHeadRecovery ArithmeticScopePolynomialRecovery ArithmeticOriginalModelExistence ArithmeticFusedContextRecovery
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup ArithmeticFixedOriginSyntax
 ArithmeticPrefixVariableSyntax ArithmeticRetainedTypingSupport ArithmeticFusedFutureEntry ArithmeticFusedFutureSupportedValue ArithmeticFusedFutureAnchor
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedEntries ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionLeaves.
Module ArithmeticFusedFutureGuardedSupport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term.
Local Abbreviation start:=ArithmeticFusedFutureSupportedValue.start.
Local Abbreviation ready:=ArithmeticFusedFutureAnchor.ready.
Local Abbreviation var:=ArithmeticPrefixVariableSyntax.point.
Local Abbreviation box:=ArithmeticFusedFutureInsertions.box.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition variable_args G P J n D d X l h c s u V a i R
 (H:derives G (start P J n D d X h c s u V)) (eq:derives G (Eq l (Add n d)))
 (C:derives G (ready P n D d X h c R)) (T:derives G (var (out_bound P) (out_original P) l X u V a i))
 (space:derives G (Le (ArithmeticScopePolynomialRecovery.capacity s) (scope_bound P))):
 derives G (ArithmeticFusedFutureInsertionLeaves.variable_args P (Add n d) X a i V).
Proof.
 pose proof (ArithmeticFusedFutureSupportedValue.variable_data G P J n D d X l h c s u V a i R H eq C T) as v.
 pose proof (and_left _ _ _ (and_left _ _ _ H)) as hp.
 assert (depth:derives G (Le (Add n d) s)) by
  (eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope [Add n d;u] 0)|field H]).
 assert (code:derives G (Le a s)).
 { eapply transitive;[|eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope [Add n d;u] 1)|field H]].
   eapply right_equality;[apply symmetry;field T|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 assert (num:derives G (fact (scope_table P) (Succ (scope_bound P)) Natural [a;i])).
 { eapply (ArithmeticNaturalHeadRecovery.recover _ (out_bound P) (out_original P));
   [exact (ArithmeticTypingOffsetModels.target_original _ _ hp)|exact (ArithmeticTypingOffsetModels.scope_original _ _ hp)|field T|].
   eapply transitive;[|exact (ArithmeticScopePolynomialRecovery.numeral_cover G s _ space)].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[exact code|]].
   apply ArithmeticStructuralCallBounds.pair_monotone;[eapply transitive;[apply ArithmeticCallBounds.forget_successor;field v|exact depth]|apply reflexive]. }
 unfold ArithmeticFusedFutureInsertionLeaves.variable_args;repeat first [field v|exact num|apply and_intro].
Defined.
Definition variable_at G P J n D d X l h c s u V a i R m e I k Y y B
 (H:derives G (start P J n D d X h c s u V)) (eq:derives G (Eq l (Add n d)))
 (C:derives G (ready P n D d X h c R)) (T:derives G (var (out_bound P) (out_original P) l X u V a i))
 (space:derives G (Le (ArithmeticScopePolynomialRecovery.capacity s) (scope_bound P)))
 (call:derives G (ArithmeticFusedFutureGuardedWorld.possible
  (ArithmeticFusedFutureGuardedWorld.Parameters P n h m) (Add n d) X u V e I k Y y B)):
 derives G (ArithmeticTypedEnvironmentSyntax.typing (out P) (Add (Add n d) e) Y y B).
Proof.
 eapply (ArithmeticFusedFutureInsertionLeaves.var_at _ P (Add n d) X a i V e I k Y y B);
 [field (and_left _ _ _ H)|exact (variable_args _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H eq C T space)|].
 apply and_intro;[field (and_left _ _ _ call)|apply and_intro;[|field call]].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ call))].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[field T|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition variable_future G P J n D d X l h c s u V a i R m
 (H:derives G (start P J n D d X h c s u V)) (eq:derives G (Eq l (Add n d)))
 (C:derives G (ready P n D d X h c R)) (T:derives G (var (out_bound P) (out_original P) l X u V a i))
 (space:derives G (Le (ArithmeticScopePolynomialRecovery.capacity s) (scope_bound P))):
 derives G (ArithmeticFusedFutureGuardedWorld.all (ArithmeticFusedFutureGuardedWorld.Parameters P n h m) (Add n d) X u V).
Proof.
 pose proof (push 6 (box P) G _ H) as hh;unfold raise in hh;rewrite ArithmeticFusedFutureSupportedValue.start_ren in hh.
 pose proof (push 6 (box P) G _ eq) as ee.
 pose proof (push 6 (box P) G _ C) as cc;unfold raise in cc;rewrite ArithmeticFusedFutureAnchor.ready_ren in cc.
 pose proof (push 6 (box P) G _ T) as tt;unfold raise in tt;rewrite ArithmeticPrefixVariableSyntax.point_rename in tt.
 pose proof (push 6 (box P) G _ space) as ss;unfold raise in ss;cbn [rename_formula] in ss;rewrite ArithmeticScopePolynomialRecovery.capacity_rename in ss.
 apply introduce,imp_intro;eapply (variable_at _ (up_parameters 6 P) (ArithmeticHereditaryNormalSetup.up_parameters 6 J)
  (up 6 n) (up 6 D) (up 6 d) (up 6 X) (up 6 l) (up 6 h) (up 6 c) (up 6 s) (up 6 u) (up 6 V) (up 6 a) (up 6 i) (up 6 R) (up 6 m));
 [apply under;exact hh|apply under;exact ee|apply under;exact cc|apply under;exact tt|apply under;exact ss|apply here].
Defined.
Definition with_model G P J n D d X l h c s u V L R m
 (H:derives G (start P J n D d X h c s u V)) (eq:derives G (Eq l (Add n d)))
 (C:derives G (ready P n D d X h c R)) (T:derives G (ArithmeticPrefixVariableSyntax.entry (out_bound P) (out_original P) L l X u V))
 (space:derives G (Le (ArithmeticScopePolynomialRecovery.capacity s) (scope_bound P))):
 derives G (ArithmeticFusedFutureGuardedWorld.all (ArithmeticFusedFutureGuardedWorld.Parameters P n h m) (Add n d) X u V).
Proof.
 pose proof (push 2 L G _ H) as hh;unfold raise in hh;rewrite ArithmeticFusedFutureSupportedValue.start_ren in hh.
 pose proof (push 2 L G _ eq) as ee.
 pose proof (push 2 L G _ C) as cc;unfold raise in cc;rewrite ArithmeticFusedFutureAnchor.ready_ren in cc.
 pose proof (push 2 L G _ space) as ss;unfold raise in ss;cbn [rename_formula] in ss;rewrite ArithmeticScopePolynomialRecovery.capacity_rename in ss.
 eapply (eliminate 2 L);[|exact T]. unfold raise;rewrite ArithmeticFusedFutureGuardedWorld.all_ren.
 eapply (variable_future _ (up_parameters 2 P) (ArithmeticHereditaryNormalSetup.up_parameters 2 J)
  (up 2 n) (up 2 D) (up 2 d) (up 2 X) (up 2 l) (up 2 h) (up 2 c) (up 2 s) (up 2 u) (up 2 V) (Var 1) (Var 0) (up 2 R) (up 2 m));
 [apply under;exact hh|apply under;exact ee|apply under;exact cc|apply here|apply under;exact ss].
Defined.
Definition variable G P J n D d X l h c s u V L m
 (H:derives G (start P J n D d X h c s u V)) (eq:derives G (Eq l (Add n d)))
 (T:derives G (ArithmeticPrefixVariableSyntax.entry (out_bound P) (out_original P) L l X u V))
 (space:derives G (Le (ArithmeticScopePolynomialRecovery.capacity s) (scope_bound P))):
 derives G (ArithmeticFusedFutureGuardedWorld.all (ArithmeticFusedFutureGuardedWorld.Parameters P n h m) (Add n d) X u V).
Proof.
 pose proof (renaming _ _ Datatypes.S H) as hh;rewrite ArithmeticFusedFutureSupportedValue.start_ren in hh.
 pose proof (renaming _ _ Datatypes.S eq) as ee.
 pose proof (renaming _ _ Datatypes.S T) as tt;rewrite ArithmeticPrefixVariableSyntax.entry_rename in tt.
 pose proof (renaming _ _ Datatypes.S space) as ss;cbn [rename_formula] in ss;rewrite ArithmeticScopePolynomialRecovery.capacity_rename in ss.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (ArithmeticFusedContextRecovery.capacity c) (Succ (ArithmeticFusedContextRecovery.capacity c)))|].
 unfold shift_formula;rewrite ArithmeticFusedFutureGuardedWorld.all_ren.
 eapply with_model;[apply under;exact hh|apply under;exact ee|eapply ArithmeticFusedFutureAnchor.compact;[apply under;field hh|]|apply under;exact tt|apply under;exact ss].
 match goal with |-derives (?w::?J0) _=>pose proof (and_right _ _ _ (here J0 w)) as z;
  unfold shift_term in z;cbn [rename_term] in z;rewrite ArithmeticFusedContextRecovery.capacity_rename in z;exact z end.
Defined.
Definition retained G P J n D d X l h c s u V L m
 (H:derives G (start P J n D d X h c s u V)) (eq:derives G (Eq l (Add n d)))
 (T:derives G (ArithmeticRetainedTypingSupport.support P L n D d l X u V))
 (space:derives G (Le (ArithmeticScopePolynomialRecovery.capacity s) (scope_bound P))):
 derives G (ArithmeticFusedFutureGuardedWorld.all (ArithmeticFusedFutureGuardedWorld.Parameters P n h m) (Add n d) X u V).
Proof.
 eapply or_elim;[exact T|eapply ArithmeticFusedFutureGuardedEntries.fixed|eapply variable].
 - apply under;exact (ArithmeticFusedFutureAnchor.construct _ P n D d X h c (and_left _ _ _ H)).
 - apply here.
 - apply under;exact H.
 - apply under;exact eq.
 - apply here.
 - apply under;exact space.
Defined.
End ArithmeticFusedFutureGuardedSupport.
Print Assumptions ArithmeticFusedFutureGuardedSupport.retained.
