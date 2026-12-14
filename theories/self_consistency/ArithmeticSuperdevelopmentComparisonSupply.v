(** The tables for an entire comparison can be chosen internally from its
    data bound.  All rows use these same three least relations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticTermTowerBounds ArithmeticParallelPassBounds ArithmeticTypedSourceGreedyReplay ArithmeticCheckerFacts ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSquareAt ArithmeticSuperdevelopmentSubstitutionScope ArithmeticSuperdevelopmentSquareEntry ArithmeticSuperdevelopmentSubstitutionSupplyBudget ArithmeticSuperdevelopmentSubstitutionSupply ArithmeticSuperdevelopmentComparisonTables ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentComparisonSupply.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Abbreviation table:=(ArithmeticSuperdevelopmentComparisonTables.main 1600).
Local Abbreviation scope:=(ArithmeticSuperdevelopmentComparisonTables.scope 1600).
Local Abbreviation data:=ArithmeticTypedSourceGreedyReplay.bound.
Local Abbreviation law:=ArithmeticSuperdevelopmentSquareAt.law.
Local Abbreviation limit:=ArithmeticSuperdevelopmentSubstitutionScope.limit.
Local Abbreviation chk:=ArithmeticCheckerFacts.model.
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Opaque iterate.
Lemma table_rename x f:rename_term f (table x)=table (rename_term f x).
Proof. apply iterate_rename. Qed.
Lemma scope_rename x f:rename_term f (scope x)=scope (rename_term f x).
Proof. unfold ArithmeticSuperdevelopmentComparisonTables.scope;rewrite iterate_rename,table_rename;reflexivity. Qed.
Lemma limit_at x:ArithmeticSuperdevelopmentSubstitutionSupply.limit (data x)=iterate 1600 (ArithmeticSuperdevelopmentComparisonTables.seed x).
Proof. unfold ArithmeticSuperdevelopmentSubstitutionSupply.limit,ArithmeticSuperdevelopmentSubstitutionSupplyBudget.room,ArithmeticSuperdevelopmentSubstitutionSupplyBudget.raw,ArithmeticSuperdevelopmentSubstitutionSupplyBudget.scopes,ArithmeticSuperdevelopmentSubstitutionSupplyBudget.compact,ArithmeticSuperdevelopmentSubstitutionSupplyBudget.tier.
 rewrite <-!iterate_add;reflexivity. Qed.
Theorem supply G x X
 (go:forall K f A R H B F,move G K f->derives K (chk A R (Succ A))->derives K (super A R (Succ A) H)->derives K (chk B F (Succ B))->
 derives K (Le (raw (rename_term f x)) A)->derives K (Le (iterate 383 (rename_term f x)) A)->derives K (Le (limit (runs (rename_term f x)) A) B)->
 derives K (law A H R (Succ A) F (Succ B) (data (rename_term f x)))->derives K (rename_formula f X)):derives G X.
Proof.
 apply (ArithmeticSuperdevelopmentComparisonTables.tables G (table x) (scope x) X);intros K f R H F mv MR MH MF.
 rewrite table_rename in MR,MH;rewrite scope_rename in MF.
 pose (y:=rename_term f x).
 pose proof (ArithmeticSuperdevelopmentComparisonTables.guards 1600 K y) as caps.
 pose proof (and_left _ _ _ caps) as base;rewrite <-limit_at in base.
 pose proof (and_right _ _ _ caps) as g0;pose proof (and_right _ _ _ g0) as g1.
 eapply (go K f (table y) R H (scope y) F mv MR MH MF);[exact (and_left _ _ _ g0)|exact (and_left _ _ _ g1)|exact (and_right _ _ _ g1)|].
 eapply ArithmeticSuperdevelopmentSubstitutionSupply.square;[exact MF|exact MR|exact MH|eapply transitive;[exact base|apply increasing]|exact base|exact base].
Qed.
End ArithmeticSuperdevelopmentComparisonSupply.
Print Assumptions ArithmeticSuperdevelopmentComparisonSupply.supply.
