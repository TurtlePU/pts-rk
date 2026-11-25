(** A bound fixed before either typed decoration is selected. The
    temporary typing/offset family does not occur in this scalar. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticHereditaryNormalSetup ArithmeticRankStampWitness ArithmeticAdditionOrder ArithmeticIteratedEnvironmentBounds ArithmeticStructuralCallBounds ArithmeticStampCopyLexicalStorage ArithmeticStampCopyProgram ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticScopeCarrier ArithmeticTypedContractumScope ArithmeticSelectedStampWitness ArithmeticTypedContractumStamps ArithmeticContractumStampStore ArithmeticStampCopyGuardedSupply ArithmeticStampCopyGuardedSource ArithmeticGuardedContractumStore ArithmeticRankedSubstitutionBudget ArithmeticStampCopySupply ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticTypedGuardedContractumBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation fs:=(nat->term).
Local Abbreviation car:=ArithmeticRankStampWitness.carrier.
Local Abbreviation lex:=ArithmeticStampCopyGuardedSource.common_at.
Local Abbreviation gs:=ArithmeticStampCopyGuardedSource.size_at.
Local Abbreviation budget:=ArithmeticStampCopyGuardedSupply.budget_at.
Local Abbreviation stor:=ArithmeticGuardedContractumStore.cost.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Definition fields (C W k r n l:term) (i:nat):=match i with 0|22=>C|7=>W|9=>k|11=>l|13=>r|26=>n|_=>Zero end.
Definition price C W k r n l B:=budget (fields C W k r n l) B.
Definition origin_bound P r:=ArithmeticTypedContractumScope.source P (Add r (car P)).
Lemma origin_bound_ren P r f:rn f (origin_bound P r)=origin_bound (rename_parameters f P) (rn f r).
Proof. unfold origin_bound;rewrite ArithmeticTypedContractumScope.source_ren;reflexivity. Qed.
Definition bound P W (s:fs):=price (car P) W (s 11) (s 12) (s 0) (car P) (origin_bound P (s 12)).
Lemma price_ren C W k r n l B f:rn f (price C W k r n l B)=price (rn f C) (rn f W) (rn f k) (rn f r) (rn f n) (rn f l) (rn f B).
Proof. unfold price;rewrite ArithmeticStampCopyGuardedSupply.budget_at_ren;reflexivity. Qed.
Lemma bound_ren P W s f:rn f (bound P W s)=bound (rename_parameters f P) (rn f W) (ren f s).
Proof. unfold bound;rewrite price_ren,origin_bound_ren;reflexivity. Qed.
Local Abbreviation zcost:=ArithmeticRankedSubstitutionBudget.cost.
Local Abbreviation rcost:=ArithmeticStampCopySupply.copy_cap.
Local Abbreviation copyq:=ArithmeticStampCopyProgram.query.
Local Abbreviation selq:=ArithmeticSelectedStampProgram.query.
Local Abbreviation guardq:=ArithmeticGuardedStampProgram.query.
Local Abbreviation plus:=ArithmeticAdditionOrder.monotone.
Definition copy_order G s t (H:derives G (Le s t)):derives G (Le (copyq s s s s s) (copyq t t t t t)).
Proof. repeat first [exact H|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Qed.
Definition row_order G s t (H:derives G (Le s t)):derives G (Le (Add (selq s s s s s) (guardq s s s)) (Add (selq t t t t t) (guardq t t t))).
Proof. apply plus;repeat first [exact H|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Qed.
Definition size_order G C W A D n (H:derives G (Le A D)):derives G (Le (ArithmeticStampCopyGuardedSource.price C W A n C) (ArithmeticStampCopyGuardedSource.price C W D n C)).
Proof. unfold ArithmeticStampCopyGuardedSource.price,ArithmeticStampCopyLexicalStorage.capacity;apply plus;[apply reflexive|apply plus;[apply reflexive|]].
 apply row_order,plus;[apply reflexive|apply plus;[apply reflexive|apply plus;[apply reflexive|exact H]]]. Qed.
Definition fee_order G s t (H:derives G (Le s t)):derives G (Le (ArithmeticGuardedContractumStore.fee s) (ArithmeticGuardedContractumStore.fee t)).
Proof. apply plus;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone;exact H]. Qed.
Lemma increase G C W k r n l B (L:derives G (Le l C)):derives G (Le (price C W k r n l B) (price C W k r n C B)).
Proof. pose (p:=fields C W k r n l);pose (q:=fields C W k r n C).
 assert (a:derives G (Le (zcost p C) (zcost q C))) by (exact (ArithmeticContractumStampStore.bound G C W k l L)).
 assert (v:derives G (Le (rcost p) (rcost q))) by (apply copy_order,plus;[apply reflexive|apply plus;[exact a|apply plus;[exact L|apply reflexive]]]).
 apply plus;[apply fee_order;exact a|apply plus;[apply reflexive|apply fee_order,size_order;exact v]].
Qed.
End ArithmeticTypedGuardedContractumBudget.
Print Assumptions ArithmeticTypedGuardedContractumBudget.increase.
