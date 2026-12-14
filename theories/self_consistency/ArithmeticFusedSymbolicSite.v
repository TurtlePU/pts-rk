(** A bounded site for the original source model and two fixed pass
    observers. Slots are the depth, source context, substitution cutoff and
    operand, source subject and classifier, their raw terms, scripts and
    values, the sweep length and histories, the remaining source slots,
    and the sort of the source classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticFusedCompactVariableOrigin ArithmeticFusedSymbolicRecursiveTyping
 ArithmeticGuardedPlateauDescent ArithmeticTypingRowDescent ArithmeticCapturedBinderRows ArithmeticNormalHistorySyntax ArithmeticArgumentPruning
 ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticFusedSymbolicRecursivePair ArithmeticFusedSymbolicRecursiveBinder ArithmeticParallelPassObservation.
Module ArithmeticFusedSymbolicSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation srt:=(unary TSort). Local Abbreviation pair:=ArithmeticFusedSymbolicRecursivePair.pair.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Definition receipt Q (p:nat->term)n k U t x h u rounds L:=And (row Q n k U t x h u)(hist (p 0)(p 5)n x u rounds L).
Definition state Q p q (s:nat->term):=And (Le (s 15)(low Q))
 (And (src Q (s 15)(Succ(s 0))(s 1)(s 4)(s 5))(And (src Q (s 15)(Succ(s 0))(s 1)(s 5)(srt(s 16)))
 (And (receipt Q p (s 0)(s 2)(s 3)(s 4)(s 6)(s 7)(s 8)(s 12)(s 13))
 (receipt Q q (s 0)(s 2)(s 3)(s 5)(s 9)(s 10)(s 11)(s 12)(s 14))))).
Lemma receipt_ren Q p n k U t x h u rounds L f:rename_formula f (receipt Q p n k U t x h u rounds L)=
 receipt (rename_parameters f Q)(ren f p)(rn f n)(rn f k)(rn f U)(rn f t)(rn f x)(rn f h)(rn f u)(rn f rounds)(rn f L).
Proof. unfold receipt;cbn [rename_formula];rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticNormalHistorySyntax.history_rename;reflexivity. Qed.
Lemma receipt_sub Q p n k U t x h u rounds L f:subst_formula f (receipt Q p n k U t x h u rounds L)=
 receipt (subst_parameters f Q)(sub f p)(subst_term f n)(subst_term f k)(subst_term f U)(subst_term f t)(subst_term f x)(subst_term f h)(subst_term f u)(subst_term f rounds)(subst_term f L).
Proof. unfold receipt,row,ArithmeticTypedSourcePackets.read,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite !fact_subst,ArithmeticNormalHistorySyntax.history_subst;reflexivity. Qed.
Lemma src_sub Q j n D t T f:subst_formula f (src Q j n D t T)=src (subst_parameters f Q)(subst_term f j)(subst_term f n)(subst_term f D)(subst_term f t)(subst_term f T).
Proof. unfold src,ArithmeticFusedCompactVariableOrigin.typed,ArithmeticGuardedPlateauDescent.key,ArithmeticNormalizedProgram.query;
 cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticTypingRowDescent.result_sub,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma state_ren Q p q s f:rename_formula f (state Q p q s)=state (rename_parameters f Q)(ren f p)(ren f q)(ren f s).
Proof. unfold state;cbn [rename_formula];rewrite !ArithmeticFusedSymbolicRecursiveTyping.source_ren,!receipt_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma state_sub Q p q s f:subst_formula f (state Q p q s)=state (subst_parameters f Q)(sub f p)(sub f q)(sub f s).
Proof. unfold state;cbn [subst_formula];rewrite !src_sub,!receipt_sub,ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma state_bounded Q p q s:bounded (state Q p q s).
Proof. unfold state,src,ArithmeticFusedCompactVariableOrigin.typed,receipt,row;repeat first [apply ArithmeticTypingRowDescent.result_bounded|
 apply ArithmeticNormalHistorySyntax.history_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|
 apply fact_bounded|apply bounded_and|constructor]. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Definition run G Q p q (s:nat->term)(mp:derives G (frm p))(mq:derives G (frm q))(h:derives G (state Q p q s)):
 derives G (pair Q p q (s 0)(s 2)(s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 9)(s 10)(s 11)(s 12)(s 13)(s 14)).
Proof. apply and_intro;apply and_intro;[exact mp|field h|exact mq|field h]. Defined.
Definition pack G Q p q (s:nat->term)(fit:derives G (Le (s 15)(low Q)))
 (a:derives G (src Q (s 15)(Succ(s 0))(s 1)(s 4)(s 5)))(b:derives G (src Q (s 15)(Succ(s 0))(s 1)(s 5)(srt(s 16))))
 (ops:derives G (pair Q p q (s 0)(s 2)(s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 9)(s 10)(s 11)(s 12)(s 13)(s 14))):derives G (state Q p q s).
Proof. unfold state;repeat first [exact fit|exact a|exact b|exact (and_right _ _ _ (and_left _ _ _ ops))|exact (and_right _ _ _ (and_right _ _ _ ops))|apply and_intro]. Defined.
End ArithmeticFusedSymbolicSite.
Print Assumptions ArithmeticFusedSymbolicSite.state_bounded.
