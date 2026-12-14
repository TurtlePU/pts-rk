(** Shift a captured row through the actual next typed prefix, then rebase
    its support at that prefix with the literal remaining future range.
    One uniform collection of finite guards serves every row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors ArithmeticScopePolynomialRecovery
 ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetReamount ArithmeticFusedFutureAnchor ArithmeticFusedFutureTyping
 ArithmeticFusedFutureSupportedValue ArithmeticPrefixTypingSupport ArithmeticFusedClosureSupportRebase.
Module ArithmeticFusedClosurePrefixShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation raw:=ArithmeticOffsetSubstitutionSetup.source_bound.
Local Abbreviation sub:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation out:=ArithmeticTypingOffsetParameters.out_bound.
Local Abbreviation reamount:=ArithmeticTypingOffsetReamount.at_amount.
Definition frame Q J b n D A h c s I:=And (ArithmeticFusedFutureAnchor.start Q n D one (ext D A) h c)
 (And (ArithmeticFusedFutureTyping.interpretation Q J)
 (And (Le (ArithmeticScopePolynomialRecovery.capacity s) (raw (sub Q)))
 (And (Le (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Scope [Add n one;b]) s)
 (And (Le (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Lookup [ext D A;n;b]) (out Q))
 (And (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.out_original Q) (Succ (out Q)) ArithmeticCheckerProgram.Code [A])
 (And (Le b (ArithmeticTypingOffsetParameters.src_bound Q)) (And (Le (Succ n) b)
 (ArithmeticTypingOffsetSetup.conditions (reamount Q h I))))))))).
Lemma frame_ren Q J b n D A h c s I f:rename_formula f (frame Q J b n D A h c s I)=frame
 (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_parameters f J)
 (rename_term f b) (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f h) (rename_term f c) (rename_term f s) (rename_term f I).
Proof. unfold frame;cbn [rename_formula];rewrite ArithmeticFusedFutureAnchor.start_ren,ArithmeticFusedFutureTyping.interpretation_ren,
 ArithmeticScopePolynomialRecovery.capacity_rename,!ArithmeticCallSyntax.invoke_rename,ArithmeticCheckerFacts.fact_rename,
 ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticTypingOffsetReamount.at_amount_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Definition row G Q J b n D A h c s I u V z W
 (OB:normal_bound J=ArithmeticTypingOffsetParameters.out_aux_bound Q)
 (OT:normal_table J=ArithmeticTypingOffsetParameters.out_aux Q)
 (FR:derives G (frame Q J b n D A h c s I))
 (OLD:derives G (ArithmeticPrefixTypingSupport.support Q b n D Zero n D u V))
 (SU:derives G (ArithmeticTypingOffsetOrigin.shifted Q Zero u z))
 (SV:derives G (ArithmeticTypingOffsetOrigin.shifted Q Zero V W))
 (BZ:derives G (Le z b)) (BW:derives G (Le W b)):
 derives G (ArithmeticPrefixTypingSupport.support (reamount Q h I) b (Succ n) (ext D A) Zero (Succ n) (ext D A) z W).
Proof.
 pose proof (and_left _ _ _ FR) as AN.
 pose proof (and_left _ _ _ AN) as MQ.
 assert (HD:derives G (Le one (raw (sub Q)))).
 { eapply transitive;[|exact (ArithmeticTypingOffsetModels.amount_input_bound G Q MQ)].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field AN]. }
 assert (HL:derives G (Le (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Lookup [ext D A;n;W]) (out Q))).
 { eapply transitive;[|field FR];unfold ArithmeticCheckerProgram.invoke.
   repeat first [exact BW|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 pose proof (ArithmeticPrefixTypingSupport.advance G Q b b n D Zero n D u V A z W MQ HD OLD ltac:(field FR) SU SV HL BZ ltac:(field FR)) as ADV.
 assert (EQ:derives G (Eq (Succ n) (Add n one))).
 { apply symmetry;eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor;apply arithmetic,addition_zero]. }
 eapply (ArithmeticFusedClosureSupportRebase.row_at G Q J b n D one (ext D A) (Succ n) h c s z W I OB OT).
 - unfold ArithmeticFusedFutureSupportedValue.start;apply and_intro;[exact AN|apply and_intro;[field FR|apply and_intro;[field FR|apply and_intro]]].
   all: (eapply transitive;[|field FR];unfold ArithmeticCheckerProgram.invoke;
   repeat first [exact BZ|exact BW|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]).
 - exact EQ.
 - exact ADV.
 - field FR.
 - exact (transitive G z b (ArithmeticTypingOffsetParameters.src_bound Q) BZ ltac:(field FR)).
 - exact (transitive G W b (ArithmeticTypingOffsetParameters.src_bound Q) BW ltac:(field FR)).
Defined.
End ArithmeticFusedClosurePrefixShift.
Print Assumptions ArithmeticFusedClosurePrefixShift.row.
