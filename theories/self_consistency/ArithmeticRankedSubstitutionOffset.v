(** Identify the actual lifted argument hidden in a raw binder substitution
    with the next offset of the one fixed original argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOriginalModelExistence ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticShiftFunctionality ArithmeticSourceModelWitnesses ArithmeticOffsetShiftProgram ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftTotality ArithmeticOffsetSubstitutionSetup.
Module ArithmeticRankedSubstitutionOffset.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Definition agree G B R W T j x u v (M:derives G (model B R (Succ B))) (N:derives G (model W T (Succ W)))
 (H:derives G (fact R (Succ B) Shift [j;x;u])) (F:derives G (fact T (Succ W) Shift [j;x;v])):derives G (Eq u v).
Proof.
 set (s:=Add B W);eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G s (Succ s))|].
 match goal with |-derives (?D::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D);pose proof (and_right _ _ _ (here K D)) as big end.
 pose proof (m _ M) as a;rewrite model_rename in a;pose proof (m _ N) as b;rewrite model_rename in b;pose proof (m _ H) as h;rewrite fact_rename in h;pose proof (m _ F) as f;rewrite fact_rename in f.
 eapply ArithmeticShiftFunctionality.shift_unique;[exact big|eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticAdditionCancellation.extend_right|exact a|exact big|exact h]|eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticDigitBounds.extend_left|exact b|exact big|exact f]].
Qed.
Theorem common G Q B A W R n a j x y (old:derives G (ArithmeticOffsetShiftCoherenceSetup.conditions Q)) (MS:derives G (model B A (Succ B)))
 (budget:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (ArithmeticOffsetShiftCoherenceSetup.offset_bound Q))) (M:derives G (model W R (Succ W)))
 (J:derives G (Le (Succ j) B)) (C:derives G (fact A (Succ B) Scope [n;a])) (O:derives G (ArithmeticOffsetShiftCoherenceSetup.renamed Q Zero j a x)) (S0:derives G (fact R (Succ W) Shift [Zero;x;y])):derives G (ArithmeticOffsetShiftCoherenceSetup.renamed Q Zero (Succ j) a y).
Proof.
 eapply ex_elim;[eapply (ArithmeticOffsetShiftTotality.shift_total G B A (ArithmeticOffsetShiftCoherenceSetup.offset_bound Q) _ _ (Succ j) n Zero a);[exact MS|exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ old)|exact (ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ old)|exact budget|exact J|apply zero|exact C]|].
 match goal with |-derives (?D::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D);pose proof (and_right _ _ _ (and_right _ _ _ (here K D))) as new end.
 unfold shift_formula;rewrite ArithmeticOffsetShiftCoherenceSetup.renamed_rename.
 pose proof (m _ old) as ff;rewrite ArithmeticOffsetShiftCoherenceSetup.conditions_rename in ff;pose proof (m _ O) as original;rewrite ArithmeticOffsetShiftCoherenceSetup.renamed_rename in original.
 pose proof (ArithmeticOffsetShiftCoherence.adjacent _ (ArithmeticOffsetShiftCoherenceSetup.rename_parameters Datatypes.S Q) Zero (shift_term j) (shift_term a) (shift_term x) (Var 0) ff original new) as same.
 pose proof (m _ M) as mm;rewrite model_rename in mm;pose proof (m _ S0) as sy;rewrite fact_rename in sy.
 eapply ArithmeticFactTransport.transport;[|exact new];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]]].
 eapply agree;[exact (ArithmeticOffsetShiftCoherenceSetup.completion_model _ _ ff)|exact mm|exact same|exact sy].
Qed.
Theorem step G P W R n a j x y (F:derives G (conditions P)) (M:derives G (model W R (Succ W)))
 (J:derives G (Le (Succ j) (source_bound P))) (C:derives G (fact (source_table P) (Succ(source_bound P)) Scope [n;a]))
 (O:derives G (ArithmeticOffsetShiftCoherenceSetup.renamed (coherence P) Zero j a x))
 (S0:derives G (fact R (Succ W) Shift [Zero;x;y])):
 derives G (ArithmeticOffsetShiftCoherenceSetup.renamed (coherence P) Zero (Succ j) a y).
Proof. exact (common G (coherence P) (source_bound P) (source_table P) W R n a j x y (coherence_conditions _ P F) (source_model G P F) (offset_capacity _ P F) M J C O S0). Qed.
End ArithmeticRankedSubstitutionOffset.
Print Assumptions ArithmeticRankedSubstitutionOffset.step.
