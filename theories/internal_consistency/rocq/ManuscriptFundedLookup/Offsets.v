(** Compare one actual zero-shift with the next offset of a fixed root term. *)
From Stdlib Require Import List.
From ManuscriptCutOffset Require Actions.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftCoherence
 ArithmeticOffsetShiftZero ArithmeticShiftFunctionality ArithmeticModelCarrier ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ready:=ArithmeticOffsetSubstitutionSetup.conditions.
Local Abbreviation off:=ArithmeticOffsetSubstitutionSyntax.offset.
Local Abbreviation row W R:= (fact R(Succ W)).
Local Abbreviation rn:=rename_term.
Import ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Lemma start G P n t (bank:derives G(ready P))(sc:derives G(row(source_bound P)(source_table P)Scope[n;t])):
 derives G(off P Zero Zero t t).
Proof.
 eapply(Actions.choose G P n Zero Zero t _ bank (zero _ _)(zero _ _) sc).
 intros J f mv y _ edge;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename.
 pose proof(mv _ bank)as b;rewrite conditions_rename in b.
 pose(eq:=ArithmeticOffsetShiftZero.zero_identity J _ Zero _ y(coherence_conditions _ _ b)edge).
 exact(ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)eq edge).
Qed.
Theorem next G P n t i u v (bank:derives G(ready P))(cap:derives G(Le(Succ i)(source_bound P)))
 (sc:derives G(row(source_bound P)(source_table P)Scope[n;t])) (old:derives G(off P Zero i t u))
 (sh:derives G(row(target_bound P)(target_table P) Shift[Zero;u;v])):derives G(off P Zero(Succ i)t v).
Proof.
 eapply(Actions.choose G P n Zero(Succ i)t _ bank cap (zero _ _) sc).
 intros J f mv y _ edge;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename.
 pose proof(mv _ bank)as b;rewrite conditions_rename in b.
 pose proof(mv _ old)as pre;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename in pre.
 pose proof(mv _ sh)as actual;rewrite fact_rename in actual.
 pose(D:=rename_parameters f P).
 pose(adj:=ArithmeticOffsetShiftCoherence.adjacent J (coherence D) Zero(rn f i)(rn f t)(rn f u)y(coherence_conditions _ _ b)pre edge).
 pose(inc:=transitive _ _ _ _ (ArithmeticOffsetSubstitutionCarrier.raw_to_shift _ _ b)
   (ArithmeticOffsetSubstitutionCarrier.shift_to_target _ _ b)).
 pose(raw:=target_model _ D b).
 pose(copy:=ArithmeticModelCarrier.original_fact _ _ _ _ _ Shift _ inc(raw_source_model _ D b)raw adj).
 pose(eq:=ArithmeticShiftFunctionality.shift_unique J _ _ Zero(rn f u)y(rn f v)raw copy actual).
 exact(ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)eq edge).
Qed.
Print Assumptions next.
