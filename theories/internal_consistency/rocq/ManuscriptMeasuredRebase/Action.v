(** Install an original unary shift as a single offset at the same cutoff. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftBridge
 ArithmeticShiftFunctionality ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticCallArguments.
From ManuscriptCutOffset Require Actions Bank.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation rn:=rename_term.
Theorem write G e v n k t u (P:=Actions.small e v)
 (src:derives G(model(e 1)(e 2)(Succ(e 1))))(bank:derives G(conditions P))
 (table:derives G(Actions.physical e))(room:derives G(Le(Bank.images(e 1))(e 19)))
 (one:derives G(Le(Succ Zero)(e 1)))(kn:derives G(Le k n))
 (scope:derives G(fact(e 2)(Succ(e 1))Scope[n;t]))
 (shift:derives G(fact(e 6)(Succ(e 5))Shift[k;t;u])):
 derives G(CutSpine.act_term false e k(Succ Zero)t u).
Proof.
 pose(base:=ArithmeticScopeCarrier.carrier_bound G(e 1)(Bank.source(e 1))(reflexive _ _)).
 pose(sc:=ArithmeticScopeCarrier.lift_fact G(e 1)(Bank.source(e 1))(e 2)(v 0)Scope[n;t]
   (reflexive _ _)src(source_model _ _ bank)scope).
 apply(Actions.write G e v _ _ _ _ bank table room).
 eapply(Actions.choose G P n k(Succ Zero)t _ bank(transitive _ _ _ _ one base)kn sc).
 intros J f mv y _ edge;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename.
 pose proof(mv _ bank)as b;rewrite conditions_rename in b.
 pose proof(mv _ sc)as ss;rewrite fact_rename in ss.
 pose proof(mv _ shift)as sh;rewrite fact_rename in sh.
 pose(D:=rename_parameters f P).
 pose(actual:=ArithmeticOffsetShiftBridge.one_shift J(coherence D)(source_bound D)(source_table D)
   (rn f n)(rn f k)(rn f t)y(coherence_conditions _ _ b)(source_model _ _ b)(offset_capacity _ _ b)(mv _ kn)ss edge).
 pose(inc:=transitive _ _ _ _ (ArithmeticOffsetSubstitutionCarrier.raw_to_shift _ _ b)(ArithmeticOffsetSubstitutionCarrier.shift_to_target _ _ b)).
 pose(raw:=target_model _ D b).
 pose(copy:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc(raw_source_model _ D b)raw actual).
 pose(eq:=ArithmeticShiftFunctionality.shift_unique J _ _ (rn f k)(rn f t)y(rn f u)raw copy sh).
 exact(ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)eq edge).
Qed.
Print Assumptions write.
