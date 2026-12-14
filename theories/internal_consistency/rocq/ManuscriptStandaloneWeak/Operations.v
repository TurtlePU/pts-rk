From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticModelCarrier ArithmeticScopeCarrier ArithmeticExistingRawSubstitution
 ArithmeticRawSubstitutionModelSyntax ArithmeticShiftCancellation ArithmeticCallArguments ArithmeticOffsetSubstitutionSetup.
From ManuscriptCutOffset Require Actions.
From ManuscriptFundedLookup Require Offsets.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Theorem cancel G W R Q S n u C AC
 (src:derives G(model W R(Succ W)))(dst:derives G(model Q S(Succ Q)))
 (room:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target W)Q))
 (arg:derives G(row W R Scope[n;u]))(body:derives G(row W R Scope[Succ n;AC]))
 (shift:derives G(row W R Shift[Zero;C;AC])):
 derives G(row Q S Substitute[Zero;u;AC;C]).
Proof.
 eapply ex_elim;[exact(ArithmeticExistingRawSubstitution.construct G W R Q S n Zero u AC src dst room arg body(zero _ _))|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
   pose(cut:=and_right _ _ _(here J A)) end.
 pose proof(m _ src)as s;rewrite model_rename in s.
 pose proof(m _ dst)as r;rewrite model_rename in r.
 pose proof(m _ shift)as sh;rewrite fact_rename in sh;cbn [map rename_term]in sh.
 pose(eq:=ArithmeticShiftCancellation.cross_model _ _ _ _ _ _ _ _ _ _ s r sh cut).
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact eq|exact cut].
Qed.

Theorem offset G e v n s t (P:=Actions.small e v)
 (src:derives G(model(e 1)(e 2)(Succ(e 1))))(bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))
 (table:derives G(Actions.physical e))(room:derives G(Le(Bank.images(e 1))(e 19)))
 (one:derives G(Le(Succ Zero)(e 1)))(scope:derives G(row(e 1)(e 2)Scope[n;s]))
 (shift:derives G(row(e 5)(e 6)Shift[Zero;s;t])):
 derives G(CutSpine.act_term false e Zero(Succ Zero)s t).
Proof.
 pose(base:=ArithmeticScopeCarrier.carrier_bound G(e 1)(Bank.source(e 1))(reflexive _ _)).
 pose(sc:=ArithmeticScopeCarrier.lift_fact G(e 1)(Bank.source(e 1))(e 2)(v 0)Scope[n;s]
   (reflexive _ _)src(ArithmeticOffsetSubstitutionSetup.source_model _ _ bank)scope).
 exact(Actions.write G e v Zero(Succ Zero)s t bank table room
   (Offsets.next G P n s Zero s t bank(transitive _ _ _ _ one base)sc(Offsets.start G P n s bank sc)shift)).
Qed.
Print Assumptions cancel.
Print Assumptions offset.
