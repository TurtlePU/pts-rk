(** Write an offset into the physical tape graph, or recover its precise
    image in the compact graph. Original and offset widths vary independently. *)
From Stdlib Require Import Lists.List.
From ManuscriptCutOffset Require Bank Mixed.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionCarrier
 ArithmeticOffsetShiftProgram ArithmeticCallArguments ArithmeticScopeCarrier ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation off:=ArithmeticOffsetSubstitutionSyntax.offset.
Local Abbreviation SB:=ArithmeticOffsetSubstitutionSetup.source_bound.
Local Abbreviation SR:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Abbreviation OB:=ArithmeticOffsetSubstitutionSetup.offset_bound.
Local Abbreviation raw B R:=(model B R(Succ B)).
Local Abbreviation sc B R n t:=(fact R(Succ B)Scope[n;t]).
Definition small (e:env) v:=Bank.instance(e 1)(e 5)(e 6)v.
Definition physical (e:env):=ArithmeticOffsetShiftProgram.model(e 19)(e 6)(Succ(e 5))(e 20)(Succ(e 19)).
Local Abbreviation ready:=ArithmeticOffsetSubstitutionSetup.conditions.
Definition includes G P (h:derives G(ready P)):derives G(Le(OB P)(ArithmeticOffsetSubstitutionSetup.target_bound P)):=
 transitive _ _ _ _(ArithmeticOffsetSubstitutionCarrier.offset_to_raw _ _ h)
 (transitive _ _ _ _(ArithmeticOffsetSubstitutionCarrier.raw_to_shift _ _ h)(ArithmeticOffsetSubstitutionCarrier.shift_to_target _ _ h)).
Theorem write G e v k d t y (bank:derives G(ready(small e v)))(table:derives G(physical e))
 (fee:derives G(Le(Bank.images(e 1))(e 19)))(edge:derives G(off(small e v) k d t y)):
 derives G(CutSpine.act_term false e k d t y).
Proof.
 pose(co:=ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ bank).
 eapply Mixed.copy;[exact(ArithmeticOffsetShiftCoherenceSetup.original_model _ _ co)|
 exact(ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ co)|exact(ArithmeticOffsetSubstitutionSetup.target_model _ _ bank)|
 exact table|exact(includes _ _ bank)|exact fee|exact edge].
Qed.
Definition choose G P n k d t Z (bank:derives G(ready P))(amount:derives G(Le d(SB P)))
 (depth:derives G(Le k n))(scope:derives G(sc(SB P)(SR P)n t))
 (use:forall J f, (forall F,derives G F->derives J(rename_formula f F))->forall y,
 derives J(Le y(rename_term f(OB P)))->
 derives J(off(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)(rename_term f k)(rename_term f d)(rename_term f t)y)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact(ArithmeticOffsetSubstitutionWitnesses.construct_one _ _ _ _ _ _ bank amount depth scope)|].
 match goal with |-derives (?B::?K) _=> exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G B)(Var 0)
  (and_left _ _ _(here K B))(and_right _ _ _(here K B))) end.
Qed.
Theorem recover G e v n k d t y (bank:derives G(ready(small e v)))(table:derives G(physical e))
 (amount:derives G(Le d(SB(small e v))))(depth:derives G(Le k n))(scope:derives G(sc(SB(small e v))(SR(small e v))n t))
 (edge:derives G(CutSpine.act_term false e k d t y)):derives G(off(small e v)k d t y).
Proof.
 pose(P:=small e v);change (derives G(off P k d t y)).
 eapply(choose G P n k d t);[exact bank|exact amount|exact depth|exact scope|].
 intros J f mv z _ eqn. rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename.
 pose(D:=ArithmeticOffsetSubstitutionSetup.rename_parameters f P).
 pose proof(mv _ bank)as b;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename in b.
 pose proof(mv _ scope)as s;rewrite fact_rename in s.
 pose proof(mv _ table)as o;unfold physical in o;rewrite ArithmeticOffsetShiftProgram.model_rename in o.
 pose proof(mv _ edge)as old;change (derives G(ArithmeticOffsetShiftProgram.fact(e 20)(Succ(e 19))k d t y)) in edge.
 change (derives J(rename_formula f(ArithmeticOffsetShiftProgram.fact(e 20)(Succ(e 19))k d t y))) in old.
 rewrite ArithmeticOffsetShiftProgram.fact_rename in old.
 pose(c:=ArithmeticOffsetSubstitutionSetup.coherence_conditions J D b).
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity| |exact eqn].
 eapply Mixed.agree;[exact(ArithmeticOffsetSubstitutionSetup.source_model J D b)|
  exact(ArithmeticOffsetShiftCoherenceSetup.original_model _ _ c)|exact(ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ c)|
  exact(ArithmeticOffsetSubstitutionSetup.target_model J D b)|exact o|exact(mv _ depth)|exact s|exact eqn|exact old].
Qed.
Print Assumptions write.
Print Assumptions recover.
