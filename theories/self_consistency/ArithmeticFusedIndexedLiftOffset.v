(** Identify the literal unit offset of a scoped input using a standard shift
    from any checker observer. EA compares the two observers in the larger one. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticFactTransport ArithmeticShiftFunctionality ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetShiftBridge ArithmeticFusedFutureGuardedWorld ArithmeticFusedCapturedOutputOffsets.
Module ArithmeticFusedIndexedLiftOffset.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module S:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation shift T b k t y:=(fact T (Succ b) Shift [k;t;y]).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation scope:=ArithmeticTypingOffsetOrigin.type_scope.
Definition compare G b T c U k t y z (mt:derives G (model b T (Succ b))) (mu:derives G (model c U (Succ c)))
 (ty:derives G (shift T b k t y)) (uz:derives G (shift U c k t z)):derives G (Eq y z).
Proof.
 eapply or_elim;[apply (ArithmeticDiscreteOrder.compare _ b c)| |].
 - eapply ArithmeticShiftFunctionality.shift_unique;[apply under;exact mu| |apply under;exact uz].
   eapply ArithmeticModelCarrier.original_fact;[apply here|apply under;exact mt|apply under;exact mu|apply under;exact ty].
 - eapply ArithmeticShiftFunctionality.shift_unique;[apply under;exact mt|apply under;exact ty|].
   eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticCallBounds.forget_successor,here|apply under;exact mu|apply under;exact mt|apply under;exact uz].
Defined.
Definition chosen G q b T n k t y z (m:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (mt:derives G (model b T (Succ b))) (small:derives G (Le k n)) (sc:derives G (scope q n t))
 (sy:derives G (shift T b k t y)) (oz:derives G (off q k one t z)):derives G (off q k one t y).
Proof.
 pose (sub:=Q.substitutions q);pose proof (ArithmeticTypingOffsetModels.substitution_conditions _ _ m) as ms.
 pose proof (ArithmeticOffsetShiftBridge.one_shift G (S.coherence sub) (S.source_bound sub) (S.source_table sub) n k t z
 (S.coherence_conditions _ _ ms) (S.source_model _ _ ms) (S.offset_capacity _ _ ms) small sc oz) as sz.
 pose proof (compare G (S.raw_source_bound sub) (S.raw_source_table sub) b T k t z y (S.raw_source_model _ _ ms) mt sz sy) as eq.
 eapply ArithmeticFactTransport.transport;[|exact oz];repeat first[split|exact eq|apply eq_reflexivity|exact tt].
Defined.
Definition unit G (P:W.parameters) b T n D I k X t y (m:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P)))
 (mt:derives G (model b T (Succ b))) (small:derives G (Le k n)) (sc:derives G (scope (W.core P) n t))
 (edge:derives G (W.world P one I n D k X)) (sy:derives G (shift T b k t y)):derives G (off (W.core P) k one t y).
Proof.
 pose proof (renaming _ _ Datatypes.S m) as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof (renaming _ _ Datatypes.S mt) as tt0;rewrite model_rename in tt0.
 pose proof (renaming _ _ Datatypes.S small) as cut.
 pose proof (renaming _ _ Datatypes.S sc) as cc;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in cc.
 pose proof (renaming _ _ Datatypes.S sy) as yy;rewrite fact_rename in yy;cbn [map] in yy.
 eapply ex_elim;[exact (ArithmeticFusedCapturedOutputOffsets.at_world G P n D one I k X t m edge sc)|].
 unfold shift_formula;rewrite ArithmeticTypingOffsetOrigin.offset_rename.
 eapply (chosen _ (Q.rename_parameters Datatypes.S (W.core P)) (shift_term b) (shift_term T) (shift_term n) (shift_term k)
  (shift_term t) (shift_term y) (Var 0));[apply under;exact mm|apply under;exact tt0|apply under;exact cut|apply under;exact cc|
 apply under;exact yy|eapply and_right;apply here].
Defined.
End ArithmeticFusedIndexedLiftOffset.
Print Assumptions ArithmeticFusedIndexedLiftOffset.unit.
