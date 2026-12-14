(** Simultaneously weaken the input declaration and lift its environment.
    Compare the transported row to the actual compact child row in a single
    larger worker, then retain the standard shift of their named outputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticHereditaryProgram ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionality
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionLift
 ArithmeticWorkerTransportSyntax ArithmeticIteratedEnvironmentSyntax ArithmeticTypedEnvironmentLift ArithmeticEnvironmentMapSeed
 ArithmeticFusedIndexedLiftMap ArithmeticLiftedEnvironmentSyntax ArithmeticBinaryConstructors.
Module ArithmeticFusedIndexedLiftReplacement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module T:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module U:=ArithmeticWorkerConstructionOperations.ArithmeticWorkerConstructionOperations.
Module F:=ArithmeticHereditaryFunctionSetup.ArithmeticHereditaryFunctionSetup.
Module P:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Local Abbreviation K:=C.source. Local Abbreviation tr:=C.transport. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation envshift W E Y:=(fact (worker_table (K W)) (Succ (worker_bound (K W))) (P.slot P.EnvShift) [E;Y]).
Local Abbreviation raw W k A B:=(T.shifted (tr W) k A B).
Local Abbreviation high W:=(F.HereditaryFunctionParameters (T.completion_bound (tr W)) (C.destination_bound W)
 (T.completion_table (tr W)) (C.destination_table W)).
Definition high_model G W (m:derives G (C.conditions W)):derives G (F.conditions (high W)).
Proof. apply and_intro;[exact (T.completion_model _ _ (C.transport_conditions _ _ m))|exact (C.destination_model _ _ m)]. Defined.
Definition named G W r n k Z a V B (m:derives G (C.conditions W))
 (old:derives G (ArithmeticWorkerConstructionSyntax.replace_witness W r n k Z a V))
 (actual:derives G (replaced (K W) r n Z a B)):derives G (raw W k V B).
Proof.
 pose proof (renaming _ _ Datatypes.S (high_model _ _ m)) as mm;rewrite F.conditions_rename in mm.
 pose proof (U.export_destination G W P.Replace [r;n;Z;a;B] m (U.export_source G W P.Replace [r;n;Z;a;B] m actual)) as high_row.
 pose proof (renaming _ _ Datatypes.S high_row) as rr;rewrite fact_rename in rr;cbn [map] in rr.
 eapply ex_elim;[exact old|]. unfold shift_formula;rewrite T.shifted_rename.
 match goal with |-derives (?a0::?base) _=>pose proof (and_right _ _ _ (here base a0)) as pair end.
 pose proof (and_left _ _ _ pair) as row;pose proof (and_right _ _ _ pair) as shifted.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique _ (F.rename_parameters Datatypes.S (high W))
  (shift_term r) (shift_term n) (shift_term Z) (shift_term a) (Var 0) (shift_term B) (under _ _ _ mm) row (under _ _ _ rr)) as eq.
 eapply ArithmeticFactTransport.transport;[|exact shifted];repeat first[split|exact eq|apply eq_reflexivity|exact tt].
Defined.
Definition at_root G W r n E Y X t s V B k (m:derives G (C.conditions W))
 (normal:derives G (nf (K W) n E)) (h:derives G (ArithmeticTypedEnvironmentLift.point W n k E X))
 (known:derives G (envshift W E Y)) (old:derives G (replaced (K W) r n E t V))
 (weakened:derives G (raw W Zero t s)) (actual:derives G (replaced (K W) r (Succ n) (lift Y) s B)):
 derives G (raw W Zero V B).
Proof.
 pose proof (and_left _ _ _ h) as ex0;pose proof (and_left _ _ _ (and_right _ _ _ h)) as root.
 pose proof (T.map_conditions _ _ (C.transport_conditions _ _ m)) as maps.
 pose proof (ArithmeticFusedIndexedLiftMap.compact G (T.base (tr W)) E Y X maps
 (U.export_source G W P.EnvShift [E;Y] m known)
 (ArithmeticEnvironmentMapSeed.from_shift G (T.base (tr W)) E X maps (U.export_lift G W P.EnvShift [E;X] m ex0))) as ey.
 assert (actualX:derives G (replaced (K W) r (Succ n) (lift X) s B)).
 { eapply ArithmeticFactTransport.transport;[|exact actual];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;
   [apply ArithmeticBinaryConstructors.binary_equal;[exact ey|apply eq_reflexivity]|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]. }
 eapply (named _ W r (Succ n) Zero (lift X) s V B m);[|exact actualX].
 eapply (ArithmeticWorkerConstructionLift.with_shift G W r n E t V X s);
 [exact m|exact old|exact normal|exact ex0|exact root| |exact weakened].
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [r;Succ n;lift Y;s;B] 3 actual)|
 exact (U.source_worker_cover _ _ m)].
Defined.
Definition fusion G W r n k E Y t s V B (m:derives G (C.conditions W))
 (scope:derives G (scoped (K W) n k E)) (normal:derives G (nf (K W) n E))
 (known:derives G (envshift W E Y)) (old:derives G (replaced (K W) r n E t V))
 (weakened:derives G (raw W Zero t s)) (actual:derives G (replaced (K W) r (Succ n) (lift Y) s B)):
 derives G (raw W Zero V B).
Proof.
 pose proof (renaming _ _ Datatypes.S m) as mm;rewrite C.conditions_rename in mm.
 pose proof (renaming _ _ Datatypes.S normal) as nn;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in nn.
 pose proof (renaming _ _ Datatypes.S known) as yy;rewrite fact_rename in yy;cbn [map] in yy.
 pose proof (renaming _ _ Datatypes.S old) as oo;rewrite replaced_rename in oo.
 pose proof (renaming _ _ Datatypes.S weakened) as ss;rewrite T.shifted_rename in ss.
 pose proof (renaming _ _ Datatypes.S actual) as rr;rewrite replaced_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in rr.
 eapply ex_elim;[exact (ArithmeticTypedEnvironmentLift.construct G W n k E m scope)|].
 unfold shift_formula;rewrite T.shifted_rename.
 eapply (at_root _ (C.rename_parameters Datatypes.S W) (shift_term r) (shift_term n) (shift_term E) (shift_term Y) (Var 0)
  (shift_term t) (shift_term s) (shift_term V) (shift_term B) (shift_term k));
 [apply under;exact mm|apply under;exact nn|eapply and_right;apply here|apply under;exact yy|apply under;exact oo|
 apply under;exact ss|apply under;exact rr].
Defined.
End ArithmeticFusedIndexedLiftReplacement.
Print Assumptions ArithmeticFusedIndexedLiftReplacement.fusion.
