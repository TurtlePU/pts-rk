(** Numerical room for the original source rows and their finite-table
    installation. All witness bounds come from the specified typing and
    rank observers, including both original readback lengths. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticAuxiliaryTypingConstructors ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticNormalizedProgram
 ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticRankStampChildren ArithmeticSelectedStampWitness ArithmeticBinaryConstructors
 ArithmeticOriginalApplicationOccurrences ArithmeticApplicationGradeDecoration ArithmeticNormalizedApplicationOrigin ArithmeticRankedLookupInterfaces
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTable ArithmeticSourceModelWitnesses
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedSpineRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation model:=ArithmeticFusedSelectedSpineTable.model. Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation readN:=ArithmeticTypedSourcePackets.read. Local Abbreviation used:=ArithmeticRankStampNodes.used.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].
Definition cells f x T (o:fs) j:=match j with 0=>f|1=>x|2=>T|S(S(S i))=>o i end.
Definition field_types G X n D f x T o (H:derives G (orig X n D f x T o)):
 forall j,j<17->derives G (Le (cells f x T o j)(width X)).
Proof.
 pose (Y:=obs X);pose (tt:=and_left _ _ _ H);pose (ex:=and_left _ _ _ (and_right _ _ _ H));pose (marked:=and_right _ _ _ (and_right _ _ _ H)).
 pose (lr:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ marked)))))).
 pose (rr:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ marked)))))).
 assert (fn:derives G (typed Y n D f (pi(o 0)(o 1)))) by field tt.
 assert (arg:derives G (typed Y n D x (o 0))) by field tt.
 assert (type0:derives G (typed Y n D (app f x) T)) by field tt.
 assert (body:derives G (typed Y (Succ n)(binary GExtend D(o 0))(o 1)(unary TSort(o 4)))) by field ex.
 assert (first:derives G (readN Y n x (o 8) x)) by field ex.
 assert (second:derives G (readN Y n (o 6)(o 7)T)) by field ex.
 intros j b;destruct j as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]]]]];try lia;cbn [cells].
 all: first [exact (used G Y _ _ _ _ _ _ 4 lr)|exact (used G Y _ _ _ _ _ _ 3 lr)|exact (used G Y _ _ _ _ _ _ 5 lr)|
             exact (used G Y _ _ _ _ _ _ 3 rr)|exact (used G Y _ _ _ _ _ _ 5 rr)|apply ArithmeticRankStampNodes.capacity].
 all: first [eapply (ArithmeticRankStampChildren.num_width G Y (o 2)(o 3) 0);field ex|
             eapply (ArithmeticRankStampChildren.num_width G Y (o 2)(o 3) 1);field ex|
             eapply (ArithmeticRankStampChildren.num_width G Y (o 4)(o 5) 0);field ex|
             eapply (ArithmeticRankStampChildren.num_width G Y (o 4)(o 5) 1);field ex|apply ArithmeticRankStampNodes.width_le].
 all: first [exact (ArithmeticRankStampNodes.visible G Y _ _ _ _ 2 fn)|exact (ArithmeticRankStampNodes.visible G Y _ _ _ _ 2 arg)|
             exact (ArithmeticRankStampNodes.visible G Y _ _ _ _ 3 type0)|exact (ArithmeticRankStampNodes.visible G Y _ _ _ _ 3 arg)|
             exact (ArithmeticRankStampNodes.visible G Y _ _ _ _ 2 body)|
             exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.ReadN _ 1 second)|
             exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.ReadN _ 2 second)|
             exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.ReadN _ 2 first)].
Defined.
Definition key_room G X t T l (A:derives G (Le t(width X)))(B:derives G (Le T(width X)))(C:derives G (Le l(width X))):
 derives G (Le (key t T l)(size X)).
Proof. repeat first [exact A|exact B|exact C|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Defined.
Definition entry_room G X n D f x T o (H:derives G (orig X n D f x T o)):derives G (Le (key (app f x)T(label o))(size X)).
Proof.
 pose (body:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))).
 pose (rank0:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ body))).
 apply key_room;[exact (used G (obs X) _ _ _ _ _ _ 2 rank0)|exact (field_types _ _ _ _ _ _ _ _ H 2 ltac:(lia))|exact (used G (obs X) _ _ _ _ _ _ 3 rank0)].
Defined.
Definition install G X n D Z f x T o (M:derives G (model X n D Z))(H:derives G (orig X n D f x T o))
 (L:derives G (Or (Not(app_head f))(row X Z f (pi(o 0)(o 1))(o 10))))
 (R:derives G (Or (Not(app_head x))(row X Z x (o 0)(o 12)))):derives G (row X Z (app f x)T(label o)).
Proof.
 pose (bounds:=entry_room _ _ _ _ _ _ _ _ H);apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone;exact bounds|].
 eapply (ArithmeticFusedSelectedSpineTable.install G X n D Z _ (cells f x T o) M bounds (field_types _ _ _ _ _ _ _ _ H)).
 apply and_intro;apply and_intro;[apply eq_reflexivity|exact H|exact L|exact R].
Defined.
End ArithmeticFusedSelectedSpineRows.
Print Assumptions ArithmeticFusedSelectedSpineRows.install.
