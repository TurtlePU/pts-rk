From Stdlib Require Import List Lia.
From ObserverExpansion Require Import WalkBodySpec.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup.
From PTSrk.SelfConsistency Require Import ArithmeticConstructorInversion ArithmeticHornCases ArithmeticClauseArguments
 ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableValues ArithmeticSubstitutionVariableGuards ArithmeticOperationLeaves
 ArithmeticFactTransport ArithmeticDiscreteOrder ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning
 ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticCallCongruence ArithmeticSuccessorDeductions.
From PTSrk.FiniteObservations Require Import ObservationCases ObservationProgram VariableCut.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableGuards.ArithmeticSubstitutionVariableGuards.
Local Abbreviation rn:=rename_term.
Local Abbreviation var:=(unary TVar).
Local Abbreviation cv:=(atom CVar).
Lemma predecessor G W R k u c i y Z (M:derives G(model W R(Succ W)))(N:derives G(fact R(Succ W)Natural[c;Succ i]))
 (K:derives G(Le k i))(C:derives G(fact R(Succ W) Substitute[k;u;var c;y]))
 (go:forall J f j,extension G J f->derives J(Eq(rn f y)(var j))->derives J(fact(rn f R)(Succ(rn f W))Natural[j;rn f i])->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ArithmeticHornCases.run;[|exact(ArithmeticConstructorInversion.substitution_invert G TVar W R (Succ W) k u c y M C)].
 change(ArithmeticHornCases.branches [subst_below;subst_selected;subst_above] G W R(Succ W)(invoke Substitute[k;u;var c;y]) Z).
 cbn [ArithmeticHornCases.branches];repeat split;unfold ArithmeticHornCases.branch.
 all:match goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n _ _) _=>pose(mv:=enter G n W mat);
 pose(p:=here (ArithmeticBoundedQuantifierBlocks.context n W G)mat);pose proof(mv _ M) as m;rewrite model_rename in m;
 pose proof(mv _ N) as num;rewrite fact_rename in num;cbn [map rename_term] in num end.
 all:match goal with |-derives (?mat::?ctx) _=>lazymatch mat with ArithmeticGroundHornSyntax.matrix ?r _ _ _=>
 let mode:=lazymatch r with subst_below=>constr:(Below)|subst_selected=>constr:(Selected)|subst_above=>constr:(Above) end in
 pose(agree:=input_agreement (mat::ctx) mode W R k u c (Succ i) y m num p);
 try solve[apply false_elim;eapply(side_conflict _ Above mode);[discriminate|apply ArithmeticSuccessorDeductions.successor_monotone;exact(mv _ K)|exact(clause_side _ mode _ _ _ _ _ _ _ agree p)]] end end.
 eapply(go _ _ (Var 3));[exact mv|apply symmetry;exact(output_equation _ Above _ _ _ _ _ _ p)|].
 pose(n:=ArithmeticClauseArguments.premise _ subst_above R(Succ W)(invoke Substitute[k;u;var c;y])2 Natural[Var 3;Var 4] ltac:(cbn;lia) eq_refl p).
 eapply(ArithmeticFactTransport.transport _ _ _ _ [Var 3;Var 4]);[|exact n];split;[apply eq_reflexivity|split;[|exact tt]].
 eapply imp_elim;[apply arithmetic,successor_injective|exact(and_right _ _ _ (and_right _ _ _ agree))].
Qed.
Lemma var_proof G W R V H a E j q d (m:derives G(ObservationProgram.model V R (Succ W)H))(O:derives G(old(Tables W R V H Zero Zero Zero) Tree[a;E;var j;q;d])):
 derives G(Eq cv d).
Proof. eapply ObservationProgram.inversion;[exact m|exact O|];cbn[ObservationProgram.heads ArithmeticRelativeHornCases.branches];repeat split;unfold ArithmeticRelativeHornCases.branch.
 all:first[read_field 4|apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|read_field 2];discriminate].
Qed.
Lemma sort_copy G z k c u y E F q d (M:derives G(setup z))(C:derives G(rawf(P z) Substitute[k;u;unary TSort c;y]))
 (O:derives G(old(P z) Tree[z 9;E;y;q;d]))(pay:derives G(Le(invoke Tree[z 9;F;unary TSort c;q;d])(z 6))):
 derives G(new(P z) Tree[z 9;F;unary TSort c;q;d]).
Proof. pose(m:=and_left _ _ _ M);pose(eq:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ ltac:(component m) C).
 pose(obs:=change_subject _ _ _ _ _ _ _ _ _ eq O).
 pose(label:=ObservationProgram.sort_inversion _ _ _ _ _ _ _ _ _ _ ltac:(component m) obs).
 assert(fixed:derives G(And(Eq(atom NZero)q)(Eq(atom CSort)d))).
 { eapply ObservationProgram.inversion;[component m|exact obs|];cbn[ObservationProgram.heads ArithmeticRelativeHornCases.branches];repeat split;unfold ArithmeticRelativeHornCases.branch.
 all:first[apply and_intro;[read_field 3|read_field 4]|apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|read_field 2];discriminate]. }
 assert(fs:ArithmeticFactTransport.fields G [z 9;F;unary TSort(z 9);atom NZero;atom CSort][z 9;F;unary TSort c;q;d]).
 { repeat split;first[exact tt|apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact label]|exact(and_left _ _ _ fixed)|exact(and_right _ _ _ fixed)]. }
 eapply ArithmeticFactTransport.transport;[exact fs|];eapply ObservationProgram.sort_observed;[component m|eapply left_equality;[apply symmetry;exact(ArithmeticFactTransport.call_equal _ _ _ _ fs)|exact pay]].
Qed.
Lemma variable G z c i E F q y d e (M:derives G(setup z))(N:derives G(rawf(P z) Natural[c;i]))
 (O:derives G(old(P z) Tree[z 9;E;y;q;d]))(fit:derives G(fits(P z)E F))(look:derives G(guarded(P z)F i q))
 (eq:derives G(Eq cv e))(pay:derives G(Le(invoke Tree[z 9;F;var c;q;e])(z 6))):derives G(new(P z) Tree[z 9;F;var c;q;e]).
Proof. pose(m:=and_left _ _ _ M);assert(fs:ArithmeticFactTransport.fields G [z 9;F;var c;q;cv][z 9;F;var c;q;e]) by
 (repeat split;first[exact tt|apply eq_reflexivity|exact eq]).
 eapply ArithmeticFactTransport.transport;[exact fs|];eapply write_variable;[component m|exact N| |eapply left_equality;[apply symmetry;exact(ArithmeticFactTransport.call_equal _ _ _ _ fs)|exact pay]].
 eapply imp_elim;[exact look|apply(price _ (P z));[exact m|cbn;lia|]].
 repeat split;first[exact tt|exact(destination _ (P z) _ _ (old_field _ (P z) _ _ 1 O) fit)|
 apply field;eapply transitive;[first[exact(raw_field _ (P z) _ _ 1 N)|exact(old_field _ (P z) _ _ 3 O)]|component m]].
Qed.
