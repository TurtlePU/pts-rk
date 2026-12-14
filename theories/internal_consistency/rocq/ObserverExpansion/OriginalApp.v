(** Recover the actual contractum and its two observer premises at a duplicated
    parameter. All fields come from the original Substitute and Tree rows. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export Redex Domain.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerFacts ArithmeticSubstitutionVariableValues ArithmeticSubstitutionNodeView
 ArithmeticBinaryConstructors ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction
 ArithmeticFactTransport ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallCongruence ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Local Abbreviation row V H:=(fact H(Succ V)).
Local Abbreviation app:=(binary TApp).
Local Abbreviation var:=(unary TVar).
Lemma contractum G W R j u y (raw:derives G(ArithmeticCheckerFacts.model W R(Succ W)))
 (idx:derives G(row W R Natural[j;Zero])) (cut:derives G(row W R Substitute[Zero;u;app(var j)(var j);y])):
 derives G(Eq y(app u u)).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticSubstitutionNodeView.node_view G AppNode W R Zero u (var j)(var j)y raw cut)].
 unfold raise;cbn [rename_formula];rewrite binary_rename.
 match goal with |-derives (?H::?C) _=>pose (mv:=under_block 3 G W H);pose (p:=here C H) end.
 pose proof(mv _ raw) as md;rewrite ArithmeticCheckerFacts.model_rename in md.
 pose proof(mv _ idx) as num;rewrite fact_rename in num;cbn[map rename_term]in num.
 pose(e:=and_left _ _ _ p). pose(link:=and_left _ _ _ (and_right _ _ _ p)).
 pose(l:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ p))).
 pose(r:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ p))).
 pose proof(ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ md num l) as el.
 pose proof(ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ md num r) as er.
 eapply ArithmeticEquality.transitivity;[exact e|];apply binary_equal;[exact el|eapply ArithmeticEquality.transitivity;[exact er|apply symmetry;exact link]].
Qed.
Lemma application_parts G V R m H a E f u q d Z
 (md:derives G(ObservationProgram.model V R m H))(o:derives G(observes V H a E(app f u)q d))
 (use:forall J h xs df ds,extends G J h->derives J(row(rn h V)(rn h H) Context[xs])->
 derives J(observes(rn h V)(rn h H)(rn h a)(rn h E)(rn h f)(pair_term xs(rn h q))df)->
 derives J(row(rn h V)(rn h H) Children[rn h a;rn h E;rn h u;xs;ds])->derives J(rename_formula h Z)):
 derives G Z.
Proof.
 eapply ObservationProgram.inversion;[exact md|exact o|]. cbn [heads branches];repeat split;unfold branch.
 all:try solve [apply false_elim;eapply ArithmeticTreeDeductions.ArithmeticTreeDeductions.unary_distinct;[|ObservationCases.read_field 2];discriminate].
 apply (use _ _ (Var 5)(Var 6)(Var 7)(under_block 8 G V _)).
 - eapply (recursive_premise _ app_rule R m H (Succ V)(invoke Tree[a;E;app f u;q;d]) 0 Context[Var 5]);[cbn;lia|reflexivity|apply here].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;pair_term(Var 5)(Var 4);Var 6]).
   + split;[ObservationCases.read_field 0|split;[ObservationCases.read_field 1|split;[eapply binary_first;ObservationCases.read_field 2|split;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|ObservationCases.read_field 3]|split;[apply eq_reflexivity|exact tt]]]]].
   + eapply (recursive_premise _ app_rule R m H (Succ V)(invoke Tree[a;E;app f u;q;d]) 1 Tree[Var 0;Var 1;Var 2;pair_term(Var 5)(Var 4);Var 6]);[cbn;lia|reflexivity|apply here].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 3;Var 5;Var 7]).
   + split;[ObservationCases.read_field 0|split;[ObservationCases.read_field 1|split;[eapply binary_second;ObservationCases.read_field 2|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]].
   + eapply (recursive_premise _ app_rule R m H (Succ V)(invoke Tree[a;E;app f u;q;d]) 2 Children[Var 0;Var 1;Var 3;Var 5;Var 7]);[cbn;lia|reflexivity|apply here].
Qed.
Lemma arrow G V R m H xs q (md:derives G(ObservationProgram.model V R m H))(typed:derives G(row V H Scope[q]))
 (dom:derives G(row V H Context[xs])) (space:derives G(Le(invoke Scope[pair_term xs q])V)):
 derives G(row V H Scope[pair_term xs q]).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance _ ObservationProgram.program form_arrow 11 V R m H (Succ V)(fun i=>match i with 0=>xs|_=>q end));
 [reflexivity|exact md|intros [|i] _;first[exact(within _ _ _ _ _ 0 dom)|exact(within _ _ _ _ _ 0 typed)]|apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|apply ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone,space].
 change (derives G(And (inst (invoke Context[xs])(ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.predicate H (Succ V)))
 (And(inst(invoke Scope[q])(ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.predicate H(Succ V)))(Eq Zero Zero)))).
 rewrite !ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.predicate_inst;apply and_intro;[exact dom|apply and_intro;[exact typed|apply eq_reflexivity]].
Qed.
