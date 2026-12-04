(** Changing any lambda annotation reuses the identical physical observation
    proof. The larger window need only contain the old model's queries and
    the one new visible head query. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticOrderDeductions
 ArithmeticPairDeductions ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticRelativeHornConstruction
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornSyntax ArithmeticClauseFormula
 ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticFactTransport ArithmeticCallSyntax
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticSuccessorDeductions ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases ArgumentSelection.
From ObserverExpansion Require Rows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation rn:=rename_term.
Definition lambda_fields a E A b xs q d:=[a;E;binary TLam A b;pair_term xs q;unary CAbstraction d].
Lemma locals G W a E A b xs q d
 (B:derives G(Le (invoke Tree (lambda_fields a E A b xs q d)) W)):
 forall i,i<7->derives G(Le(nth i [a;E;A;b;xs;q;d] Zero) W).
Proof.
 assert (F:=fun i=>transitive _ _ _ _ (ArithmeticCallBounds.call_field G Tree (lambda_fields a E A b xs q d) i) B).
 intros [|[|[|[|[|[|[|i]]]]]]] l;try lia;[exact(F 0)|exact(F 1)| | | | |].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact(F 2)].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact(F 2)].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact(F 3)].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact(F 3)].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact(F 4)].
Qed.
Lemma install G W R m H a E A b xs q d (M:derives G(ObservationProgram.model W R m H))
 (D:derives G(observes W H a (binary GExtend E xs) b q d))
 (B:derives G(Le(invoke Tree(lambda_fields a E A b xs q d)) W)):
 derives G(fact H (Succ W) Tree (lambda_fields a E A b xs q d)).
Proof.
 pose (v:=fun i=>nth i [a;E;A;b;xs;q;d] Zero).
 eapply (ArithmeticRelativeHornConstruction.instance G ObservationProgram.program lam_rule 2 W R m H (Succ W) v);
 [reflexivity|exact M|exact (locals _ _ _ _ _ _ _ _ _ B)|apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|
 apply ArithmeticSuccessorDeductions.successor_monotone;exact B].
 change (derives G (values(predicate H (Succ W)) [invoke Tree [a;binary GExtend E xs;b;q;d]])).
 cbn [values formulas map];rewrite predicate_inst;apply and_intro;[exact D|apply eq_reflexivity].
Qed.
Lemma change_annotation G V W R m H T a E A B b q d (old:derives G(ObservationProgram.model V R m H))
 (new:derives G(ObservationProgram.model W R m T)) (le:derives G(Le V W))
 (src:derives G(observes V H a E (binary TLam A b) q d))
 (room:derives G(Le(invoke Tree [a;E;binary TLam B b;q;d]) W)):
 derives G(observes W T a E (binary TLam B b) q d).
Proof.
 eapply ObservationProgram.inversion;[exact old|exact src|].
 cbn [heads branches];repeat split;unfold branch.
 all:try solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|ObservationCases.read_field 2];discriminate].
 match goal with |- derives (?P::?C) _ => pose (mv:=Rows.under_block 7 G V P) end.
 pose proof (mv _ old) as small;rewrite ArgumentSelection.model_rename in small.
 pose proof (mv _ new) as large;rewrite ArgumentSelection.model_rename in large.
 pose proof (mv _ room) as limit;cbn [rename_formula] in limit;rewrite ArithmeticCallSyntax.invoke_rename in limit;
 cbn [map] in limit;rewrite ArithmeticBinaryConstructors.binary_rename in limit.
 unfold ArithmeticQuantifierBlocks.raise,observes;rewrite fact_rename;cbn [map];rewrite ArithmeticBinaryConstructors.binary_rename.
 set (f:=fun z=>7+z).
 match goal with |- derives ?J _ =>
 assert (fields:ArithmeticFactTransport.fields J (lambda_fields (Var 0)(Var 1)(rn f B)(Var 3)(Var 4)(Var 5)(Var 6))
    [rn f a;rn f E;binary TLam (rn f B)(rn f b);rn f q;rn f d]) end.
 { repeat split;first [ObservationCases.read_field 0|ObservationCases.read_field 1|
    apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|eapply ArithmeticBinaryConstructors.binary_second;ObservationCases.read_field 2]|
    ObservationCases.read_field 3|ObservationCases.read_field 4|exact tt]. }
 eapply ArithmeticFactTransport.transport;[exact fields|]. eapply install;[exact large| |].
 - eapply Rows.copy;[exact(mv _ le)|exact small|exact large|].
   eapply (recursive_premise _ lam_rule R m H (Succ V) (invoke Tree [a;E;binary TLam A b;q;d]) 0 Tree
    [Var 0;binary GExtend (Var 1)(Var 4);Var 3;Var 5;Var 6]);[cbn;lia|reflexivity|apply here].
 - eapply left_equality;[apply symmetry;exact(ArithmeticFactTransport.call_equal _ Tree _ _ fields)|exact limit].
Qed.
Print Assumptions change_annotation.
