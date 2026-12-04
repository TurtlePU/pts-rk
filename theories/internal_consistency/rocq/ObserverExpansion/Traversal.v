(** Strict recursive sites of inverse collection. Recover the original child
    substitutions and the observed child codes together, including the Shift
    of the operand at a binder. No child observation on the source is assumed. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export OriginalApp.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticBinaryConstructors
 ArithmeticRelativeHornArguments ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticArgumentPruning
 ArithmeticRelativeHornActions ArithmeticClauseAssignments ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCallBounds ArithmeticCallSyntax.
From PTSrk.FiniteObservations Require Import ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Local Abbreviation row V H:=(fact H(Succ V)).
Local Abbreviation cell:=(binary GExtend).
Definition tagof (binder:bool):=if binder then LamNode else AppNode.
Definition data (binder:bool) V H a E l r q d xs h j :=
 if binder then And(Eq(pair_term xs h)q)(And(Eq(unary CAbstraction j)d)
 (And(Le(Succ j)d)(observes V H a(cell E xs)r h j)))
 else And(Eq(pair_term xs(pair_term h j))d)(And(Le(Succ h)d)(And(Le(Succ j)d)
 (And(row V H Context[xs])(And(observes V H a E l(pair_term xs q)h)(row V H Children[a;E;r;xs;j]))))).
Definition children b V H a E l r q d:=ArithmeticBoundedQuantifierBlocks.exists_block 3 V
 (data b(up 3 V)(up 3 H)(up 3 a)(up 3 E)(up 3 l)(up 3 r)(up 3 q)(up 3 d)(Var 2)(Var 1)(Var 0)).
Lemma data_sub b V H a E l r q d xs h j s:subst_formula s(data b V H a E l r q d xs h j)=
 data b(subst_term s V)(subst_term s H)(subst_term s a)(subst_term s E)(subst_term s l)(subst_term s r)
 (subst_term s q)(subst_term s d)(subst_term s xs)(subst_term s h)(subst_term s j).
Proof. destruct b;unfold data,observes;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma data_ren b V H a E l r q d xs h j f:rename_formula f(data b V H a E l r q d xs h j)=
 data b(rn f V)(rn f H)(rn f a)(rn f E)(rn f l)(rn f r)(rn f q)(rn f d)(rn f xs)(rn f h)(rn f j).
Proof. destruct b;unfold data,observes;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma children_ren b V H a E l r q d f:rename_formula f(children b V H a E l r q d)=
 children b(rn f V)(rn f H)(rn f a)(rn f E)(rn f l)(rn f r)(rn f q)(rn f d).
Proof. unfold children;rewrite ArithmeticBoundedClauseSyntax.block_rename,data_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G b V H a E l r q d xs h j
 (bounds:fits G V[xs;h;j])(info:derives G(data b V H a E l r q d xs h j)):derives G(children b V H a E l r q d).
Proof. unfold children;eapply(ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>match i with 0=>j|1=>h|_=>xs end)).
 - intros [|[|i]] _;first[exact(field_at _ _ _ 2 bounds)|exact(field_at _ _ _ 1 bounds)|exact(field_at _ _ _ 0 bounds)].
 - rewrite data_sub,!ArithmeticLocalAssignments.assign_up;exact info.
Qed.
Local Ltac premise n opcode fields:=
 match goal with |-derives (?P::_) _=>lazymatch P with matrix ?r ?R ?m ?H ?w ?t=>
 exact(recursive_premise _ r R m H w t n opcode fields ltac:(cbn;lia) eq_refl (here _ _)) end end.
Theorem invert G binder V R m H a E l r q d (md:derives G(ObservationProgram.model V R m H))
 (obs:derives G(observes V H a E(binary(tag(tagof binder))l r)q d)):derives G(children binder V H a E l r q d).
Proof.
 destruct binder;cbn[tagof tag] in obs;eapply ObservationProgram.inversion;[exact md|exact obs| |exact md|exact obs|];
 cbn[heads branches];repeat split;unfold branch.
 all:try solve[apply false_elim;eapply ArithmeticTreeDeductions.ArithmeticTreeDeductions.unary_distinct;[|ObservationCases.read_field 2];discriminate].
 all:unfold raise;rewrite children_ren.
 - apply(pack _ true _ _ _ _ _ _ _ _ (Var 4)(Var 5)(Var 6)).
   + cbn[fits];repeat split;first[exact tt|apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia].
   + unfold data;apply and_intro;[ObservationCases.read_field 3|apply and_intro;[ObservationCases.read_field 4|apply and_intro]].
     * eapply right_equality;[ObservationCases.read_field 4|apply ArithmeticPairDeductions.right_bound].
     * eapply(ArithmeticFactTransport.transport _ _ _ _ [Var 0;cell(Var 1)(Var 4);Var 3;Var 5;Var 6]);[|premise 0 Tree [Var 0;cell(Var 1)(Var 4);Var 3;Var 5;Var 6]].
       repeat split;first[ObservationCases.read_field 0|apply binary_equal;[ObservationCases.read_field 1|apply eq_reflexivity]|
       eapply binary_second;ObservationCases.read_field 2|apply eq_reflexivity|exact tt].
 - apply(pack _ false _ _ _ _ _ _ _ _ (Var 5)(Var 6)(Var 7)).
   + cbn[fits];repeat split;first[exact tt|apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia].
   + unfold data;apply and_intro;[ObservationCases.read_field 4|apply and_intro;[|apply and_intro]].
     * eapply right_equality;[ObservationCases.read_field 4|eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]].
     * eapply right_equality;[ObservationCases.read_field 4|eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]].
     * apply and_intro;[premise 0 Context[Var 5]|apply and_intro].
       -- eapply(ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;pair_term(Var 5)(Var 4);Var 6]);[|premise 1 Tree [Var 0;Var 1;Var 2;pair_term(Var 5)(Var 4);Var 6]].
          repeat split;first[ObservationCases.read_field 0|ObservationCases.read_field 1|eapply binary_first;ObservationCases.read_field 2|
          apply ArithmeticCallCongruence.ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|ObservationCases.read_field 3]|apply eq_reflexivity|exact tt].
       -- eapply(ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 3;Var 5;Var 7]);[|premise 2 Children [Var 0;Var 1;Var 3;Var 5;Var 7]].
          repeat split;first[ObservationCases.read_field 0|ObservationCases.read_field 1|eapply binary_second;ObservationCases.read_field 2|apply eq_reflexivity|exact tt].
Qed.
Theorem sites G binder W R V H k u a E l r y q d Z
 (raw:derives G(model W R(Succ W)))(md:derives G(ObservationProgram.model V R(Succ W)H))
 (cut:derives G(row W R Substitute[k;u;binary(tag(tagof binder))l r;y]))
 (obs:derives G(observes V H a E y q d))
 (use:forall J f x v w,extends G J f->
 derives J(Eq(rn f y)(binary(tag(tagof binder))x v))->
 derives J(ArithmeticSubstitutionBinaryConstructors.link(tagof binder)(rn f R)(Succ(rn f W))(rn f u)w)->
 derives J(row(rn f W)(rn f R) Substitute[rn f k;rn f u;rn f l;x])->
 derives J(row(rn f W)(rn f R) Substitute[next(tagof binder)(rn f k);w;rn f r;v])->
 derives J(children binder(rn f V)(rn f H)(rn f a)(rn f E)x v(rn f q)(rn f d))->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticSubstitutionNodeView.node_view _ _ _ _ _ _ _ _ _ raw cut)].
 match goal with |-derives (?P::?C) _=>pose(mv:=under_block 3 G W P);pose(info:=here C P) end.
 pose(e:=and_left _ _ _ info). pose(kids:=and_right _ _ _ (and_right _ _ _ info)).
 apply(use _ _ (Var 2)(Var 1)(Var 0) mv e (and_left _ _ _ (and_right _ _ _ info))(and_left _ _ _ kids)(and_right _ _ _ kids)).
 eapply invert;[pose proof(mv _ md) as m1;rewrite ArgumentSelection.model_rename in m1;exact m1|].
 pose proof(mv _ obs) as o;unfold observes in o;rewrite fact_rename in o;cbn[map] in o.
 eapply ArithmeticFactTransport.transport;[|exact o];repeat split;first[apply eq_reflexivity|exact e|exact tt].
Qed.
Print Assumptions sites.
