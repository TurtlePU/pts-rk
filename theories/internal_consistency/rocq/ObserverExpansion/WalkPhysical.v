(** Synchronize graph constructors with literal components of the incoming
    observer and original substitution. All witnesses come from their two rows. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Traversal.
From ObserverSubstitution Require Import VariableWitness.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFactTransport
 ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSubstitutionBinaryConstructors
 ArithmeticRelativeHornCases ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticTreeDeductions.
From PTSrk.FiniteObservations Require Import ObservationCases ObservationProgram ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornActions.ArithmeticRelativeHornActions.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation row V H :=(fact H (Succ V)).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation app:=(binary TApp).
Lemma body G V H a E x y dom q d
 (C:derives G(Traversal.children true V H a E x y (pair_term dom q)(unary CAbstraction d))):
 derives G(row V H Tree[a;cell E dom;y;q;d]).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact C];unfold ArithmeticQuantifierBlocks.raise;rewrite fact_rename;cbn [map].
 rewrite ArithmeticBinaryConstructors.binary_rename.
 match goal with |-derives (?mat::?ctx) _=>pose(p:=here ctx mat) end.
 pose(eqQ:=and_left _ _ _ p);pose(eqD:=and_left _ _ _ (and_right _ _ _ p)).
 pose(child:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ p))).
 eapply ArithmeticFactTransport.transport;[|exact child]. repeat split;first[exact tt|apply eq_reflexivity|
 apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|eapply ArithmeticPairDeductions.first;exact eqQ]|
 eapply ArithmeticPairDeductions.second;first[exact eqQ|exact eqD]].
Qed.
Lemma app_parts G V H a E x y dom q d t
 (C:derives G(Traversal.children false V H a E x y q (pair_term dom(pair_term d t)))):
 derives G(And(row V H Context[dom])(And(row V H Tree[a;E;x;pair_term dom q;d])(row V H Children[a;E;y;dom;t]))).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact C];unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite !fact_rename;cbn[map].
 rewrite ArithmeticCallSyntax.pair_rename. match goal with |-derives (?mat::?ctx) _=>pose(p:=here ctx mat) end.
 pose(eqD:=and_left _ _ _ p);pose(rows:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ p))).
 pose(ex:=ArithmeticPairDeductions.first _ _ _ _ _ eqD);pose(tail:=ArithmeticPairDeductions.second _ _ _ _ _ eqD).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ rows)]|apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ rows))| |exact(and_right _ _ _ (and_right _ _ _ rows))]].
 all:repeat split;first[exact tt|apply eq_reflexivity|exact ex|
 apply ArithmeticCallCongruence.pair_equal;[exact ex|apply eq_reflexivity]|eapply ArithmeticPairDeductions.first;exact tail|eapply ArithmeticPairDeductions.second;exact tail].
Qed.
Lemma lambda G W R V H k u a E A b y dom q d Z
 (raw:derives G(model W R(Succ W)))(md:derives G(ObservationProgram.model V R(Succ W)H))
 (C:derives G(row W R Substitute[k;u;lam A b;y]))(O:derives G(row V H Tree[a;E;y;pair_term dom q;unary CAbstraction d]))
 (go:forall J f w s,extension G J f->derives J(row(rn f W)(rn f R) Shift[Zero;rn f u;w])->
 derives J(row(rn f W)(rn f R) Substitute[Succ(rn f k);w;rn f b;s])->
 derives J(row(rn f V)(rn f H) Tree[rn f a;cell(rn f E)(rn f dom);s;rn f q;rn f d])->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply(Traversal.sites _ true);[exact raw|exact md|exact C|exact O|];intros J f x s w mv eq link ann cut obs.
 rewrite ArithmeticCallSyntax.pair_rename,ArithmeticArgumentPruning.unary_rename in obs.
 eapply go;[exact mv|exact link|exact cut|exact(body _ _ _ _ _ _ _ _ _ _ obs)].
Qed.
Lemma application G W R V H k u a E l r y dom q d t Z
 (raw:derives G(model W R(Succ W)))(md:derives G(ObservationProgram.model V R(Succ W)H))
 (C:derives G(row W R Substitute[k;u;app l r;y]))(O:derives G(row V H Tree[a;E;y;q;pair_term dom(pair_term d t)]))
 (go:forall J f x s,extension G J f->derives J(row(rn f W)(rn f R) Substitute[rn f k;rn f u;rn f l;x])->
 derives J(row(rn f W)(rn f R) Substitute[rn f k;rn f u;rn f r;s])->derives J(row(rn f V)(rn f H) Context[rn f dom])->
 derives J(row(rn f V)(rn f H) Tree[rn f a;rn f E;x;pair_term(rn f dom)(rn f q);rn f d])->
 derives J(row(rn f V)(rn f H) Children[rn f a;rn f E;s;rn f dom;rn f t])->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply(Traversal.sites _ false);[exact raw|exact md|exact C|exact O|];intros J f x s w mv eq link left right obs.
 rewrite !ArithmeticCallSyntax.pair_rename in obs. pose(rows:=app_parts _ _ _ _ _ _ _ _ _ _ _ obs).
 eapply go;[exact mv|exact left| |exact(and_left _ _ _ rows)|exact(and_left _ _ _ (and_right _ _ _ rows))|exact(and_right _ _ _ (and_right _ _ _ rows))].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [rn f k;w;rn f r;s]);[|exact right];repeat split;first[apply eq_reflexivity|exact link|apply symmetry;exact link|exact tt].
Qed.
Lemma list_parts G V R m H a E y q dom d t (md:derives G(ObservationProgram.model V R m H))
 (O:derives G(row V H Children[a;E;y;pair_term q dom;pair_term d t])):
 derives G(And(row V H Tree[a;E;y;q;d])(row V H Children[a;E;y;dom;t])).
Proof. eapply(ObservationCases.cases_for _ _ args_group);[exact md|exact O|];cbn[ObservationCases.args branches];repeat split;unfold branch.
 - apply false_elim;eapply(ArithmeticTreeDeductions.pair_small _ _ _ (tag_number GEmpty) ltac:(cbn;lia));apply symmetry;read_field 3.
 - unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite !fact_rename;cbn [map];apply and_intro.
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 3;Var 5]);[|eapply(recursive_premise _ args_cons R m H (Succ V) (invoke Children[a;E;y;pair_term q dom;pair_term d t]) 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 5]);[cbn;lia|reflexivity|apply here]].
     repeat split;first[exact tt|read_field 0|read_field 1|read_field 2|eapply ArithmeticPairDeductions.first;first[read_field 3|read_field 4]].
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 4;Var 6]);[|eapply(recursive_premise _ args_cons R m H (Succ V) (invoke Children[a;E;y;pair_term q dom;pair_term d t]) 1 Children [Var 0;Var 1;Var 2;Var 4;Var 6]);[cbn;lia|reflexivity|apply here]].
     repeat split;first[exact tt|read_field 0|read_field 1|read_field 2|eapply ArithmeticPairDeductions.second;first[read_field 3|read_field 4]].
Qed.
Print Assumptions lambda.
Print Assumptions application.
Print Assumptions list_parts.
