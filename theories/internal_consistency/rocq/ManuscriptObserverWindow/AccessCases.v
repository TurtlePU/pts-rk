(** A variable lookup uses only environment tails and token-list tails.
    Expose both kinds of node without requiring a preselected list shape. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import RowInduction.
From ObserverExpansion Require Rows.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
From PTSrk.SelfConsistency Require Import ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation row V H:=(fact H(Succ V)).
Local Ltac child r k fs:=
 lazymatch goal with |-derives (?P::_) _=>lazymatch P with ArithmeticRelativeHornActions.ArithmeticRelativeHornActions.matrix _ ?R ?m ?H ?n ?call=>
 eapply(recursive_premise _ r R m H n call 0 k fs);[cbn;lia|reflexivity|apply ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.here] end end.
Lemma member G V H R m u q Z (M:derives G(ObservationProgram.model V R m H))(P:derives G(row V H Maximum[u;q]))
 (first:forall J f x xs,Rows.extends G J f->derives J(Eq(pair_term x xs)(rn f u))->derives J(Eq x(rn f q))->derives J(rename_formula f Z))
 (next:forall J f x xs t,Rows.extends G J f->derives J(Eq(pair_term x xs)(rn f u))->derives J(Eq t(rn f q))->
  derives J(row(rn f V)(rn f H) Maximum[xs;t])->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(ObservationCases.cases_for _ _ member_group);[exact M|exact P|].
 cbn[members branches];repeat split;unfold branch.
 - apply(first _ _ (Var 0)(Var 1)(Rows.under_block _ _ _ _));ObservationCases.read_field 0||ObservationCases.read_field 1.
 - eapply(next _ _ (Var 0)(Var 1)(Var 2)(Rows.under_block _ _ _ _));[ObservationCases.read_field 0|ObservationCases.read_field 1|child member_next Maximum [Var 1;Var 2]].
Qed.
Lemma lookup G V H R m E i q Z (M:derives G(ObservationProgram.model V R m H))(P:derives G(row V H Lookup[E;i;q]))
 (first:forall J f xs tail t,Rows.extends G J f->derives J(Eq(cell tail xs)(rn f E))->derives J(Eq Zero(rn f i))->derives J(Eq t(rn f q))->
  derives J(row(rn f V)(rn f H) Maximum[xs;t])->derives J(rename_formula f Z))
 (next:forall J f xs tail j t,Rows.extends G J f->derives J(Eq(cell tail xs)(rn f E))->derives J(Eq(Succ j)(rn f i))->derives J(Eq t(rn f q))->
  derives J(row(rn f V)(rn f H) Lookup[tail;j;t])->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(ObservationCases.cases_for _ _ lookup_group);[exact M|exact P|].
 cbn[branches];repeat split;unfold branch.
 - eapply(first _ _ (Var 0)(Var 1)(Var 2)(Rows.under_block _ _ _ _));
   [ObservationCases.read_field 0|ObservationCases.read_field 1|ObservationCases.read_field 2|child lookup_first Maximum [Var 0;Var 2]].
 - eapply(next _ _ (Var 0)(Var 1)(Var 2)(Var 3)(Rows.under_block _ _ _ _));
   [ObservationCases.read_field 0|ObservationCases.read_field 1|ObservationCases.read_field 2|child lookup_next Lookup [Var 1;Var 2;Var 3]].
Qed.
