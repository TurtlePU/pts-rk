(** Eliminate the actual binary serialization of a pair in the original
    checker. Both returned subserializations come from the same clause. *)
From Stdlib Require Export Lists.List Lia.
From PTSrk.SelfConsistency Require Export ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticAdditionAssociativity
 ArithmeticMultiplicationOrder ArithmeticNumeralDeductions ArithmeticDigitBounds
 ArithmeticHornCases ArithmeticClauseArguments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticBinaryLength ArithmeticBottomContexts
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses
 ArithmeticSourceWindowBudget ArithmeticTowerFixedIteration ArithmeticTermTowerBounds
 ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules
 ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction ArithmeticClauseRenaming.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseArguments.ArithmeticClauseArguments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticHornCases.ArithmeticHornCases ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.
Definition binary_row V R c p l := fact R (Succ V) Binary [c;p;l].
Lemma binary_ren V R c p l f : rename_formula f (binary_row V R c p l) =
 binary_row (rn f V) (rn f R) (rn f c) (rn f p) (rn f l).
Proof. unfold binary_row; rewrite fact_rename; reflexivity. Qed.

Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallCongruence.ArithmeticCallCongruence StructuralCodes ArithmeticBottomContexts.ArithmeticBottomContexts.
Local Definition atom_reject G tag B R a b p l :
 branch (binary_atom tag) G B R (Succ B) (invoke Binary [pair_term a b;p;l]) Bot.
Proof.
 unfold branch;rewrite ArithmeticBinaryLength.atom_size,raise_zero.
 match goal with |-derives ?C _=>
 pose proof (argument C (binary_atom tag) R (Succ B) Binary [atom tag;Add (numeral 64) (Mul (numeral 2) (atom tag));numeral 6]
   [pair_term a b;p;l] 0 eq_refl (here _ _)) as E end.
 rewrite ArithmeticBinaryLength.atom_size in E;cbn [nth] in E;unfold up in E;rewrite term_identity in E.
 eapply (ArithmeticTreeDeductions.pair_small _ a b (tag_number tag));[destruct tag;cbv;lia|apply symmetry;exact E].
Defined.

Local Definition atom_branches G tags B R a b p l P :
 branches (map binary_atom tags) G B R (Succ B) (invoke Binary [pair_term a b;p;l]) P.
Proof.
 induction tags as [|tag tags IH];[exact tt|split;[|exact IH]].
 unfold branch;apply false_elim;exact (atom_reject G tag B R a b p l).
Defined.

Theorem split_pair G V R a b p l Z
 (M : derives G (model V R (Succ V)))
 (B : derives G (binary_row V R (pair_term a b) p l))
 (use : forall J f, extends G J f -> forall pa la pb lb,
  derives J (binary_row (rn f V) (rn f R) (rn f a) pa la) ->
  derives J (binary_row (rn f V) (rn f R) (rn f b) pb lb) ->
  derives J (Eq (Succ (Add la lb)) (rn f l)) -> derives J (rename_formula f Z)) :
 derives G Z.
Proof.
 eapply checker; [|exact M|exact (and_left _ _ _ B)|exact (and_right _ _ _ B)].
 split; [|apply atom_branches].
 unfold branch. change (local_count binary_pair) with 7.
 pose (args := [pair_term (Var 0) (Var 1);Var 2;Succ (Add (Var 4) (Var 6))]).
 match goal with |-derives (?H::?C) _ =>
  pose (row := here C H);
  pose proof (argument _ binary_pair R (Succ V) Binary args [pair_term a b;p;l] 0 eq_refl row) as code;
  pose proof (argument _ binary_pair R (Succ V) Binary args [pair_term a b;p;l] 2 eq_refl row) as len;
  pose proof (premise _ binary_pair R (Succ V) _ 0 Binary [Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl row) as left;
  pose proof (premise _ binary_pair R (Succ V) _ 1 Binary [Var 1;Var 5;Var 6] ltac:(cbn;lia) eq_refl row) as right end.
 cbn [args nth] in code,len. unfold up in code. rewrite pair_rename in code.
 apply (use _ _ (under_block 7 G V _) (Var 3) (Var 4) (Var 5) (Var 6)).
 - eapply ArithmeticFactTransport.transport; [|exact left].
   split; [eapply ArithmeticPairDeductions.first; exact code|split; [apply eq_reflexivity|split; [apply eq_reflexivity|exact tt]]].
 - eapply ArithmeticFactTransport.transport; [|exact right].
   split; [eapply ArithmeticPairDeductions.second; exact code|split; [apply eq_reflexivity|split; [apply eq_reflexivity|exact tt]]].
 - exact len.
Qed.

Definition index k base len := Add base (Mul (numeral k) len).
Lemma index_ren k base len f : rn f (index k base len) = index k (rn f base) (rn f len).
Proof. unfold index; cbn [rename_term]; rewrite numeral_rename; reflexivity. Qed.
Lemma index_mono k G base l m (L:derives G (Le l m)) :
 derives G (Le (index k base l) (index k base m)).
Proof. apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone,L. Qed.
Lemma block_room k G base l m (L:derives G (Le (Succ l) m)) :
 derives G (Le (ArithmeticTowerFixedIteration.advance k (index k base l)) (index k base m)).
Proof.
 eapply transitive; [|exact (index_mono k _ base _ _ L)].
 eapply left_equality with (s:=Add (index k base l) (numeral k)); [apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 eapply left_equality; [apply symmetry,ArithmeticAdditionAssociativity.associative|].
 eapply right_equality; [apply addition; [apply eq_reflexivity|apply symmetry,arithmetic,multiplication_successor]|apply reflexive].
Qed.
Lemma left_gap G a b l (E:derives G (Eq (Succ (Add a b)) l)) : derives G (Le (Succ a) l).
Proof. eapply right_equality; [exact E|apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma right_gap G a b l (E:derives G (Eq (Succ (Add a b)) l)) : derives G (Le (Succ b) l).
Proof. eapply right_equality; [exact E|apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticDigitBounds.extend_left]. Qed.
Print Assumptions split_pair.
Print Assumptions block_room.
