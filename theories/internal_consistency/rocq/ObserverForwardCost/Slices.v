(** Project the same head and tail from the observer bank and the cost bank. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticTreeDeductions ArithmeticCallSyntax ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticMultiplicationOrder.
From ManuscriptObservationCost Require Import Construct.
From PTSrk.FiniteObservations Require Import ObservationCases ArgumentSelection.
From ObserverSubstitution Require Import VariableWitness ShiftResources.
From ObserverForwardCost Require Import CostLinks WeightViews MassAgreement CostJoin Bank.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Lemma split_bank G V R m H a E u q xs d ds (M:derives G (ObservationProgram.model V R m H))
 (B:derives G (fact H (Succ V) Children [a;E;u;pair_term q xs;pair_term d ds])):
 derives G (And (fact H (Succ V) Tree [a;E;u;q;d]) (fact H (Succ V) Children [a;E;u;xs;ds])).
Proof.
 eapply (ObservationCases.cases_for _ _ args_group);[exact M|exact B|];cbn [args branches];repeat split;unfold branch,ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite !fact_rename.
 - apply false_elim;eapply (ArithmeticTreeDeductions.pair_small _ _ _ (tag_number GEmpty) ltac:(cbn;lia));apply symmetry;
   rewrite <-ArithmeticCallSyntax.pair_rename;read_field 3.
 - match goal with |- derives (ArithmeticRelativeHornActions.matrix ?r ?rr ?mm ?hh ?ww (invoke Children ?us)::?ctx) _=>
   let ts:=constr:([Var 0;Var 1;Var 2;pair_term (Var 3) (Var 4);pair_term (Var 5) (Var 6)]) in
   pose proof (ArithmeticRelativeHornArguments.argument _ r rr mm hh ww Children ts us 3 eq_refl (here ctx _)) as X;
   pose proof (ArithmeticRelativeHornArguments.argument _ r rr mm hh ww Children ts us 4 eq_refl (here ctx _)) as Y;
   pose proof (recursive_premise _ r rr mm hh ww (invoke Children us) 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here ctx _)) as hd;
   pose proof (recursive_premise _ r rr mm hh ww (invoke Children us) 1 Children [Var 0;Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here ctx _)) as tl end.
   lazymatch type of X with derives ?ctx _=>change (derives ctx (Eq (pair_term (Var 3) (Var 4)) (rn (fun i=>7+i) (pair_term q xs)))) in X end.
   lazymatch type of X with derives ?ctx _=>change (derives ctx (Eq (pair_term (Var 5) (Var 6)) (rn (fun i=>7+i) (pair_term d ds)))) in Y end.
   rewrite ArithmeticCallSyntax.pair_rename in X,Y. apply and_intro;
    [eapply ArithmeticFactTransport.transport;[|exact hd]|eapply ArithmeticFactTransport.transport;[|exact tl]];
   repeat split;first [read_field 0|read_field 1|read_field 2|exact (ArithmeticPairDeductions.first _ _ _ _ _ X)|exact (ArithmeticPairDeductions.second _ _ _ _ _ X)|
   exact (ArithmeticPairDeductions.first _ _ _ _ _ Y)|exact (ArithmeticPairDeductions.second _ _ _ _ _ Y)|exact tt].
Qed.
Lemma head_link G c q e p h (M:derives G (CostProgram.model (carrier c) (table c)))
 (H:derives G (Le h (factor c))) (W:derives G (CostLinks.weight c true q e p h)):derives G (replacement c q e).
Proof.
 apply CostLinks.make;intros J f z k move price.
 pose proof (move _ M) as m;rewrite CostProgram.model_ren in m.
 pose proof (move _ W) as w;rewrite weight_ren in w. pose proof (move _ H) as cap;cbn [rename_formula] in cap.
 eapply (WeightViews.variable J (act (rn f) c));[exact m|exact price|];intros K g lift fm eqk.
 pose proof (lift _ m) as md;rewrite CostProgram.model_ren in md.
 pose proof (lift _ w) as ow;rewrite weight_ren in ow.
 pose (eqm:=MassAgreement.weight _ _ _ _ _ _ _ _ _ _ _ md md ow fm).
 rewrite output_ren;cbn [rename_term]. eapply CostJoin.mass_equal;[exact eqm|].
 eapply CostLinks.offer;[|exact ow]. eapply transitive;[exact (lift _ cap)|].
 eapply right_equality;[apply multiplication_right;exact eqk|].
 pose (formed:=CostBounds.mass_bounds _ _ _ true _ _ md fm).
 eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|].
 apply ArithmeticMultiplicationOrder.right_monotone;exact (and_left _ _ _ formed).
Qed.
Print Assumptions head_link.
