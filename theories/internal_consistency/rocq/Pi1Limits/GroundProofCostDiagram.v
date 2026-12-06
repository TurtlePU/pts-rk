(** Primitive R inference nodes in the actual canonical refutation, for every
    denying triple of the fixed matrix. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundProofRanks GroundProofSubstitution GroundProofLogic GroundProofMatrix
 GroundProofDiagram GroundProofCostTree GroundProofCostBinders GroundProofCostPolynomial GroundProofCostMatrix.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Lemma three_cost G p top c b k h :
 cost(three G p top c b k h)=3+cost h.
Proof. unfold three.
 match goal with |- context[match ?pack with exist _ _ _=>_ end] =>
 let sign:=type of pack in
 remember pack as t eqn:eqn;destruct t as [d paid];
 apply (f_equal (fun x:sign=>cost x)) in eqn;
 change(nodes d=cost pack) in eqn
 end.
 unfold cost at 1;cbn [proj1_sig]. rewrite GroundProofCostTree.cast,eqn.
 repeat remove_cost_cast;repeat price_rule (@inst) (@inst_cost);reflexivity.
Qed.
Definition budget g p := plus (constant 6) (price(typed g p)).
Definition input_max top c b:=Nat.max top(Nat.max c b).
Lemma fits_three top c b:fits(coords top c b)(input_max top c b).
Proof. intro i;repeat match goal with j:Fin _ |- _=>dependent elimination j end;
 unfold coords,input_max;cbn [fin_match eq_rect];lia. Qed.

Theorem refuter_bound g p top c b bad :
 cost(refuter g p top c b bad)<=run(budget g p)(input_max top c b).
Proof. unfold refuter;price_rule (@has_neg) (@neg_cost);price_rule (@opposite) (@opposite_cost).
 rewrite three_cost,assume_cost,lift_cost;repeat remove_cost_cast.
 pose proof(compile_bound (typed g p) _ _ (fits_three top c b) 0 [Reading.close g p]) as h.
 unfold budget;cbn [run];fold (coords top c b);lia.
Qed.
Theorem canonical_bound phi margin stage top c b bad :
 cost(canonical phi margin stage top c b bad)<=
 run(budget(Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi))(input_max top c b).
Proof. unfold canonical;apply refuter_bound. Qed.
Print Assumptions three_cost.
Print Assumptions canonical_bound.

Corollary canonical_monomial phi margin stage top c b bad :
 let P:=budget(Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi) in
 nodes(proj1_sig(canonical phi margin stage top c b bad)) <=
 run P 1 * S(input_max top c b)^degree P.
Proof. intros P;eapply Nat.le_trans;[exact(canonical_bound phi margin stage top c b bad)|apply monomial]. Qed.
Print Assumptions canonical_monomial.
