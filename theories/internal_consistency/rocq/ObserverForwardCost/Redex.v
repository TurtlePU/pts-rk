(** Open the priced redex at its exact physical fields. Both the bank and the
    lambda body cost at most the original application, in object arithmetic. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import Construct.
From ObserverExpansion Require Traversal.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticClauseFormula.
From ObserverSubstitution Require Import VariableWitness ShiftResources.
From ObserverForwardCost Require Import CostLinks Bank WeightViews Grafted.
From ObserverForwardCost Require MassAgreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation app:=(binary TApp).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation absw:=(unary CAbstraction).
Ltac open_obs G P flag md O:=
 pose proof (Traversal.invert G flag _ _ _ _ _ _ _ _ _ _ ltac:(component md) O) as rows0;
 unfold Traversal.children in rows0;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact rows0];unfold ArithmeticQuantifierBlocks.raise;
 match goal with |-derives (?z::?ctx) _=>pose (mv:=enter G 3 (old_bound P) z);pose (row:=here ctx z) end.
Lemma lambda_row G P a E A b xs q df Z (M:derives G (models P)) (O:derives G (old P Tree [a;E;lam A b;pair_term xs q;df]))
 (go:forall J f d,extension G J f->derives J (Eq (absw d) (rn f df))->
 derives J (old (map_terms (rn f) P) Tree [rn f a;cell (rn f E) (rn f xs);rn f b;rn f q;d])->derives J (rename_formula f Z)):derives G Z.
Proof. open_obs G P true M O. pose proof (and_left _ _ _ row) as X.
 unfold ArithmeticClauseFormula.up in X;rewrite ArithmeticCallSyntax.pair_rename in X.
 pose (rest:=and_right _ _ _ row). apply (go _ _ (Var 0) mv (and_left _ _ _ rest)).
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ rest))].
 repeat split;first [apply eq_reflexivity|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact (ArithmeticPairDeductions.first _ _ _ _ _ X)]|exact (ArithmeticPairDeductions.second _ _ _ _ _ X)|exact tt].
Qed.
Lemma sum_right G x y:derives G (Le y (Add x y)).
Proof. eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma mass_field G c q d p z h (E:derives G (Eq p z)) (W:derives G (weight c true q d p h)):derives G (weight c true q d z h).
Proof. eapply ArithmeticFactTransport.transport;[|exact W];repeat split;first [apply eq_reflexivity|exact E|exact tt]. Qed.
Lemma head G P a E A b u y xs q df ds p x h j (M:derives G (ready P)) (C:derives G (rawf P Substitute [Zero;u;b;y]))
 (fn:derives G (old P Tree [a;E;lam A b;pair_term xs q;df])) (arg:derives G (old P Children [a;E;u;xs;ds]))
 (F:derives G (mass (rates P) true q p)) (wf:derives G (weight (rates P) true (pair_term xs q) df (mass_arrow x p) h))
 (wa:derives G (weight (rates P) false xs ds x j)) (eqk:derives G (Eq (cost_app p h j) (factor (rates P)))):
 derives G (result P a E y q p).
Proof.
 eapply lambda_row;[exact (and_left _ _ _ M)|exact fn|];intros J f d move shape body;rewrite result_ren.
 carry move M;carry move C;carry move arg;carry move F;carry move wf;carry move wa;carry move eqk.
 assert (row:derives J (weight (rates (mapped (rn f) P)) true (pair_term (rn f xs) (rn f q)) (absw d) (rn f (mass_arrow x p)) (rn f h))).
 { eapply ArithmeticFactTransport.transport;[|exact wf];repeat split;first [apply eq_reflexivity|apply symmetry;exact shape|exact tt]. }
 eapply WeightViews.lambda;[|exact row|];[exact (and_left _ _ _ (financing _ _ M))|].
 intros K g z v n lift _ eqh _ bodyprice;rewrite result_ren.
 carry lift M;carry lift C;carry lift arg;carry lift F;carry lift wa;carry lift eqk;carry lift body.
 pose (md:=and_left _ _ _ (financing _ _ M)). pose (equal:=MassAgreement.weight _ _ _ _ _ _ _ _ _ _ _ md md bodyprice F).
 eapply Grafted.body;[exact M|exact C|exact body|exact arg|eapply mass_field;[exact equal|exact bodyprice]|exact wa| |].
 - eapply right_equality;[exact eqk|]. eapply transitive;[eapply right_equality;[exact eqh|apply sum_right]|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply sum_right].
 - eapply right_equality;[exact eqk|]. eapply transitive;apply sum_right.
Qed.
Theorem contract G P a E A b u y q d p (M:derives G (ready P)) (C:derives G (rawf P Substitute [Zero;u;b;y]))
 (O:derives G (old P Tree [a;E;app (lam A b) u;q;d])) (W:derives G (weight (rates P) true q d p (factor (rates P)))):
 derives G (result P a E y q p).
Proof.
 pose (md:=and_left _ _ _ M). open_obs G P false md O;rewrite result_ren.
 pose (shape:=and_left _ _ _ row). pose (rest:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ row))).
 pose (X:=and_left _ _ _ rest). pose (kids:=and_right _ _ _ rest). pose proof (and_left _ _ _ kids) as fn.
 unfold ObservationProgram.observes,ArithmeticClauseFormula.up in fn;rewrite ArithmeticBinaryConstructors.binary_rename in fn.
 pose proof (and_right _ _ _ kids) as args0.
 clear md;carry mv M;carry mv C;carry mv W.
 set (f:=fun i=>3+i).
 match goal with |-derives ?J _=>assert (measured:derives J (weight (rates (mapped (rn f) P)) true (rn f q) (pair_term (Var 2) (pair_term (Var 1) (Var 0))) (rn f p) (rn f (factor (rates P))))) end.
 { eapply ArithmeticFactTransport.transport;[|exact W];repeat split;first [apply eq_reflexivity|apply symmetry;exact shape|exact tt]. }
 eapply WeightViews.application;[| |exact measured|];[exact (and_left _ _ _ (financing _ _ M))|eapply WeightViews.valid_domain;[|exact X];component (and_left _ _ _ M)|].
 intros K g x h j lift eqk fm wf wa;rewrite result_ren;carry lift M;carry lift C;carry lift fn;carry lift args0.
 eapply head;[exact M|exact C|exact fn|exact args0|exact fm|exact wf|exact wa|exact eqk].
Qed.
Print Assumptions contract.
