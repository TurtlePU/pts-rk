(** Project the exact observer and cost witnesses of each root construction. *)
From Stdlib Require Import List.
From ObserverExpansionRoots Require RootReceive.
From ObserverExpansionPriced Require Import PricedGraft.
From ObserverForwardCost Require Grafted CostLinks.
From ManuscriptCostedContext Require BoundedPair.
From ObserverExpansion Require Redex.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticQuantifierBlocks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation red A b u:=(binary TApp(binary TLam A b)u).
Lemma parts_result G T S Y L a E A b u q p k ys es e
 (pos:derives G(Le(Succ Zero)k))(P:derives G(parts T S Y L a E A b u q p k ys es e)):
 derives G(BoundedPair.result T S Y L true a E(red A b u)q p k).
Proof.
 pose(obs:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ P)))).
 eapply Payment.open_row;[exact(and_right _ _ _ P)|];intros J f h mv rate wt;rewrite BoundedPair.result_ren.
 eapply BoundedPair.put with(d:=rn f(CostGraft.witness ys e es))(h:=h).
 - apply and_intro;[|exact wt]. pose proof(mv _ obs) as O.
   change(derives J(rename_formula f(fact S(Succ T)Tree[a;E;red A b u;q;CostGraft.witness ys e es]))) in O.
   rewrite fact_rename in O;exact O.
 - eapply transitive;[exact rate|apply RootReceive.linear;exact(mv _ pos)].
Qed.
Lemma inverse G X T S Y L a E A b u q p k (pos:derives G(Le(Succ Zero)k))
 (P:derives G(packet X T S Y L a E A b u q p k)):derives G(BoundedPair.result T S Y L true a E(red A b u)q p k).
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3);[|exact P].
 unfold ArithmeticQuantifierBlocks.raise;rewrite BoundedPair.result_ren,!ArithmeticBinaryConstructors.binary_rename.
 apply parts_result with(ys:=Var 2)(es:=Var 1)(e:=Var 0);[apply under;exact(ArithmeticBoundedQuantifierBlocks.push 3 X G _ pos)|apply here].
Qed.
Lemma forward G T O Y J a E y q p k
 (P:derives G(Grafted.priced T O(CostLinks.Prices Y J k)a E y q p(Mul k k))):
 derives G(BoundedPair.result T O Y J true a E y q p k).
Proof. eapply ex_elim;[exact P|];unfold shift_formula;rewrite BoundedPair.result_ren.
 match goal with |-derives (?F::?C) _=>pose(D:=and_right _ _ _(here C F)) end.
 pose(obs:=and_left _ _ _ D).
 eapply CostLinks.open_output;[exact(and_right _ _ _ D)|];intros C f h mv B W;rewrite BoundedPair.result_ren.
 eapply BoundedPair.put with(d:=rn f(Var 0))(h:=h);[apply and_intro|eapply transitive;[exact B|apply RootReceive.square]].
 - pose proof(mv _ obs) as r;change(derives C(rename_formula f(fact(shift_term O)(Succ(shift_term T))
    Tree[shift_term a;shift_term E;shift_term y;shift_term q;Var 0]))) in r;rewrite fact_rename in r;exact r.
 - exact W.
Qed.
Print Assumptions inverse.
Print Assumptions forward.
