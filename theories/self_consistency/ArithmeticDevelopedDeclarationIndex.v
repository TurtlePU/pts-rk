(** Classify a numeric lookup at the deletion cutoff, keeping the actual
    predecessor index in the older branch. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticInductionSyntax ArithmeticClauseRenaming ArithmeticNormalHistoryTraversal ArithmeticSourceModelWitnesses ArithmeticSubstitutionVariableCases
 ArithmeticFactTransport ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.
Module ArithmeticDevelopedDeclarationIndex.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation get Q E i V:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[E;i;V]).
Definition index q k a:=match q with Below=>a|Selected=>k|Above=>Succ a end.
Definition test q k a:=match q with Below=>Le(Succ a)k|Selected=>Eq k k|Above=>Le k a end.
Definition inspect G k i Z (go:forall J f kind a,mv G J f->derives J(Eq(rn f i)(index kind(rn f k)a))->derives J(test kind(rn f k)a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(local:forall J kind a,(forall B,derives G B->derives J B)->derives J(Eq i(index kind k a))->derives J(test kind k a)->derives J Z).
 { intros J kind a move e h;rewrite <-(ArithmeticInductionSyntax.rename_identity Z);eapply(go J (fun j=>j)kind a);
 [intros B p;rewrite ArithmeticInductionSyntax.rename_identity;exact(move _ p)|rewrite !ArithmeticClauseRenaming.term_identity;exact e|rewrite ArithmeticClauseRenaming.term_identity;exact h]. }
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare G k i)| |eapply(local _ Below i);[intros;apply under;assumption|apply eq_reflexivity|apply here]].
 eapply or_elim;[apply ArithmeticDiscreteOrder.discrete;apply here|eapply(local _ Selected k);[intros;do 2 apply under;assumption|apply symmetry,here|apply eq_reflexivity]|].
 eapply or_elim;[apply ArithmeticNormalHistoryTraversal.split| |].
 - apply false_elim;eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible _ k)|].
   eapply transitive;[apply under,here|eapply left_equality;[apply symmetry,here|apply zero]].
 - eapply ex_elim;[apply here|]. match goal with |-derives (?B::map shift_formula ?C) _=>pose(next:=ArithmeticSourceModelWitnesses.under_binder C B);pose(e:=and_right _ _ _ (here (map shift_formula C) B)) end.
   eapply(go _ S Above (Var 0));[intros b h;apply next;do 3 apply under;exact h|exact e|].
   apply ArithmeticDiscreteOrder.reflects. eapply right_equality;[exact e|].
   apply (next (Le(Succ k)i));apply under,here.
Qed.
Definition lookup G Q k C i T Z (found:derives G(get Q C i T))
 (go:forall J f kind a,mv G J f->derives J(test kind(rn f k)a)->derives J(get(rename_parameters f Q)(rn f C)(index kind(rn f k)a)(rn f T))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(inspect G k i Z);intros J f kind a m e t;eapply(go J f kind a m t). pose proof(m _ found)as row;rewrite fact_rename in row.
 eapply ArithmeticFactTransport.transport;[|exact row];repeat first[split|exact tt|apply eq_reflexivity|exact e].
Qed.
End ArithmeticDevelopedDeclarationIndex.
Print Assumptions ArithmeticDevelopedDeclarationIndex.lookup.
