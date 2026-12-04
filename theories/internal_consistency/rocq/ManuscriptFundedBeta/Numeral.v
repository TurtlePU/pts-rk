(** The successor depth code of a transformed rule 11. Its price only
    depends on the source width, in either cut or weakening mode. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNumericEnvelopes ArithmeticNaturalTotality
 ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation head:=ArithmeticNumericEnvelopes.head_limit.
Local Abbreviation ambient:=ArithmeticNumericEnvelopes.ambient.
Lemma fees G W m (small:le G m(Add W W)):
 (le G(head(Succ m))(it 128 W) * le G(Exp(ambient(Succ m)))(it 128 W))%type.
Proof.
 pose(two:=ArithmeticTermTowerBounds.sum_bound G W W W(reflexive _ _)(reflexive _ _)).
 pose(sm:=transitive _ _ _ _ small two).
 change (le G(head(Succ m))(it(126+2)W)*le G(Exp(ambient(Succ m)))(it(126+2)W))%type.
 rewrite ArithmeticTermTowerBounds.iterate_add.
 pose(bill:=fun expr=>ArithmeticTermTowerBounds.expression_bound expr G (fun _=>m)(it 2 W)(fun _=>sm)).
 split.
 - pose proof(bill(head(Succ(Var 0))))as f;rewrite ArithmeticNumericEnvelopes.head_limit_subst in f.
   eapply transitive;[exact f|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
 - pose proof(bill(Exp(ambient(Succ(Var 0)))))as f;cbn [subst_term]in f;rewrite ArithmeticNaturalTotality.ambient_subst in f.
   eapply transitive;[exact f|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Theorem successor G W b Q R m Z (small:le G m(Add W W))(fee:le G(it 128 W)b)
 (space:le G b Q)(raw:derives G(model Q R(Succ Q)))
 (use:forall J f,mv G J f->forall dm,le J dm(rn f b)->
 derives J(fact(rn f R)(Succ(rn f Q))Natural[dm;Succ(rn f m)])->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct(fees G W m small)as [num code].
 eapply ex_elim;[exact(ArithmeticNaturalTotality.natural_total _ _ _ _ raw(transitive _ _ _ _ num(transitive _ _ _ _ fee space)))|].
 match goal with |-derives (?A::?J) _=>pose(row:=here J A);pose(v:=ArithmeticSourceModelWitnesses.under_binder G A)end.
 apply(use _ S v(Var 0));[|exact(and_right _ _ _(and_right _ _ _ row))].
 eapply transitive;[exact(and_left _ _ _ row)|exact(v _ (transitive _ _ _ _ code fee))].
Qed.
Print Assumptions successor.
