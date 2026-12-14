(** Open the two bounded tables returned by a root theorem, then copy its
    physical witness and weight to the contextual receiver. *)
From Stdlib Require Import List.
From ObserverExpansionRoots Require Import RootReceive RootGrafts.
From ObserverExpansionPriced Require PricedEndpoint PricedGraft.
From ObserverForwardCost Require Endpoint Grafted CostLinks.
From ManuscriptCostedContext Require BoundedPair.
From ManuscriptObservationCost Require Import Envelope.
From ObserverExpansion Require Rows.
From PTSrk.FiniteObservations Require ArgumentSelection.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteSetActions ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation sh:=shift_term.
Local Abbreviation ss t:=(sh(sh t)).
Local Abbreviation red A b u:=(binary TApp(binary TLam A b)u).
Local Abbreviation capacity:=ArithmeticFiniteSetActions.capacity.

Definition auxiliary R m V U F:=BEx(capacity(Succ V))(And(ObservationProgram.model(sh V)(sh R)(sh m)(Var 0))
 (BEx(capacity(Succ(sh U)))(And(CostProgram.model(ss U)(Var 0))F))).
Lemma receive G R m X O Y K z N V U a E t q p k F (M:derives G(funding R m X O Y K z N a E t k))
 (aux:derives G(auxiliary R m V U F))
 (decode:forall J,(forall B,derives G B->derives J(shift_formula(shift_formula B)))->derives J F->
 derives J(BoundedPair.result(ss V)(Var 1)(ss U)(Var 0)true(ss a)(ss E)(ss t)(ss q)(ss p)(ss k))):
 derives G(BoundedPair.result X O Y K true a E t q p k).
Proof.
 eapply ex_elim;[exact aux|].
 match goal with |-derives (?A::?C) _=>pose(P:=and_right _ _ _(here C A));pose(mv:=Rows.under_binder G A) end.
 eapply ex_elim;[exact(and_right _ _ _ P)|].
 match goal with |-derives (?A::?C) _=>pose(Q:=and_right _ _ _(here C A));lazymatch C with map shift_formula ?prev=>pose(next:=Rows.under_binder prev A) end end.
 unfold shift_formula;rewrite !BoundedPair.result_ren.
 eapply(rebase _ (ss R)(ss m) _ _ _ _ (ss z)(ss N) (ss V)(Var 1)(ss U)(Var 0));
 [pose proof(next _ (mv _ M)) as h;rewrite !funding_ren in h;exact h|
 pose proof(next _ (and_left _ _ _ P)) as h;rewrite ArgumentSelection.model_rename in h;exact h|
 exact(and_left _ _ _ Q)|apply decode;[intros B h;exact(next _ (mv _ h))|exact(and_right _ _ _ Q)]].
Qed.

Lemma inverse G W R Z T Y X O U K z N a E A b u q p k
 (M:derives G(funding R(Succ W)X O U K z N a E(red A b u)k))(pos:derives G(Le(Succ Zero)k))
 (aux:derives G(PricedEndpoint.output W R Z T Y a E A b u q p k)):
 derives G(BoundedPair.result X O U K true a E(red A b u)q p k).
Proof.
 eapply(receive _ _ _ _ _ _ _ _ _ T Y _ _ _ _ _ _ _ M aux);intros J mv F.
 unfold sh;rewrite !ArithmeticBinaryConstructors.binary_rename.
 apply RootGrafts.inverse with(X:=ss Z);[exact(mv _ pos)|exact F].
Qed.
Lemma forward G W R T Y X O U K z N a E y q p k
 (M:derives G(funding R(Succ W)X O U K z N a E y k))
 (aux:derives G(auxiliary R(Succ W)T Y
 (ObserverForwardCost.Endpoint.returned(ss T)(Var 1)(ss Y)(Var 0)(ss a)(ss E)(ss y)(ss q)(ss p)(ss k)))):
 derives G(BoundedPair.result X O U K true a E y q p k).
Proof. eapply(receive _ _ _ _ _ _ _ _ _ T Y _ _ _ _ _ _ _ M aux);intros J mv F;apply RootGrafts.forward,F. Qed.
