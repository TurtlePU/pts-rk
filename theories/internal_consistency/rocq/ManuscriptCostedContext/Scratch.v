(** One receiving observer and cost table serve every strict child of
    the contextual walk, as well as both root beta transformations. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import Envelope.
From ManuscriptObserverWindow Require AcceptedWindow CostWindow.
From ManuscriptCostedContext Require Import PaidContext.
From ManuscriptCostedContext Require BoundedPair WindowWrite Quadratic.
From ManuscriptRawObservation Require Annotation.
From ObserverExpansion Require Import BankBounds.
From PTSrk.FiniteObservations Require ArithmeticEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation price:=ArithmeticEnvelope.price.
Definition observer z N:=AcceptedWindow.observation_width z(price N).
Definition costs N:=CostWindow.width(price N).
Lemma sufficient G R m O K z N (obs:derives G(ObservationProgram.model(observer z N)R m O))
 (cost:derives G(CostProgram.model(costs N)K)):derives G(ready R m(observer z N)O(costs N)K z N).
Proof. apply and_intro;[exact obs|apply and_intro;[exact cost|apply and_intro;[|apply reflexive]]].
 apply ArithmeticTermTowerBounds.monotone,BankBounds.raw_fit,reflexive. Qed.
Lemma syntax_fits G z N V (B:derives G(Le V z)):derives G(Le V(observer z N)).
Proof. eapply transitive;[apply WindowWrite.syntax,B|];eapply transitive;[apply BankBounds.raw_fit,reflexive|apply ArithmeticTermTowerBounds.increasing]. Qed.
Lemma cost_cap G k N (B:derives G(Le k N)):derives G(Le k(price N)).
Proof. eapply transitive;[exact B|apply Quadratic.identity]. Qed.
Lemma mass G R m X O Y T U K z N b q p (M:derives G(ready R m X O Y T z N))
 (old:derives G(CostProgram.model U K))(P:derives G(ask K U(fm b q p)))(cap:derives G(Le p N)):derives G(ask T Y(fm b q p)).
Proof. eapply(CostWindow.same_mass _ U K _ _ (price N));[exact old|exact(and_left _ _ _(and_right _ _ _ M))|
 exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ M)))|exact P|apply cost_cap,cap]. Qed.
Lemma unchanged G R m V H U K X O Y T z N b a E t q d p k (M:derives G(ready R m X O Y T z N))
 (old:derives G(ObservationProgram.model V R m H))(cost:derives G(CostProgram.model U K))(space:derives G(Le V X))
 (cap:derives G(Le k N))(P:derives G(accepted V H U K b a E t q d p k)):derives G(BoundedPair.result X O Y T b a E t q p k).
Proof. eapply BoundedPair.put;[apply and_intro|apply Quadratic.identity].
 - eapply Rows.copy;[exact space|exact old|exact(and_left _ _ _ M)|exact(and_left _ _ _ P)].
 - eapply(CostWindow.same_cost _ U K _ _ (price N));[exact cost|exact(and_left _ _ _(and_right _ _ _ M))|
   exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ M)))|exact(and_right _ _ _ P)|apply cost_cap,cap].
Qed.
Lemma annotation G R m V H U K X O Y T z N a E A A' b q d p k
 (M:derives G(ready R m X O Y T z N))(old:derives G(ObservationProgram.model V R m H))(cost:derives G(CostProgram.model U K))
 (space:derives G(Le V X))(shape:Rows.fits G z[a;E;binary TLam A' b])(cap:derives G(Le k N))
 (P:derives G(accepted V H U K true a E(binary TLam A b)q d p k)):
 derives G(BoundedPair.result X O Y T true a E(binary TLam A' b)q p k).
Proof.
 pose proof(and_right _ _ _ P) as W. pose proof(WindowWrite.fields _ _ _ _ _ _ _ _ _ cost W (cost_cap _ _ _ cap)) as F.
 pose (B:=AcceptedWindow.fields z(price N)).
 assert(fs:Rows.fits G B[a;E;binary TLam A' b;q;d]) by (cbn[Rows.fits];repeat split;first[exact tt|
   apply WindowWrite.syntax;first[exact(Rows.field_at _ _ _ 0 shape)|exact(Rows.field_at _ _ _ 1 shape)|exact(Rows.field_at _ _ _ 2 shape)]|
   apply WindowWrite.code;first[exact(Rows.field_at _ _ _ 0 F)|exact(Rows.field_at _ _ _ 1 F)]]).
 eapply BoundedPair.put;[apply and_intro|apply Quadratic.identity].
 - eapply Annotation.change_annotation;[exact old|exact(and_left _ _ _ M)|exact space|exact(and_left _ _ _ P)|].
   eapply transitive;[Rows.charge G B [a;E;binary TLam A' b;q;d] fs (invoke Tree[Var 0;Var 1;Var 2;Var 3;Var 4])|
    exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ M)))].
 - eapply(CostWindow.same_cost _ U K _ _ (price N));[exact cost|exact(and_left _ _ _(and_right _ _ _ M))|
   exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ M)))|exact W|apply cost_cap,cap].
Qed.
Print Assumptions unchanged.
Print Assumptions annotation.
