(** The two concrete Tree leaves of the structural contextual step walk. *)
From Stdlib Require Import List.
From ObserverExpansionRoots Require Import RootTables RootReceive.
From ObserverExpansionPriced Require PricedEndpoint.
From ObserverForwardCost Require Endpoint.
From ManuscriptCostedContext Require BoundedPair PaidContext Scratch.
From ManuscriptObservationCost Require Import Envelope.
From ManuscriptArithmeticTransport Require TraceActions.
From ObserverExpansion Require Rows BankBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation red A b u:=(binary TApp(binary TLam A b)u).
Local Abbreviation choose:=TraceActions.choose.

Theorem both G W R V H U K X O Y J z N dir a E A b u y q d p k
 (raw:derives G(model W R(Succ W)))(old:derives G(ObservationProgram.model V R(Succ W)H))
 (cm:derives G(CostProgram.model U K))(dest:derives G(ObservationProgram.model X R(Succ W)O))
 (dm:derives G(CostProgram.model Y J))(space:derives G(Le(Scratch.observer z N)X))(room:derives G(Le(Scratch.costs N)Y))
 (shape:Rows.fits G z[Succ W;a;E;red A b u;y])(cut:derives G(fact R(Succ W)Substitute[Zero;u;b;y]))
 (input:derives G(accepted V H U K true a E(choose dir(red A b u)y)q d p k))(cap:derives G(Le k N)):
 derives G(BoundedPair.result X O Y J true a E(choose dir y(red A b u))q p k).
Proof.
 assert(M:derives G(PaidContext.ready R(Succ W)X O Y J z N)).
 { apply and_intro;[exact dest|apply and_intro;[exact dm|apply and_intro;[|exact room]]].
   eapply transitive;[apply ArithmeticTermTowerBounds.monotone,BankBounds.raw_fit,reflexive|exact space]. }
 assert(F:derives G(funding R(Succ W)X O Y J z N a E(choose dir y(red A b u))k)).
 { apply fund;[exact M|exact space| |exact cap].
   destruct dir;cbn[Rows.fits choose];repeat split;first[exact tt|exact(Rows.field_at _ _ _ 0 shape)|
    exact(Rows.field_at _ _ _ 1 shape)|exact(Rows.field_at _ _ _ 2 shape)|exact(Rows.field_at _ _ _ 3 shape)|exact(Rows.field_at _ _ _ 4 shape)]. }
 destruct dir;cbn[choose] in input,F |- *.
 - pose(B:=weight_bounds _ _ _ true _ _ _ _ cm(and_right _ _ _ input)).
   pose(pos:=transitive _ _ _ _(and_left _ _ _(and_left _ _ _ B))(and_left _ _ _(and_right _ _ _ B))).
   pose(Aux:=PricedEndpoint.construct _ W R V H U K a E A b u y q d p k raw old cm cut input).
   exact(RootTables.inverse _ W R _ _ _ X O Y J z N a E A b u q p k F pos Aux).
 - pose(Aux:=ObserverForwardCost.Endpoint.construct _ W R V H U K a E A b u y q d p k raw old cm cut input).
   exact(RootTables.forward _ W R (ObserverContraction.Endpoint.width W V)
    (ObserverForwardCost.Endpoint.cost_width(ObserverContraction.Endpoint.width W V)k)
    X O Y J z N a E y q p k F Aux).
Qed.
Print Assumptions both.
