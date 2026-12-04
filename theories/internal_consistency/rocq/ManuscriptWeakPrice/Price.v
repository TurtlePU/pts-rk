(** Bills of the literal allocated weakening endpoint, including both preparation
    tables.  The raw and depth inputs can have different widths. *)
From SourceInduction Require Import SourceLengths.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticExponentLaws.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptFormationOperator Require Staged.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFundedBoard Require Board.
From ManuscriptStandaloneWeak Require Endpoint Output Site Input.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G a b:=(derives G(Le a b)).
Definition receipt W V c:=StagePrice.cost(Endpoint.source_width W V)c.
Definition scoped W V c:=ArithmeticScopeCarrier.scope_limit(receipt W V c).
Definition side W:=Output.limit(Endpoint.checker W).
Definition receipt_levels:=ArithmeticTermTowerBounds.height(receipt(Var 0)(Var 1)(Var 2)).
Definition scope_levels:=ArithmeticTermTowerBounds.height(scoped(Var 0)(Var 1)(Var 2)).
Definition shift_levels:=ArithmeticTermTowerBounds.height(side(Var 0)).
Eval vm_compute in (receipt_levels,scope_levels,shift_levels).
Definition inputs (W V d h:term) i:=match i with 0=>W|1=>V|2=>d|_=>h end.
Definition cap d h:=Add(Succ d)h.
Lemma fits G W V d h x (w:le G W x)(v:le G V x)(dec:le G d x)(chosen:le G h x):
 le G(scoped W V(cap d h))(it scope_levels x).
Proof.
 exact(ArithmeticTermTowerBounds.expression_bound (scoped(Var 0)(Var 1)(cap(Var 2)(Var 3))) G(inputs W V d h)x
  ltac:(intros [|[|[|i]]];first[exact w|exact v|exact dec|exact chosen])).
Qed.
Lemma from_source G W R V H a x (src:Input.source G W R V H a)(w:le G W x)(v:le G V x):
 le G(scoped W V(Site.height a))(it scope_levels x).
Proof.
 apply fits;first[exact w|exact v|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(Input.charged src))v)|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(Input.measured src))v)].
Qed.
Lemma shift_fits G W x (w:le G W x):le G(side W)(it shift_levels x).
Proof. exact(ArithmeticTermTowerBounds.expression_bound (side(Var 0)) G(fun _=>W)x(fun _=>w)). Qed.
(** This lower bound concerns the allocated carrier, even before taking its scope. *)
Lemma receiver_floor G W V c:le G(it 3328 W)(Board.V(Endpoint.source_width W V)c).
Proof.
 pose(t:=Endpoint.source_width W V).
 pose(small:=ArithmeticTermTowerBounds.monotone 256 G _ _ (ArithmeticAdditionCancellation.extend_right G (it 768 W) V)).
 pose(raw:=ArithmeticTermTowerBounds.monotone 2048 G (it 1024 W)t small).
 assert(floor:le G(it 2048 t)(Board.Q t c))by exact(ArithmeticAdditionCancellation.extend_right _ _ _).
 exact(ArithmeticTermTowerBounds.monotone 256 G _ _ (transitive _ _ _ _ raw floor)).
Qed.
Lemma exceeds_three G W V c:le G(Succ(it 2442 W))(receipt W V c).
Proof.
 eapply transitive;[apply ArithmeticExponentLaws.lower|].
 eapply transitive;[exact(ArithmeticTermTowerBounds.height_monotone 2443 3328 ltac:(lia) G W)|].
 eapply transitive;[apply receiver_floor|apply Staged.store_floor].
Qed.
Print Assumptions fits.
Print Assumptions from_source.
Print Assumptions shift_fits.
Print Assumptions receiver_floor.
Print Assumptions exceeds_three.
