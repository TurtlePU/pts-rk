(** Lookup names both output terms; its checker bill omits the independent
    shift-generation table used for general weakening. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptStandaloneWeak Require Input Site Allocate.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition donor W V:=Allocate.width(Workspace.price(Workspace.price W))V.
Definition bill W V h:=ArithmeticScopeCarrier.scope_limit(StagePrice.cost(donor W V)h).
Definition cap dh h:=Add(Succ dh)h.
Definition levels:=ArithmeticTermTowerBounds.height(bill(Var 0)(Var 1)(cap(Var 2)(Var 3))).
Eval vm_compute in levels.
Lemma four_blocks:levels<=3256.
Proof. vm_compute;lia. Qed.
Lemma price G W V dh h q (w:le G W q)(v:le G V q)(d:le G dh q)(p:le G h q):
 le G(bill W V(cap dh h))(it levels q).
Proof.
 exact(ArithmeticTermTowerBounds.expression_bound (bill(Var 0)(Var 1)(cap(Var 2)(Var 3))) G
 (fun i=>match i with 0=>W|1=>V|2=>dh|_=>h end)q ltac:(intros [|[|[|i]]];first[exact w|exact v|exact d|exact p])).
Qed.
Lemma paid G W R V H a q z (D:Input.source G W R V H a)
 (w:le G W q)(v:le G V q)(fee:le G(it levels q)z):le G(bill W V(Site.height a))z.
Proof.
 eapply transitive;[apply(price G W V(a 8)(a 12)q w v)|exact fee].
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(Input.charged D))v).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(Input.measured D))v).
Qed.
Print Assumptions price.
