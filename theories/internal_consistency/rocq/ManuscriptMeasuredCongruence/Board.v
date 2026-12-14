From Stdlib Require Import List Lia.
From ManuscriptMeasuredCongruence Require Bank.
From ManuscriptFormationOperator Require Tiles Side Staged.
From ManuscriptFormationGraph Require CutCollect CutState.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticIteratedEnvironmentBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation px:=Workspace.price.
Record world G (e:env) z out : Type:=World {
 tables:derives G(Bank.ready e);loc:le G z(e 7);clock:le G z(e 8);
 inner:term; fee:le G(ArithmeticScopeCarrier.scope_limit inner)out;
 fits:forall i,i<4->le G(nth i[e 5;e 6;e 3;e 4]Zero)inner
}.
Arguments tables {_ _ _ _} _.
Arguments loc {_ _ _ _} _.
Arguments clock {_ _ _ _} _.
Arguments inner {_ _ _ _} _.
Arguments fee {_ _ _ _} _.
Arguments fits {_ _ _ _} _.
Lemma move G J f e z out (m:mv G J f)(D:world G e z out):world J(act f e)(rn f z)(rn f out).
Proof.
 refine(World _ _ _ _ _ (m _ (loc D))(m _ (clock D))(rn f(inner D)) _ _).
 - rewrite <-CutCollect.available_ren;exact(m _ (tables D)).
 - pose proof(m _ (fee D))as b;cbn [rename_formula]in b;rewrite ArithmeticScopeCarrier.scope_limit_rename in b;exact b.
 - intros [|[|[|[|i]]]] hi;try lia;first[exact(m _ (fits D 0 ltac:(lia)))|exact(m _ (fits D 1 ltac:(lia)))|
 exact(m _ (fits D 2 ltac:(lia)))|exact(m _ (fits D 3 ltac:(lia)))].
Qed.
Definition raw G e z out (D:world G e z out):=and_left _ _ _(tables D).
Definition rawroom G e z out (D:world G e z out):le G(px z)(e 5):=
 transitive _ _ _ _(ArithmeticTermTowerBounds.monotone 256 _ _ _ (loc D))
 (and_left _ _ _(and_right _ _ _(and_right _ _ _(tables D)))).
Lemma input G e z out (D:world G e z out):Bank.inputs G e z.
Proof.
 pose(a:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G z)(rawroom _ _ _ _ D)).
 exact((loc D,a),transitive _ _ _ _ a(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(e 5))
  (and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(tables D))))))).
Qed.
Theorem save G e z out j h (D:world G e z out)(row:derives G(CutState.answer e j h)):
 derives G(Side.saved out j h).
Proof. exact(Bank.publish _ _ _ _ _ _ (tables D)(fee D)(fits D)row). Qed.
Lemma bill_ren z f:rn f(Bank.bill z)=Bank.bill(rn f z).
Proof. unfold Bank.bill,Bank.inner,Bank.dim,Bank.raw,Workspace.price,ArithmeticFiniteSetActions.capacity;
 rewrite ArithmeticScopeCarrier.scope_limit_rename;cbn [rename_term];rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Theorem allocate G z out Z (space:le G(Bank.bill z)out)
 (use:forall J f,mv G J f->forall e,world J e(rn f z)(rn f out)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Tiles.open_tables G (Bank.raw z)(Bank.dim z)Zero Z);intros J f m S H K sb hb data.
 unfold Bank.dim,Bank.raw,Workspace.price in sb,hb,data;rewrite !ArithmeticTermTowerBounds.iterate_rename in sb,hb,data.
 set(v:=rn f z). set(e:=Bank.regs v S H).
 pose(qv:=ArithmeticTermTowerBounds.increasing 256 J(Bank.raw v)).
 pose(lim:=Staged.store_floor J(Bank.dim v)).
 apply(use J f m e);refine(World _ _ _ _ (Bank.models _ _ _ _ (and_left _ _ _ data)(and_left _ _ _(and_right _ _ _ data)))
  (reflexive _ _)(reflexive _ _)(Bank.inner v) _ _).
 - pose proof(m _ space)as bill;cbn [rename_formula]in bill;rewrite bill_ren in bill;exact bill.
 - intros [|[|[|[|i]]]] hi;try lia;first[exact lim|exact hb|exact(transitive _ _ _ _ qv lim)|
  exact(transitive _ _ _ _ sb(ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ qv))].
Qed.
Print Assumptions allocate.
