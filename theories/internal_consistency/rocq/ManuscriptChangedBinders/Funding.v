From Stdlib Require Import Lia PeanoNat.
From ManuscriptMeasuredRebase Require Price.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptMeasuredCongruence Require Bank.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition source z:=it 512 z.
Definition middle z:=it (512+2442+2442)z.
Lemma source_ren z f:rename_term f(source z)=source(rename_term f z).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma middle_ren z f:rename_term f(middle z)=middle(rename_term f z).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma boards G z cap (h:le G cap z):
 le G(Planning.allowance(Price.first(source z)cap)cap)(middle z).
Proof.
 pose(a:=fun i=>match i with O=>source z|_=>cap end).
 pose(sm:=ArithmeticTermTowerBounds.increasing 512 G z).
 assert(fit:forall i,le G(a i)(source z))by(intros [|i];[apply reflexive|exact(transitive _ _ _ _ h sm)]).
 pose(f:=transitive _ _ _ _ (ArithmeticTermTowerBounds.expression_bound(Price.first(Var 0)(Var 1))G a(source z)fit)
  (ArithmeticTermTowerBounds.height_monotone _ _ Price.first_fits G(source z))).
 pose(c:=transitive _ _ _ _ h(transitive _ _ _ _ sm(ArithmeticTermTowerBounds.increasing 2442 G(source z)))).
 unfold middle;rewrite !ArithmeticTermTowerBounds.iterate_add.
 exact(Planning.fee _ _ _ _ f c).
Qed.
Lemma field_room G z:le G(Workspace.price(source z))(middle z).
Proof. unfold middle,source,Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;apply Nat.leb_le;reflexivity. Qed.
Lemma final G z out (budget:le G(it 8140 z)out):le G(Bank.bill(middle z))out.
Proof. eapply transitive;[apply Bank.fees|]. eapply transitive;[|exact budget].
 unfold middle;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;apply Nat.leb_le;reflexivity. Qed.
Print Assumptions boards.
Print Assumptions final.
