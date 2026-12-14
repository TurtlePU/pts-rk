(** Pay a child request in the three resident tables from the two
    context accounts. The decoded depth comes from the child's real prefix. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalChild Require Bank Receiver Endpoint.
From ManuscriptFinalWalk Require Telescope.
From ManuscriptWholePair Require Schema Request.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Formation.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation t:=Schema.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Theorem from_account G e c v d C n D E z
 (world:Schema.world G e)(req:derives G(Request.inputs(t e)(e 1)c v))
 (codes:forall i,15<=i<21->le G(v i)(e 0))
 (tel:derives G(ManuscriptFinalChild.Bank.prefix(t e)(e 1)d C(Receiver.resident e v n D E)))
 (account:derives G(Telescope.account(t e 0)n D E))
 (low:le G(it 512(t e 0))z)(high:le G z(v 22)):
 ManuscriptFinalChild.Bank.ready G e d C(Receiver.resident e v n D E)z.
Proof.
 pose(facts:=Agreement.entry _ _ _ world).
 pose(source:=Formation.original_width _ _ _ (and_left _ _ _ facts)(and_left _ _ _(and_right _ _ _(and_right _ _ _ facts)))).
 pose(depth:=transitive _ _ _ _ (Payment.within _ _ _ _ _ 1(and_left _ _ _ tel))source).
 destruct(Telescope.funds _ _ _ _ _ account depth)as [ds es].
 pose(limit:=transitive _ _ _ _ (Telescope.ceiling_bound G(t e 0))(ArithmeticTermTowerBounds.height_monotone 128 256 ltac:(lia) G(t e 0))).
 exact(Receiver.at_prefix G e c v d C n D E z req codes tel
   (transitive _ _ _ _ ds limit)(transitive _ _ _ _ es limit)low high).
Qed.
Print Assumptions from_account.
