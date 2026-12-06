(** Reuse all three resident models. A binder changes the decoded depth,
    both transformed contexts, and their measured lookup contract. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalChild Require Bank.
From ManuscriptWholePair Require Schema Request.
From ManuscriptArithmeticDecoration Require TagPackets Storage.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation t:=Schema.trace.
Definition base w := it 256 w.
Definition resident (e v:env) n D E i := match i with
 | 6 => n | 7 => D | 8 => E | 21 => base(t e 0) | _=>v i end.
Lemma tags G W : le G(Storage.ceiling W)(base W).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (Storage.ceiling(Var 0)) G (fun _=>W) W (fun _=>reflexive G W))as b.
 rewrite TagPackets.ceiling_sub in b;eapply transitive;[exact b|].
 apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
Qed.
Theorem at_prefix G e c v d C n D E z
 (req:derives G(Request.inputs(t e)(e 1)c v))(fit:forall i,15<=i<21->le G(v i)(e 0))
 (tel:derives G(Bank.prefix(t e)(e 1)d C(resident e v n D E)))
 (terms:le G D(base(t e 0)))(grades:le G E(base(t e 0)))
 (low:le G(it 512(t e 0))z)(high:le G z(v 22)):
 Bank.ready G e d C(resident e v n D E)z.
Proof.
 pose(banks:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ req)))).
 pose(funds:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ req)))).
 pose(widths:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ funds)))).
 pose(six:=and_right _ _ _(and_right _ _ _ widths)).
 constructor;[exact tel|exact banks|apply tags|exact terms|exact grades|exact(and_left _ _ _ widths)|
 exact low|exact(transitive _ _ _ _ high(and_left _ _ _ six))|exact(transitive _ _ _ _ high(and_right _ _ _ six))|].
 intros i inside;do 15(destruct i as [|i];[lia|]).
 do 6 (destruct i as [|i];[apply fit;lia|]);lia.
Qed.
Theorem same_depth G e c v z
 (req:derives G(Request.inputs(t e)(e 1)c v))(fit:forall i,15<=i<21->le G(v i)(e 0))
 (terms:le G(v 7)(base(t e 0)))(grades:le G(v 8)(base(t e 0)))
 (low:le G(it 512(t e 0))z)(high:le G z(v 22)):
 Bank.ready G e(v 0)(v 1)(resident e v(v 6)(v 7)(v 8))z.
Proof.
 apply(at_prefix G e c v _ _ _ _ _ z req fit);try assumption.
 exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ req))).
Qed.
Print Assumptions at_prefix.
Print Assumptions same_depth.
