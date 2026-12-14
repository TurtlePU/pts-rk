(** Allocated symmetry, application and abstraction steps over the two
    selected erasures. Abstraction uses the body child at successor depth. *)
From Stdlib Require Import Lia.
From ManuscriptUntaggedEquality Require Import Family.
From ManuscriptUntaggedEquality Require SmallReceiver StagePacket StagePrices ProductStep Congruence LogicalCases.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn := rename_term.
Local Abbreviation P := StagePacket.packet.
Local Abbreviation bill := SmallReceiver.budget.
Local Abbreviation ap := (binary TApp).
Local Abbreviation lam := (binary TLam).

Theorem reverse G e z n x y (wide : derives G (Le (e 4) z)) (old : derives G (P e z n x y)) :
 derives G (P e (bill z) n y x).
Proof.
 apply SmallReceiver.run; intros J f R H m F. pose proof (m _ old) as D;rewrite StagePacket.packet_ren in D.
 pose (child := SmallReceiver.borrow J _ _ _ _ _ _ _ F D).
 pose (larger := SmallReceiver.retain J _ _ _ _ _ _ _ F child).
 pose (space := ArithmeticTermTowerBounds.height_monotone 256 StagePrices.abstraction ltac:(vm_compute;lia) J (rn f z)).
 apply (ProductStep.own J _ _ _ (Workspace.price (rn f z))).
 eapply LogicalCases.reverse; [exact (SmallReceiver.big _ _ _ _ F)|exact (m _ wide)|exact space|exact larger].
Qed.

Theorem application G e z n x x' y y' (T : derives G (tables e)) (wide : derives G (Le (e 2) z))
 (op : derives G (P e z n x x')) (arg : derives G (P e z n y y')) :
 derives G (P e (bill z) n (ap x y) (ap x' y')).
Proof.
 apply SmallReceiver.run; intros J f R H m F. rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof (m _ op) as O; pose proof (m _ arg) as A; rewrite StagePacket.packet_ren in O,A.
 pose proof (m _ T) as M; rewrite tables_ren in M.
 pose (v := rn f z). pose (src := SmallReceiver.little _ _ _ _ F). pose (dst := SmallReceiver.big _ _ _ _ F).
 pose (rw := transitive _ _ _ _ (m _ wide) (ArithmeticTermTowerBounds.increasing 512 J v)).
 eapply ProductStep.own; eapply (Congruence.applications J _ v (H 0) (SmallReceiver.width v) (H 1)
   (SmallReceiver.raw v) R _ _ _ _ _ v v).
 - exact M.
 - exact src.
 - exact dst.
 - exact (SmallReceiver.original _ _ _ _ F).
 - exact rw.
 - exact (StagePrices.local_price J false StagePrices.variable v).
 - exact (StagePrices.local_price J true StagePrices.variable v).
 - exact (SmallReceiver.borrow _ _ _ _ _ _ _ _ F O).
 - exact (SmallReceiver.borrow _ _ _ _ _ _ _ _ F A).
Qed.

Theorem abstraction G e z n x x' y y' (T : derives G (tables e)) (wide : derives G (Le (e 2) z))
 (body : derives G (P e z (Succ n) y y')) :
 derives G (P e (bill z) n (lam x y) (lam x' y')).
Proof.
 apply SmallReceiver.run; intros J f R H m F. rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof (m _ body) as D; rewrite StagePacket.packet_ren in D.
 pose proof (m _ T) as M; rewrite tables_ren in M.
 pose (v := rn f z).
 eapply ProductStep.own; eapply (Congruence.abstractions J _ v (H 0) (SmallReceiver.width v) (H 1)
   (SmallReceiver.raw v) R _ _ _ _ _ v).
 - exact M.
 - exact (SmallReceiver.little _ _ _ _ F).
 - exact (SmallReceiver.big _ _ _ _ F).
 - exact (SmallReceiver.original _ _ _ _ F).
 - exact (transitive _ _ _ _ (m _ wide) (ArithmeticTermTowerBounds.increasing 512 J v)).
 - exact (StagePrices.local_price J false StagePrices.binder v).
 - exact (StagePrices.local_price J true StagePrices.binder v).
 - exact (SmallReceiver.borrow _ _ _ _ _ _ _ _ F D).
Qed.
Print Assumptions application.
Print Assumptions abstraction.
