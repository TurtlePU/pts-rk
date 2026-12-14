(** Reflexivity uses the fixed raw service of the two selected endpoints.
    Only the six-rule table storing their reflexive equation is fresh. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Family.
From ManuscriptUntaggedEquality Require LogicalCases StagePacket StagePrices ProductStep.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Theorem reflexive G e z n x (T:derives G(tables e)) (rw:derives G(Le(e 2)z))
 (rc:derives G(Le(e 3)z))(sw:derives G(Le(e 4)z)):
 derives G(StagePacket.packet e (it StagePrices.storage z) n x x).
Proof.
 eapply (Supply.open_one Supply.typing G (Workspace.price(e 4)) (e 2)(e 3)).
 intros J f m H cap six. rewrite StagePacket.packet_ren,ArithmeticTermTowerBounds.iterate_rename.
 pose proof(m _ T)as tables';rewrite tables_ren in tables'.
 rewrite LogicalCases.fee_ren in six,cap.
 pose (v:=rn f z). pose (w:=Workspace.price(rn f(e 4))).
 pose (a:=fun i=>nth i [rn f(e 2);rn f(e 3);w;H] Zero).
 pose (within:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 J _ _ (m _ sw))
    (ArithmeticTermTowerBounds.height_monotone 256 StagePrices.result ltac:(vm_compute;lia) J v)).
 pose (base:=ArithmeticTermTowerBounds.increasing StagePrices.storage J v).
 apply (StagePacket.put J _ a).
 - intros [|[|[|[|i]]]] ok;cbn [a nth];try lia.
   + exact (transitive _ _ _ _ (m _ rw) base).
   + exact (transitive _ _ _ _ (m _ rc) base).
   + exact (transitive _ _ _ _ within (ArithmeticTermTowerBounds.height_monotone StagePrices.result StagePrices.storage ltac:(vm_compute;lia) J v)).
   + exact (transitive _ _ _ _ cap (StagePrices.table_fits J v w within)).
 - apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ tables'))|].
   apply and_intro;[exact six|].
   exact (LogicalCases.reflexive J (act f e) w H (rn f n)(rn f x) tables' six (reflexive _ _)).
Qed.
Print Assumptions reflexive.
