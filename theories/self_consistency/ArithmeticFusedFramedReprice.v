(** Changing the price of an observation uses the allowance of its original
    observer. The same insertion, lookup rows and paths witness both readings. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths
 ArithmeticFusedGradedPaths ArithmeticFusedPathClosure ArithmeticFusedIndexedSlots ArithmeticFusedResidualObservation
 ArithmeticFusedFramedTerminalProduct ArithmeticFusedPrepaidTerminalLift.
Module ArithmeticFusedFramedReprice.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module T:=ArithmeticFusedFramedTerminalProduct.ArithmeticFusedFramedTerminalProduct.
Module S0:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Local Abbreviation box:=ArithmeticFusedInsertionPaths.box.
Local Abbreviation limit:=ArithmeticFusedInsertionPaths.limit.
Definition possible G Q pr seed g n D t B d I k Y y V (room:derives G (W.room Q))
 (ask:derives G (P.possible (T.at_price Q pr) seed g n D t B d I k Y y V)):
 derives G (P.possible Q seed g n D t B d I k Y y V).
Proof.
 destruct Q as [q root reach price].
 pose proof (and_left _ _ _ ask) as scoped.
 pose proof (and_left _ _ _ scoped) as edge.
 apply and_intro;[|exact (and_right _ _ _ ask)].
 apply and_intro;[|exact (and_right _ _ _ scoped)].
 apply and_intro;[|exact (and_right _ _ _ edge)].
 exact (ArithmeticFusedPrepaidTerminalLift.reprice _ (W.Parameters q root reach pr) price _ _ _ _ _ _ (and_left _ _ _ edge) room).
Defined.
Definition closed G Q pr seed g U (room:derives G (W.room Q)) (old:derives G (P.closed Q seed g U)):
 derives G (P.closed (T.at_price Q pr) seed g U).
Proof.
 pose proof (push 11 (box Q) G _ old) as row;unfold raise in row;rewrite P.closed_ren in row.
 pose proof (push 11 (box Q) G _ room) as rm;unfold raise in rm;rewrite W.room_ren in rm.
 apply introduce,imp_intro,imp_intro,imp_intro.
 eapply (P.apply_rule _ (W.up0 11 Q) (up 11 seed) (up 11 g) (up 11 U)
  (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [do 3 apply under;exact row|do 2 apply under;apply here| |apply here].
 eapply (possible _ _ (up 11 pr));[do 3 apply under;exact rm|apply under,here].
Defined.
Definition path G Q pr seed g x y (room:derives G (W.room Q)) (h:derives G (P.path (T.at_price Q pr) seed g x y)):
 derives G (P.path Q seed g x y).
Proof.
 eapply ArithmeticFusedPathClosure.weaken;[exact h|].
 intros J f mv U fit old;rewrite !P.closure_ren,!P.closure_inst in old |- *.
 rewrite T.price_ren. apply closed;[pose proof (mv _ room) as rm;unfold raise in rm;rewrite W.room_ren in rm;exact rm|exact old].
Defined.
Definition terminal G Q pr a n D t B (room:derives G (W.room Q)) (h:derives G (O.terminal Q a n D t B)):
 derives G (O.terminal (T.at_price Q pr) a n D t B).
Proof.
 pose proof (push 1 (W.reach Q) G _ h) as obs;unfold raise in obs;rewrite O.terminal_ren in obs.
 pose proof (push 1 (W.reach Q) G _ room) as rm;unfold raise in rm;rewrite W.room_ren in rm.
 apply introduce,imp_intro.
 eapply (T.reprice_all _ (O.window (W.up0 1 Q) (Var 0)) (up 1 pr));[apply under;exact rm|].
 eapply (O.select _ (W.up0 1 Q) (up 1 a));[apply under;exact obs|apply here].
Defined.
Definition validity G Q pr seed g x (room:derives G (W.room Q)) (old:derives G (O.validity Q seed g x)):
 derives G (O.validity (T.at_price Q pr) seed g x).
Proof.
 pose proof (push 5 (limit Q) G _ old) as obs;unfold raise in obs;rewrite O.validity_ren in obs.
 pose proof (push 5 (limit Q) G _ room) as rm;unfold raise in rm;rewrite W.room_ren in rm.
 apply introduce,imp_intro;eapply (terminal _ (W.up0 5 Q) (up 5 pr));[apply under;exact rm|].
 eapply O.observe;[apply under;exact obs|eapply (path _ _ (up 5 pr));[apply under;exact rm|apply here]].
Defined.
Definition slots G K H Q pr seed g k C n D E (room:derives G (W.room Q))
 (old:derives G (S0.slots K H Q seed g k C n D E)):
 derives G (S0.slots K H (T.at_price Q pr) seed g k C n D E).
Proof.
 apply S0.introduce;intros J f mv i A y B bound lk value class.
 pose proof (mv _ old) as slots0;rewrite S0.slots_ren in slots0.
 pose proof (mv _ room) as rm;rewrite W.room_ren in rm.
 rewrite T.price_ren;unfold S0.result.
 eapply validity;[exact rm|exact (S0.use _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ slots0 bound lk value class)].
Defined.
End ArithmeticFusedFramedReprice.
Print Assumptions ArithmeticFusedFramedReprice.validity.
Print Assumptions ArithmeticFusedFramedReprice.slots.
