(** A validity proof at the largest funded binder grade also covers every
    smaller grade. The terminal insertion is independent of this grade;
    it is the retained path to the terminal query that has fewer edges. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticBoundedClauseSyntax
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths ArithmeticFusedPathClosure
 ArithmeticFusedGradedPaths ArithmeticFusedBinderAllowance ArithmeticFusedResidualObservation ArithmeticFusedCapturedSlots.
Module ArithmeticFusedTerminalProductGrades.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module A:=ArithmeticFusedBinderAllowance.ArithmeticFusedBinderAllowance.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module C:=ArithmeticFusedCapturedSlots.ArithmeticFusedCapturedSlots.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation limit:=ArithmeticFusedInsertionPaths.limit.
Local Abbreviation box:=ArithmeticFusedInsertionPaths.box.

Definition closed G Q seed g h U (grade:derives G (Le g h)) (large:derives G (P.closed Q seed h U)):
 derives G (P.closed Q seed g U).
Proof.
 pose proof (push 11 (box Q) G _ grade) as le.
 pose proof (push 11 (box Q) G _ large) as cc;unfold raise in cc;rewrite P.closed_ren in cc.
 apply introduce,imp_intro,imp_intro,imp_intro.
 eapply (P.apply_rule _ (W.up0 11 Q) (up 11 seed) (up 11 h) (up 11 U)
   (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [do 3 apply under;exact cc|do 2 apply under;apply here| |apply here].
 apply and_intro;[eapply and_left;apply under,here|].
 eapply transitive;[eapply and_right;apply under,here|].
 apply A.cap_monotone;do 3 apply under;exact le.
Defined.
Definition path G Q seed g h x y (grade:derives G (Le g h)) (small:derives G (P.path Q seed g x y)):
 derives G (P.path Q seed h x y).
Proof.
 eapply ArithmeticFusedPathClosure.weaken;[exact small|].
 intros J f mv U fit old. rewrite !P.closure_ren,!P.closure_inst in old |- *.
 exact (closed _ _ _ _ _ _ (mv _ grade) old).
Defined.
Definition validity G Q seed g h x (grade:derives G (Le g h)) (large:derives G (O.validity Q seed h x)):
 derives G (O.validity Q seed g x).
Proof.
 pose proof (push 5 (limit Q) G _ grade) as le.
 pose proof (push 5 (limit Q) G _ large) as vv;unfold raise in vv;rewrite O.validity_ren in vv.
 apply introduce,imp_intro;eapply O.observe;[apply under;exact vv|eapply path;[apply under;exact le|apply here]].
Defined.
Definition slots G K J Q seed g h n D E (grade:derives G (Le g h))
 (large:derives G (C.slots K J Q seed h n D E)):derives G (C.slots K J Q seed g n D E).
Proof.
 pose proof (push 3 (C.box K J) G _ grade) as le.
 pose proof (push 3 (C.box K J) G _ large) as ss;unfold raise in ss;rewrite C.slots_ren in ss.
 apply introduce,imp_intro,imp_intro;eapply validity;[do 2 apply under;exact le|].
 eapply (C.use _ (up_parameters 3 K) (up_parameters 3 J) (W.up0 3 Q) (up 3 seed) (up 3 h)
   (up 3 n) (up 3 D) (up 3 E) (Var 2));[do 2 apply under;exact ss|apply under,here|apply here].
Defined.
End ArithmeticFusedTerminalProductGrades.
Print Assumptions ArithmeticFusedTerminalProductGrades.path.
Print Assumptions ArithmeticFusedTerminalProductGrades.validity.
Print Assumptions ArithmeticFusedTerminalProductGrades.slots.
