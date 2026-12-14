(** Eliminate the actual bounded witness pairs and actual shifted frame
    inside any larger arithmetic deduction. The continuation receives the
    renaming that transports each earlier local fact into the witness scope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedReplacementSyntax ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameRules ArithmeticFusedZeroFrameOpening ArithmeticBinaryConstructors.
Module ArithmeticFusedZeroFrameWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions.ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameRules.ArithmeticFusedZeroFrameRules.
Definition move G K f:=forall X,derives G X->derives K (rename_formula f X).
Definition raised n V G A:move G (A::context n V G) (fun i=>n+i).
Proof. intros X H;apply under;exact (push n V G _ H). Defined.
Definition ready_at G K f (m:move G K f) F (M:ready G F):ready K (rename_family f F).
Proof. intro r;rewrite <-guard_rename;apply m,M. Defined.
Lemma point_ren F v k C t A u V f:rename_formula f (here_point F v k C t A u V)=here_point (rename_family f F)
 (fun i=>rename_term f (v i)) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold here_point,ArithmeticFusedZeroTypedApplication.point;rewrite ArithmeticTypedReplacementSyntax.point_rename;reflexivity. Qed.
Lemma result_ren F k C t A n D E f:rename_formula f (result F k C t A n D E)=result (rename_family f F)
 (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A) (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold result;rewrite ArithmeticTypedReplacementSyntax.result_rename,width_ren;reflexivity. Qed.
Definition pair G F v k C t A B (H:derives G (result F k C t A (v 12) (v 13) (v 14)))
 (step:forall K f,move G K f->forall u V,derives K (here_point (rename_family f F) (fun i=>rename_term f (v i))
 (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A) u V)->derives K (rename_formula f B)):
 derives G B.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;
 eapply (step _ (fun i=>2+i) (raised 2 (width F) G _) (Var 1) (Var 0));apply here.
Defined.
Definition frame G F k C A n D E X B (H:derives G (ArithmeticFusedZeroFrameLift.lifted F k C A n D E X))
 (step:forall K f,move G K f->forall z:nat->term,
 (forall i,i<13->derives K (Le (z i) (box (rename_family f F))))->
 derives K (ArithmeticFusedZeroFrameLift.at_child (rename_family f F) z (rename_term f k) (rename_term f C) (rename_term f A)
 (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f X))->derives K (rename_formula f B)):
 derives G B.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;
 eapply (step _ (fun i=>13+i) (raised 13 (box F) G _) Var).
 - intros i Hi;apply under;exact (ArithmeticClauseAssignments.variable_bound 13 (box F) G i Hi).
 - apply here.
Defined.
End ArithmeticFusedZeroFrameWitnesses.
Print Assumptions ArithmeticFusedZeroFrameWitnesses.pair.
Print Assumptions ArithmeticFusedZeroFrameWitnesses.frame.
