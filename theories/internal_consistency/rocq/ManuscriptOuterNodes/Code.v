(** Recover the full lambda's erasure at the output already named by the
    selected child. The private erasure model can exceed the receiver. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticCallArguments.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptDeletionSeed Require SeedTyping.
From ManuscriptCompactGuards Require Guards.
From ManuscriptOuterNodes Require ErasedLambda.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Theorem literal G W R V H B n D E c A t T g y
 (orig:derives G(raw W R))(joint:derives G(six V H W R))
 (typing:derives G(typed V H n D E c(lam A t)T g))(body:derives G(erases V H(Succ n)t y))
 (wu:le G(Guards.width B)W)(wx:le G(Guards.width B)V)(depth:le G n B)(full:le G(lam A t)B):
 derives G(erases V H n(lam A t)(lam dummy y)).
Proof.
 eapply(SeedTyping.from_typing _ _ _ _ _ _ _ _ _ _ _ _ _ orig joint typing).
 intros J f mv P L out src ty fee code.
 pose proof(mv _ orig)as raw';rewrite model_rename in raw'.
 pose proof(mv _ joint)as joint';rewrite model_ren in joint'.
 pose proof(mv _ body)as body';rewrite erases_ren in body'.
 pose proof(mv _ wu)as rw;pose proof(mv _ wx)as sw;cbn [rename_formula]in rw,sw;
 unfold Guards.width in rw,sw;rewrite ArithmeticTermTowerBounds.iterate_rename in rw,sw.
 pose(copy:=Guards.code J _ _ _ _ _ _ _ _ (rn f B)(rn f n)(rn f(lam A t))out src ty raw' joint' rw sw(mv _ depth)(mv _ full)code).
 unfold lam in copy;rewrite ArithmeticBinaryConstructors.binary_rename in copy.
 pose(shape:=ErasedLambda.lambda_value _ _ _ _ _ _ _ _ _ _ joint' raw' copy body').
 rewrite erases_ren;unfold lam;rewrite !ArithmeticBinaryConstructors.binary_rename.
 exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(symmetry _ _ _ shape)copy).
Qed.
Print Assumptions literal.
