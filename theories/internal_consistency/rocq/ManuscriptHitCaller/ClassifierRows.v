(** Write an independently obtained classifier Code into the fixed induction
    table. Its input fields alone pay the new address. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptDeletionSeed Require Import SeedRows SeedProduct.
From ManuscriptErasureScope Require Six.
From ManuscriptUntaggedErasure Require ChurchScope.
From ManuscriptCompactGuards Require Guards.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma recover G p V H W R n t y(F:derives G(funded p))(d:derives G(Le n(base p)))(s:derives G(Le t(base p)))
 (M:derives G(model W R(Succ W)))(S:derives G(TypingProgram.model V R(Succ W)H))(row:derives G(erases V H n t y)):
 derives G(made p n t).
Proof.
 pose(fee:=available _ _ 290 ltac:(lia) F).
 apply(SeedRows.write _ _ _ _ y F d s).
 exact(Guards.code _ _ _ _ _ _ _ _ _ _ _ _ _ M S(dst _ _ F)(six _ _ F)fee fee d s row).
Qed.
Lemma sort_zero G p n(F:derives G(funded p))(d:derives G(Le n(base p)))(s:derives G(Le(sort(nc 0))(base p))):
 derives G(made p n(sort(nc 0))).
Proof.
 pose(digit:=ChurchScope.digit G(budget p)_ _(dst _ _ F)(room _ _ F)).
 apply(SeedRows.write _ _ _ _ (TypingProgram.universe(nc 3)) F d s).
 eapply Six.universe;[exact(six _ _ F)| |exact(room _ _ F)|exact(digit 0 ltac:(lia))|exact(digit 3 ltac:(lia))].
 assert(c0:derives G(Le(nc 0)(budget p)))by(exact(Workspace.pay G(nc 0)(fun _=>Zero)(base p)ltac:(vm_compute;lia)(fun _=>zero _ _))).
 assert(c3:derives G(Le(nc 3)(budget p)))by(exact(Workspace.pay G(nc 3)(fun _=>Zero)(base p)ltac:(vm_compute;lia)(fun _=>zero _ _))).
 SeedProduct.registers.
Qed.
