(** Receiver, original input bank, and the physical pass have independent
    widths. The operand and operator typing rows below stay in their
    original input bank during induction. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveRouting Require Export HitTyping.
From ManuscriptPositiveDescent Require Import Nodes.
From ManuscriptDegreeDescent Require Import DegreeCaps.
From ManuscriptArithmeticPass Require DegreeProgram Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptRoundPropagation Require Bank.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticSuccessorDeductions ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Section Projections.
Context G (e:env)(M:derives G(models e)).
Local Definition dst:=L _ _ _ M.
Local Definition src:=L _ _ _(R _ _ _ M).
Local Definition widths':=R _ _ _(R _ _ _ M).
Definition ready:=L _ _ _ dst.
Definition dest_pass:=L _ _ _(R _ _ _ dst).
Definition dest_typing:=L _ _ _(R _ _ _(R _ _ _ dst)).
Definition dest_labels:=L _ _ _(R _ _ _(R _ _ _(R _ _ _ dst))).
Definition old_raw:=L _ _ _ src.
Definition old_typing:=L _ _ _(R _ _ _ src).
Definition old_labels:=L _ _ _(R _ _ _(R _ _ _ src)).
Definition phy_raw:=L _ _ _(R _ _ _(R _ _ _(R _ _ _ src))).
Definition phy_pass:=R _ _ _(R _ _ _(R _ _ _(R _ _ _ src))).
Definition store_le:=L _ _ _(R _ _ _(R _ _ _(R _ _ _ widths'))).
Definition service_le:=R _ _ _(R _ _ _(R _ _ _(R _ _ _ widths'))).
Definition raw:=L _ _ _(R _ _ _ ready).
Definition receiver_space:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 2))(R _ _ _(R _ _ _(R _ _ _ ready))).
Definition six_space:=transitive _ _ _ _ (L _ _ _(R _ _ _ widths'))(L _ _ _(R _ _ _(R _ _ _(R _ _ _(R _ _ _ dst))))).
Definition label_space:=transitive _ _ _ _ (L _ _ _(R _ _ _(R _ _ _ widths')))(R _ _ _(R _ _ _(R _ _ _(R _ _ _(R _ _ _ dst))))).
Lemma original op xs (row:derives G(fact(e 11)(Succ(e 10))op xs)):derives G(fact(e 3)(Succ(e 2))op xs).
Proof. exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (L _ _ _ widths') old_raw raw row). Qed.
Lemma copied op xs (row:derives G(fact(e 17)(Succ(e 16))op xs)):derives G(fact(e 5)(Succ(e 2))op xs).
Proof. eapply(Bank.copy_fact _ DegreeProgram.program);[exact store_le|apply ArithmeticSuccessorDeductions.successor_monotone,service_le|
 exact(ArithmeticModelCarrier.original_included _ _ _ _ _ service_le phy_raw raw)|exact phy_pass|exact dest_pass|exact row]. Qed.
End Projections.
Lemma field G e op xs j(M:derives G(models e))(p:derives G(fact(e 17)(Succ(e 16))op xs)):
 derives G(Le(nth j xs Zero)(e 2)).
Proof. exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ j p)(store_le _ _ M)). Qed.
