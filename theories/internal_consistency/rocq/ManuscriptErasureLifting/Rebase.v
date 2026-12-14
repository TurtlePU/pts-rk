(** Recover the literal external rows of Code when only its current physical
    fields fit the receiving model. The old table can have arbitrary width. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmetic ElementaryArithmeticSyntax ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticShiftHeadRecovery ArithmeticNaturalHeadRecovery ArithmeticScopePolynomialRecovery
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticNumericFiniteModel
 ArithmeticLogicalDeductions ArithmeticSourceModelWitnesses ArithmeticEquality ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows ErasureFunctionViews.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptErasureLifting Require Numbers.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition ceiling b:=Exp(Storage.exponent b).
Lemma paid_bound G t b y(h:derives G(Le t b))(p:derives G(Storage.paid t y)):derives G(Le y(ceiling b)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(Storage.grow _ _ _ _ h p)]. Qed.
Lemma input_bound G t b(h:derives G(Le t b)):derives G(Le t(ceiling b)).
Proof. exact(paid_bound _ _ _ _ h(Storage.raw _ _ _ (reflexive _ _))). Qed.
Lemma natural G D W R U P a i (src:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (room:derives G(Le(Workspace.price D)U))(code:derives G(Le a D))(r:derives G(fact R(Succ W)Natural[a;i])):
 derives G(fact P(Succ U)Natural[a;i]).
Proof.
 pose(v:=transitive _ _ _ _ (Numbers.value _ _ _ _ _ src r)code).
 pose(x:=fun j=>nth j[a;i]Zero).
 pose proof(Workspace.pay G(invoke Natural[Var 0;Var 1])x D ltac:(vm_compute;lia)
 ltac:(intros [|[|j]];first[exact code|exact v|destruct j;apply zero]))as h.
 rewrite ArithmeticCallSyntax.invoke_subst in h.
 exact(ArithmeticNaturalHeadRecovery.recover _ _ _ _ _ _ _ src dst r (transitive _ _ _ _ h room)).
Qed.
Definition shift_template G D W R U P (x:nat->term) k t u
 (src:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (room:derives G(Le(Workspace.price D)U))(regs:Workspace.small G x D)
 (fee:ArithmeticTermTowerBounds.height(ArithmeticScopePolynomialRecovery.capacity(invoke Shift[k;t;u]))<=256)
 (r:derives G(fact R(Succ W)Shift[subst_term x k;subst_term x t;subst_term x u])):
 derives G(fact P(Succ U)Shift[subst_term x k;subst_term x t;subst_term x u]).
Proof.
 pose proof(Workspace.pay _ _ _ _ fee regs)as addr.
 rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst in addr.
 eapply ArithmeticShiftHeadRecovery.recover;[exact src|exact dst|eapply transitive;[exact addr|exact room]|exact r|apply reflexive].
Qed.
Lemma shift G D W R U P k t u (src:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (room:derives G(Le(Workspace.price D)U))(K:derives G(Le k D))(T:derives G(Le t D))(Y:derives G(Le u D))
 (r:derives G(fact R(Succ W)Shift[k;t;u])):derives G(fact P(Succ U)Shift[k;t;u]).
Proof. pose(x:=fun j=>nth j[k;t;u]Zero).
 eapply(shift_template _ _ _ _ _ _ x(Var 0)(Var 1)(Var 2) src dst room);[intros [|[|[|j]]];first[assumption|destruct j;apply zero]|vm_compute;lia|exact r].
Qed.
Lemma family G D W R U P t u (src:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (room:derives G(Le(Workspace.price D)U))(T:derives G(Le t D))(Y:derives G(Le u D))
 (r:derives G(fact R(Succ W)Shift[Zero;lam dummy t;u])):derives G(fact P(Succ U)Shift[Zero;lam dummy t;u]).
Proof.
 pose(x:=fun j=>nth j[t;u]Zero).
 assert(h:subst_term x(lam dummy(Var 0))=lam dummy t).
 { unfold lam,dummy,sort;rewrite ArithmeticContextInsertionSyntax.binary_subst,ArithmeticTypedVariable.unary_subst,TypingRows.nat_sub;reflexivity. }
 pose(row:=shift_template G D W R U P x Zero(lam dummy(Var 0))(Var 1)src dst room
  ltac:(intros [|[|j]];first[assumption|destruct j;apply zero])ltac:(vm_compute;lia)).
 rewrite h in row;apply row,r.
Qed.
Print Assumptions shift.
