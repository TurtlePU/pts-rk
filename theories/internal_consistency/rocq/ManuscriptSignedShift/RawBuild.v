(** Construct compound raw shifts at one fixed carrier. Each shifted
    register is bounded by the square of its original payload. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftConstructors ArithmeticBinaryConstructors ArithmeticCallSyntax
 ArithmeticContextInsertionSyntax ArithmeticSuccessorDeductions.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSignedShift Require Export BetaRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Lemma original_reg G V t (b:derives G(Le t V)):derives G(Le t(regs V)).
Proof. eapply transitive;[apply successor_right;exact b|apply ArithmeticPairSquaring.lower]. Qed.
Lemma shifted_reg G a k t v (F:derives G(setup a))(b:derives G(Le t(a 0)))(h:derives G(graph(a 6)(a 7)k t v)):
 derives G(Le v(regs(a 0))).
Proof. eapply transitive;[exact(size _ _ _ _ _ _ (shift_raw _ _ F)h)|apply ArithmeticPairSquaring.monotone,successor_right,b]. Qed.
Lemma reg_room G a(F:derives G(setup a)):derives G(Le(regs(a 0))(a 6)).
Proof. eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|exact(shift_ctor_room _ _ F)]. Qed.
Lemma degree_room G a n (F:derives G(setup a))(N:derives G(Le n(a 0))):derives G(Le(Succ n)(a 6)).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,N|eapply transitive;
 [apply ArithmeticPairSquaring.lower|exact(reg_room _ _ F)]]. Qed.
Lemma written_room G a e d (F:derives G(setup a))(B:derives G(Le e(a 0)))(D:derives G(Le d(bound e))):
 derives G(Le d(a 6)).
Proof. eapply transitive;[exact D|eapply transitive;[apply ArithmeticPairSquaring.monotone,successor_right,B|exact(reg_room _ _ F)]]. Qed.
Lemma node G a q k s t x y (F:derives G(setup a))(K:derives G(Le k(a 0)))(S:derives G(Le s(a 0)))(T:derives G(Le t(a 0)))
 (sx:derives G(graph(a 6)(a 7)k s x))(ty:derives G(graph(a 6)(a 7)(next q k)t y)):
 derives G(graph(a 6)(a 7)k(binary(tag q)s t)(binary(tag q)x y)).
Proof.
 pose(v:=fun i=>nth i [k;s;t;x;y]Zero);pose(b:=regs(a 0)).
 assert(B:Workspace.small G v b).
 { intros [|[|[|[|[|i]]]]];first[apply original_reg;assumption|exact(shifted_reg _ _ _ _ _ F S sx)|exact(shifted_reg _ _ _ _ _ F T ty)|destruct i;apply zero]. }
 pose proof(Workspace.pay G(invoke Shift[Var 0;binary(tag q)(Var 1)(Var 2);binary(tag q)(Var 3)(Var 4)])v b
 ltac:(destruct q;vm_compute;lia)B)as pay;rewrite ArithmeticCallSyntax.invoke_subst in pay;cbn[map]in pay;
 rewrite !ArithmeticContextInsertionSyntax.binary_subst in pay.
 apply(ArithmeticShiftConstructors.node _ _ _ _ _ _ _ _ _ (shift_raw _ _ F)sx ty(transitive _ _ _ _ pay (shift_ctor_room _ _ F))).
Qed.
