(** The destination typing row changes its depth and its two contexts.
    All four other fields fit by membership of the old typing row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticCallSyntax.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows TypingViews GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeTelescope Require WeakState WeakRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation op:=ArithmeticCheckerProgram.Rule.
Local Ltac six k member:=destruct k;cbn in member;try solve [exfalso;intuition discriminate].
Definition update (a:WeakState.env) F L j:=match j with 0=>Succ(a 0)|1=>F|2=>L|_=>a j end.
Definition fields (ts:list term) F L:=[Succ(nth 0 ts Zero);F;L;nth 3 ts Zero;nth 4 ts Zero;nth 5 ts Zero;nth 6 ts Zero].
Lemma price G V H ts F L B (row:derives G(fact H(Succ V)op ts))(vb:derives G(Le(Succ V)B))
 (fb:derives G(Le F B))(lb:derives G(Le L B)):derives G(Le(invoke op(fields ts F L))(Workspace.price B)).
Proof.
 pose(a:=fun i=>nth i (fields ts F L) Zero).
 assert (to_B:forall j,derives G(Le(nth j ts Zero)B)).
 { intros;eapply transitive;[apply successor_right;exact(Workspace.field _ _ _ _ _ j row)|exact vb]. }
 pose proof(Workspace.pay G (invoke op[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6]) a B ltac:(vm_compute;lia)
  ltac:(intros [|[|[|[|[|[|[|i]]]]]]];unfold a,fields;cbn [nth];first [exact fb|exact lb|apply to_B|
   destruct i;apply zero|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(Workspace.field _ _ _ _ _ 0 row)|exact vb]]))as paid.
 rewrite ArithmeticCallSyntax.invoke_subst in paid;exact paid.
Qed.
Theorem write G p k a F L (member:In k types)(res:derives G(WeakState.resources p))
 (row:derives G(fact(p 1)(Succ(p 0))op(WeakRows.head k a)))
 (bounds:forall j,j<arity k->derives G(Le(a j)(p 0)))(fb:derives G(Le F(p 10)))(lb:derives G(Le L(p 10)))
 (inner:derives G(EquationRows.rows (p 5)(Succ(p 4))(recursive_rows k(update a F L))))
 (outer:derives G(EquationRows.rows (p 7)(Succ(p 6))(original k(update a F L)))):
 derives G(WeakRows.output p(WeakRows.head k a)F L).
Proof.
 assert (vb:derives G(Le(Succ(p 0))(p 10))) by (WeakState.take res).
 assert (xb:derives G(Le(Workspace.price(p 10))(p 4))) by (WeakState.take res).
 pose proof(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G (p 10)) xb)as bx.
 assert (loc:forall j,j<arity k->derives G(Le(update a F L j)(p 4))).
 { intros j hj;eapply transitive;[|exact bx];destruct j as [|[|[|j]]];cbn [update];first [exact fb|exact lb|
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;apply bounds;exact hj|exact vb]|
   eapply transitive;[apply successor_right;apply bounds;exact hj|exact vb]]. }
 pose proof(price _ _ _ _ _ _ _ row vb fb lb)as pay.
 assert (headroom:derives G(Le(EquationProgram.request(head_row k(update a F L)))(p 4))).
 { eapply transitive;[|exact xb];six k member;exact pay. }
 assert (guard:derives G(condition k(update a F L))) by (six k member;apply eq_reflexivity).
 assert (six_model:derives G(TypingProgram.model(p 4)(p 7)(Succ(p 6))(p 5))) by (pose proof(and_left _ _ _ res)as tables;WeakState.take tables).
 pose proof(TypingRows.install _ _ _ _ _ _ _ six_model loc inner outer guard headroom)as dst.
 six k member;exact dst.
Qed.
Print Assumptions write.
