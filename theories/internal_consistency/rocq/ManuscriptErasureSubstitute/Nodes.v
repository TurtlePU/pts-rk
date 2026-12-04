(** Assemble the two ordinary recursive constructors in a common raw and
    six-rule receiver. Both erased outputs come from smaller recursive calls. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticModelCarrier ArithmeticTreeCodes.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptErasureScope Require Six.
From ManuscriptErasureSubstitute Require Import RawWrites Answer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Section Assemble.
Variables (G:list formula)(W R V H D n k w:term).
Context (raw:derives G(model W R(Succ W))) (six:derives G(TypingProgram.model V R(Succ W)H))
 (raw_room:derives G(Le(Workspace.price D)W)) (six_room:derives G(Le(Workspace.price D)V)).

Definition app_slots l r x y := Six.slots [k;w;l;r;x;y].
Theorem application a b l r x y
 (registers:Workspace.small G(app_slots l r x y)D)
 (terms:Workspace.small G(Six.slots[n;a;b;x;y])D)
 (left:derives G(sub W R k w l x)) (right:derives G(sub W R k w r y))
 (ea:derives G(erases V H n a x)) (eb:derives G(erases V H n b y)):
 derives G(result W R V H n k w(ap l r)(ap a b)).
Proof.
 apply(put _ _ _ _ _ _ _ _ _ _ (ap x y)).
 - exact(RawWrites.app G W R D (app_slots l r x y) raw registers raw_room
     (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5) ltac:(vm_compute;lia) left right).
 - exact(Six.application _ _ _ _ _ _ _ _ _ _ _ six terms six_room ea eb).
Qed.

Definition lam_slots v b y := Six.slots[k;w;v;b;y].
Theorem abstraction v a b body ann y
 (registers:Workspace.small G(lam_slots v body y)D)
 (terms:Workspace.small G(Six.slots[n;a;b;ann;y])D)
 (link:derives G(shifted W R w v)) (arg:derives G(original W R Code[w]))
 (lit:derives G(original W R Natural[nc 2;Succ(Succ Zero)]))
 (under:derives G(sub W R(Succ k)v body y))
 (annotation:derives G(erases V H n a ann)) (erased_body:derives G(erases V H(Succ n)b y)):
 derives G(result W R V H n k w(lam dummy body)(lam a b)).
Proof.
 apply(put _ _ _ _ _ _ _ _ _ _ (lam dummy y)).
 - eapply(RawWrites.abstraction G W R D(lam_slots v body y)raw registers raw_room
    (Var 0)(Var 1)(Var 2) dummy (Var 3) dummy (Var 4));[vm_compute;lia|exact link| |exact under].
   eapply(RawWrites.sort_copy G W R D(lam_slots v body y)raw registers raw_room
    (Var 0)(Var 1)(nc 2));[vm_compute;lia|exact arg|exact lit].
 - exact(Six.abstraction _ _ _ _ _ _ _ _ _ _ _ six terms six_room annotation erased_body).
Qed.
End Assemble.
Print Assumptions application.
Print Assumptions abstraction.
