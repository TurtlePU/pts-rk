(** Substitution through the exact five-field Church tuple at an arbitrary
    cutoff. The selector variable remains below the lifted cutoff. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticOrderDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureSubstitute Require Import RawWrites.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition slots k u v m a b X Y X' Y' i:=nth i[k;u;v;m;a;b;X;Y;X';Y']Zero.
Definition transport G W R D k u v m a b X Y X' Y' gm ga gb
 (raw:derives G(model W R(Succ W)))(regs:Workspace.small G(slots k u v m a b X Y X' Y')D)(room:derives G(Le(Workspace.price D)W))
 (link:derives G(shifted W R u v))(u0:derives G(original W R Code[u]))(v0:derives G(original W R Code[v]))
 (z:derives G(original W R Natural[nc 0;Zero]))(dummy_num:derives G(original W R Natural[nc 2;Succ(Succ Zero)]))
 (nm:derives G(original W R Natural[m;gm]))(na:derives G(original W R Natural[a;ga]))(nb:derives G(original W R Natural[b;gb]))
 (sx:derives G(sub W R(Succ k)v X X'))(sy:derives G(sub W R(Succ k)v Y Y')):
 derives G(sub W R k u(TypingProgram.tuple(sort m)(sort a)(sort b)X Y)(TypingProgram.tuple(sort m)(sort a)(sort b)X' Y')).
Proof.
 pose(p:=slots k u v m a b X Y X' Y').
 change(derives G(written W R p (Var 0)(Var 1)
 (TypingProgram.tuple(sort(Var 3))(sort(Var 4))(sort(Var 5))(Var 6)(Var 7))
 (TypingProgram.tuple(sort(Var 3))(sort(Var 4))(sort(Var 5))(Var 8)(Var 9)))).
 unfold TypingProgram.tuple.
 eapply(abstraction G W R D p raw regs room _ _ (Var 2));[vm_compute;lia|exact link| |].
 - eapply(sort_copy G W R D p raw regs room);[vm_compute;lia|exact u0|exact dummy_num].
 - repeat first[exact sx|exact sy|apply(app G W R D p raw regs room);[vm_compute;lia| |]|
   eapply(sort_copy G W R D p raw regs room);[vm_compute;lia|exact v0|first[exact nm|exact na|exact nb]]|
   apply(protected G W R D p raw regs room);[vm_compute;lia|exact v0|exact z]].
Qed.
Print Assumptions transport.
