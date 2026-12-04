(** Assemble erase_pi from precisely the domain and codomain Code rows and
    the two grade digits that ax_pi reads. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticPairSquaring ArithmeticNaturalTotality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptErasureScope Require Scope Six.
From ManuscriptErasureShift Require DigitRoom.
From ManuscriptUntaggedErasure Require ChurchScope.
From ManuscriptDeletionSeed Require Import SeedRows SeedChoices.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Ltac registers:=
 unfold Six.slots;let j:=fresh in intro j;repeat first[solve[assumption|apply grow;assumption|apply zero]|
 destruct j as [|j];cbn[nth]].
Lemma join G p n a b A B i j x y (F:derives G(funded p))
 (dn:derives G(Le n(base p)))(dt:derives G(Le(prod a b A B)(base p)))
 (da:derives G(Le a(base p)))(db:derives G(Le b(base p)))(dA:derives G(Le A(base p)))(dB:derives G(Le B(base p)))
 (di:derives G(Le i(base p)))(dj:derives G(Le j(base p)))(dx:derives G(Le x(base p)))(dy:derives G(Le y(base p)))
 (l:derives G(erases(p 4)(p 6)n A x))(r:derives G(erases(p 4)(p 6)(Succ n)B y))
 (ni:derives G(fact(p 5)(Succ(p 4))Natural[a;i]))(nj:derives G(fact(p 5)(Succ(p 4))Natural[b;j]))
 (hi:derives G(num p i))(hj:derives G(num p j))(sx:derives G(edge p x))(sy:derives G(edge p(lam dummy y))):
 derives G(made p n(prod a b A B)).
Proof.
 select_seed hi ih ri. select_seed hj jh rj. select_seed sx xh rx. select_seed sy yh ry.
 eapply write;[exact F|exact dn|exact dt|].
 eapply Six.product;[exact(six _ _ F)| |exact(room _ _ F)|exact l|exact r|exact ni|exact nj|exact ri|exact rj|exact rx|exact ry].
 registers.
Qed.
Lemma scoped G p n t y(F:derives G(funded p))(c:derives G(erases(p 0)(p 1)n t y)):
 derives G(fact(p 5)(Succ(p 4))Scope[n;y]).
Proof.
 eapply Scope.scope;[exact(src _ _ F)|exact(raw _ _ F)|exact(dst _ _ F)| | | |exact c].
 - eapply transitive;[apply raw_base|exact(available _ _ 0 ltac:(lia) F)].
 - eapply transitive;[apply ArithmeticTermTowerBounds.monotone,six_base|exact(available _ _ 256 ltac:(lia) F)].
 - eapply transitive;[apply DigitRoom.room|exact(available _ _ 7 ltac:(lia) F)].
Qed.
Lemma product G p n a b A B i j x y (F:derives G(funded p))
 (dn:derives G(Le n(base p)))(dt:derives G(Le(prod a b A B)(base p)))
 (l:derives G(erases(p 0)(p 1)n A x))(r:derives G(erases(p 0)(p 1)(Succ n)B y))
 (ni:derives G(fact(p 2)(Succ(p 3))Natural[a;i]))(nj:derives G(fact(p 2)(Succ(p 3))Natural[b;j])):
 derives G(made p n(prod a b A B)).
Proof.
 pose(bound:=fun op xs k (h:derives G(fact(p 1)(Succ(p 0))op xs))=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ k h)(six_base G p)).
 pose(old:=fun op xs k (h:derives G(fact(p 2)(Succ(p 3))op xs))=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ k h)(raw_base G p)).
 pose(dx:=bound _ _ 2 l);pose(dy:=bound _ _ 2 r);pose(nb:=grow _ _ _ dn).
 pose(dlam:=Workspace.pay G(lam dummy(Var 0))(fun _=>y)(base p)ltac:(vm_compute;lia)(fun _=>dy)).
 pose(dum:=Workspace.pay G dummy(fun _=>y)(base p)ltac:(vm_compute;lia)(fun _=>dy)).
 pose(digit2:=ChurchScope.digit G(budget p)_ _(dst _ _ F)(room _ _ F)2 ltac:(lia)).
 pose(sd:=ChurchScope.numeral_sort G(budget p)_ _(dst _ _ F)(room _ _ F)n(nc 2)(numeral 2)nb dum digit2).
 pose(sl:=scoped _ _ _ _ _ F l);pose(sr:=scoped _ _ _ _ _ F r).
 pose(body:=ChurchScope.node G(budget p)_ _(dst _ _ F)(room _ _ F)ArithmeticBinaryConstructors.LamNode n dummy y nb dlam sd sr).
 eapply(join _ _ _ _ _ _ _ i j x y F dn dt (old _ _ 0 ni)(old _ _ 0 nj)(bound _ _ 1 l)(bound _ _ 1 r)
 (old _ _ 1 ni)(old _ _ 1 nj) dx dy (include_code _ _ _ _ _ F l)(include_code _ _ _ _ _ F r)
 (include_raw _ _ _ _ F ni)(include_raw _ _ _ _ F nj)(digit _ _ _ F(old _ _ 1 ni))(digit _ _ _ F(old _ _ 1 nj))).
 - eapply shift;[exact F|exact nb|exact(grow _ _ _ dx)| |exact sl].
   exact(Workspace.pay G(sq(Var 0))(fun _=>x)(base p)ltac:(vm_compute;lia)(fun _=>dx)).
 - eapply shift;[exact F|exact nb|exact dlam| |exact body].
   exact(Workspace.pay G(sq(lam dummy(Var 0)))(fun _=>y)(base p)ltac:(vm_compute;lia)(fun _=>dy)).
Qed.
