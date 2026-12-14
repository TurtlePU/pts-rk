(** Store each of the five physical erasure clauses with a uniform
    head-address bound. The variable clause retains its strict scope guard. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticTypedVariable.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation req s a:=(EquationProgram.request(head_row(rule s)a)).
Lemma addresses s:ArithmeticTermTowerBounds.height(req s Var)<=256.
Proof. destruct s;vm_compute;lia. Qed.
Lemma head_sub s a:subst_term a(req s Var)=req s a.
Proof. destruct s;unfold EquationProgram.request;cbn [rule head_row er fst snd];rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];
 unfold TypingProgram.prod,pi_code,universe,TypingProgram.tuple,lam,ap,var,sort,dummy;repeat first
 [rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticTypedVariable.unary_subst|rewrite TypingRows.nat_sub];reflexivity. Qed.
Definition write G V H W R D s a (six:derives G(TypingProgram.model V R(Succ W)H))(regs:Workspace.small G a D)
 (room:derives G(Le(Workspace.price D)V))(kids:derives G(EquationRows.rows H(Succ V)(recursive_rows(rule s)a)))
 (orig:derives G(EquationRows.rows R(Succ W)(TypingProgram.original(rule s)a)))(guard:derives G(condition(rule s)a)):
 derives G(erases V H(a 0)(full s a)(raw s a)).
Proof.
 pose proof(Workspace.pay G _ a D (addresses s)regs)as price;rewrite head_sub in price.
 pose(bound:=transitive G D (Workspace.price D)V (ArithmeticTermTowerBounds.increasing 256 G D)room).
 pose(inst:=TypingRows.install G V R(Succ W)H(rule s)a six (fun i _=>transitive _ _ _ _ (regs i)bound)kids orig guard
 (transitive _ _ _ _ price room)).
 destruct s;exact inst.
Qed.
Definition slots (xs:list term)i:=nth i xs Zero.
Lemma application G V H W R D n a b x y (six:derives G(TypingProgram.model V R(Succ W)H))
 (regs:Workspace.small G(slots[n;a;b;x;y])D)(room:derives G(Le(Workspace.price D)V))
 (l:derives G(erases V H n a x))(r:derives G(erases V H n b y)):
 derives G(erases V H n(ap a b)(ap x y)).
Proof. eapply(write _ _ _ _ _ _ eapp _ six regs room);repeat first[exact l|exact r|apply eq_reflexivity|apply and_intro]. Qed.
Lemma abstraction G V H W R D n a b x y (six:derives G(TypingProgram.model V R(Succ W)H))
 (regs:Workspace.small G(slots[n;a;b;x;y])D)(room:derives G(Le(Workspace.price D)V))
 (l:derives G(erases V H n a x))(r:derives G(erases V H(Succ n)b y)):
 derives G(erases V H n(lam a b)(lam dummy y)).
Proof. eapply(write _ _ _ _ _ _ elam _ six regs room);repeat first[exact l|exact r|apply eq_reflexivity|apply and_intro]. Qed.
Lemma product G V H W R D n a b A B i j h g x y xs ys (six:derives G(TypingProgram.model V R(Succ W)H))
 (regs:Workspace.small G(slots[n;a;b;A;B;i;j;h;g;x;y;xs;ys])D)(room:derives G(Le(Workspace.price D)V))
 (l:derives G(erases V H n A x))(r:derives G(erases V H(Succ n)B y))
 (ni:derives G(fact R(Succ W)Natural[a;i]))(nj:derives G(fact R(Succ W)Natural[b;j]))
 (hi:derives G(fact R(Succ W)Natural[h;plus3 i]))(hj:derives G(fact R(Succ W)Natural[g;plus3 j]))
 (sx:derives G(fact R(Succ W)Shift[Zero;x;xs]))(sy:derives G(fact R(Succ W)Shift[Zero;lam dummy y;ys])):
 derives G(erases V H n(prod a b A B)(pi_code h g xs ys)).
Proof. eapply(write _ _ _ _ _ _ epi _ six regs room);repeat first[assumption|apply eq_reflexivity|apply and_intro]. Qed.
Lemma variable G V H W R D n a i (six:derives G(TypingProgram.model V R(Succ W)H))
 (regs:Workspace.small G(slots[n;a;i])D)(room:derives G(Le(Workspace.price D)V))
 (num:derives G(fact R(Succ W)Natural[a;i]))(guard:derives G(Le(Succ i)n)):
 derives G(erases V H n(var a)(var a)).
Proof. eapply(write _ _ _ _ _ _ evar _ six regs room);repeat first[assumption|apply eq_reflexivity|apply and_intro]. Qed.
Lemma universe G V H W R D n a i h (six:derives G(TypingProgram.model V R(Succ W)H))
 (regs:Workspace.small G(slots[n;a;i;h])D)(room:derives G(Le(Workspace.price D)V))
 (num:derives G(fact R(Succ W)Natural[a;i]))(high:derives G(fact R(Succ W)Natural[h;plus3 i])):
 derives G(erases V H n(sort a)(TypingProgram.universe h)).
Proof. eapply(write _ _ _ _ _ _ esort _ six regs room);repeat first[assumption|apply eq_reflexivity|apply and_intro]. Qed.
Print Assumptions write.
