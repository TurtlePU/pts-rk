(** Original substitution constructors used by the Church tuple. A single
    fixed numerical bound pays each complete physical request. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticSuccessorDeductions ArithmeticOrderDeductions ArithmeticBinaryConstructors ArithmeticSubstitutionConstructors ArithmeticContextInsertionSyntax
 ArithmeticTypedVariable ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticTreeCodes.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition original W R op xs:=fact R(Succ W)op xs.
Definition scoped W R n t:=original W R Scope[n;t].
Definition shifted W R t x:=original W R Shift[Zero;t;x].
Definition sub W R k u t x:=original W R Substitute[k;u;t;x].
Section LocalWrites.
Variables (G:list formula)(W R D:term)(v:nat->term).
Context (model0:derives G(model W R(Succ W)))(regs:Workspace.small G v D)(room:derives G(Le(Workspace.price D)W)).
Local Abbreviation atv:=(subst_term v).
Definition written k u t x:=sub W R(atv k)(atv u)(atv t)(atv x).
Definition fits k u t x:=ArithmeticTermTowerBounds.height(invoke Substitute[k;u;t;x])<=256.
Local Definition address k u t x (h:fits k u t x):derives G(Le(invoke Substitute[atv k;atv u;atv t;atv x])W).
Proof. eapply transitive;[|exact room];pose proof(Workspace.pay _ _ _ _ h regs)as p;rewrite ArithmeticCallSyntax.invoke_subst in p;exact p. Qed.
Definition app k u a b c d (h:fits k u(ap a b)(ap c d))(l:derives G(written k u a c))(r:derives G(written k u b d)):
 derives G(written k u(ap a b)(ap c d)).
Proof. pose(P:=address _ _ _ _ h);unfold written,sub,original,ap in P|-*;rewrite !ArithmeticContextInsertionSyntax.binary_subst in P|-*.
 exact(ArithmeticSubstitutionConstructors.node _ ArithmeticBinaryConstructors.AppNode _ _ _ _ _ _ _ _ _ model0(eq_reflexivity _ _)l r P). Qed.
Definition abstraction k u u' a b c d (h:fits k u(lam a b)(lam c d))(link:derives G(shifted W R(atv u)(atv u')))
 (l:derives G(written k u a c))(r:derives G(written(Succ k)u' b d)):derives G(written k u(lam a b)(lam c d)).
Proof. pose(P:=address _ _ _ _ h);unfold written,sub,original,lam in P|-*;rewrite !ArithmeticContextInsertionSyntax.binary_subst in P|-*.
 exact(ArithmeticSubstitutionConstructors.node _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ _ _ _ _ model0 link l r P). Qed.
Definition sort_copy k u a i (h:fits k u(sort a)(sort a))(code:derives G(original W R Code[atv u]))(digit:derives G(original W R Natural[atv a;i])):
 derives G(written k u(sort a)(sort a)).
Proof. pose(P:=address _ _ _ _ h);unfold written,sub,original,sort in P|-*;rewrite !ArithmeticTypedVariable.unary_subst in P|-*.
 exact(ArithmeticSubstitutionConstructors.copy _ false _ _ _ _ _ _ model0 code digit(eq_reflexivity _ _)P). Qed.
Definition protected k u (h:fits(Succ k)u(var(nc 0))(var(nc 0)))(code:derives G(original W R Code[atv u]))
 (digit:derives G(original W R Natural[nc 0;Zero])):derives G(written(Succ k)u(var(nc 0))(var(nc 0))).
Proof. pose(P:=address _ _ _ _ h);unfold written,sub,original,var in P|-*;rewrite !ArithmeticTypedVariable.unary_subst,!TypingRows.nat_sub in P|-*.
 exact(ArithmeticSubstitutionConstructors.copy _ true _ _ _ _ _ _ model0 code digit(ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _))P). Qed.
End LocalWrites.
Print Assumptions abstraction.
Print Assumptions protected.
