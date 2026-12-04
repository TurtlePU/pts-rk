(** Literal raw shifts of annotated syntax templates. The same bound pays
    all subcalls, including the entire five-field Church tuple. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftConstructors ArithmeticBinaryConstructors ArithmeticTypedVariable
 ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticSuccessorDeductions.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows.
From ManuscriptErasureShift Require Export Resources.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term.
Section Template.
Variables(G:list formula)(X P D:term)(v:nat->term).
Context (M:derives G(model X P(Succ X)))(small:Workspace.small G v D)(room:derives G(Le(Workspace.price D)X)).
Definition row k s t:=graph X P(st v k)(st v s)(st v t).
Local Definition fit k s t:=ArithmeticTermTowerBounds.height(invoke Shift[k;s;t])<=256.
Local Definition head k s t (h:fit k s t):derives G(Le(invoke Shift[st v k;st v s;st v t])X).
Proof. pose proof(Workspace.pay _ _ _ _ h small)as d;rewrite ArithmeticCallSyntax.invoke_subst in d;exact(transitive _ _ _ _ d room). Qed.
Definition node q k s t x y
 (h:fit k(binary(ArithmeticBinaryConstructors.tag q)s t)(binary(ArithmeticBinaryConstructors.tag q)x y))
 (l:derives G(row k s x))(r:derives G(row(ArithmeticBinaryConstructors.next q k)t y)):
 derives G(row k(binary(ArithmeticBinaryConstructors.tag q)s t)(binary(ArithmeticBinaryConstructors.tag q)x y)).
Proof. pose(d:=head _ _ _ h);unfold row;rewrite !ArithmeticContextInsertionSyntax.binary_subst in d|-*.
 apply(ArithmeticShiftConstructors.node _ q _ _ _ _ _ _ _ M l);[destruct q;exact r|exact d]. Qed.
Definition leaf var0 k c i(h:fit k(unary(ArithmeticShiftConstructors.leaf_tag var0)c)(unary(ArithmeticShiftConstructors.leaf_tag var0)c))
 (n:derives G(raw X P Natural[st v c;i]))(g:derives G(ArithmeticShiftConstructors.condition var0(st v k)i)):
 derives G(row k(unary(ArithmeticShiftConstructors.leaf_tag var0)c)(unary(ArithmeticShiftConstructors.leaf_tag var0)c)).
Proof. pose(d:=head _ _ _ h);unfold row;rewrite !ArithmeticTypedVariable.unary_subst in d|-*.
 exact(ArithmeticShiftConstructors.copy _ _ _ _ _ _ _ M n g d). Qed.
End Template.
