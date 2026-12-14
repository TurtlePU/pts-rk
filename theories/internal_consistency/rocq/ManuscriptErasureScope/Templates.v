(** Scope rows for the physical syntax templates in an erasure. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticScopeConstructors ArithmeticTermTowerBounds
 ArithmeticOrderDeductions ArithmeticBinaryConstructors.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition natrow R W i:=fact R(Succ W)Natural[nc i;numeral i].
Lemma subst_lit c p:subst_term p(literal c)=literal c.
Proof. induction c;cbn [literal];[apply ArithmeticCallSyntax.numeral_subst|rewrite ArithmeticCallSyntax.pair_subst,IHc1,IHc2;reflexivity]. Qed.
Section Template.
Variables(G:list formula)(B S D:term)(p:nat->term).
Context (M:derives G(model B S(Succ B)))(regs:Workspace.small G p D)(room:derives G(Le(Workspace.price D)B)).
Local Abbreviation atp:= (subst_term p).
Definition scope_at k t:=fact S(Succ B)Scope[atp k;atp t].
Local Definition fits k t:=ArithmeticTermTowerBounds.height(invoke Scope[k;t])<=256.
Definition head k t(h:fits k t):derives G(Le(invoke Scope[atp k;atp t])B).
Proof.
 eapply ArithmeticOrderDeductions.transitive;[|exact room].
 pose proof(Workspace.pay _ _ _ _ h regs)as f;rewrite ArithmeticCallSyntax.invoke_subst in f;exact f.
Qed.
Definition sc_lam k A b(h:fits k(lam A b))(a:derives G(scope_at k A))(body:derives G(scope_at(Succ k)b)):
 derives G(scope_at k(lam A b)).
Proof. pose(addr:=head _ _ h);unfold scope_at,lam in addr|-*;rewrite ArithmeticContextInsertionSyntax.binary_subst in addr|-*.
 exact(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.LamNode _ _ _ _ _ M a body addr).
Qed.
Definition sc_leaf k variable a v (h:fits k(unary(ArithmeticScopeConstructors.leaf_tag variable)a))
 (nr:derives G(fact S(Succ B)Natural[atp a;v]))(guard:derives G(ArithmeticScopeConstructors.condition variable(atp k)v)):
 derives G(scope_at k(unary(ArithmeticScopeConstructors.leaf_tag variable)a)).
Proof. pose(addr:=head _ _ h);unfold scope_at;rewrite ArithmeticTypedVariable.unary_subst in addr|-*.
 exact(ArithmeticScopeConstructors.leaf _ _ _ _ _ _ _ M nr guard addr).
Qed.
End Template.
