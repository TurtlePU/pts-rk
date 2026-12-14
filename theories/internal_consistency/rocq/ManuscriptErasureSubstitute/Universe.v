(** The sort erasure uses the actual five-field universe tuple. The selector,
    two dummy fields, and marker survive substitution at any cutoff. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOperationLeaves ArithmeticCallArguments ArithmeticTreeCodes.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptErasureScope Require Six.
From ManuscriptErasureSubstitute Require Import RawWrites Tuple Answer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Theorem sort_answer G W R V H D n k u w v a i h t
 (raw:derives G(model W R(Succ W))) (six:derives G(TypingProgram.model V R(Succ W)H))
 (literals:derives G(Le(AgreementScope.scope_width 5)W))
 (registers:Workspace.small G(Tuple.slots k w v(nc 1)h(nc 3)dummy dummy dummy dummy)D)
 (terms:Workspace.small G(Six.slots[n;a;i;h])D)
 (original_room:derives G(Le(Workspace.price D)W))(six_room:derives G(Le(Workspace.price D)V))
 (link:derives G(shifted W R w v))(wc:derives G(original W R Code[w]))(vc:derives G(original W R Code[v]))
 (digit:derives G(original W R Natural[a;i]))(high:derives G(original W R Natural[h;plus3 i]))
 (full:derives G(sub W R k u(sort a)t)):
 derives G(result W R V H n k w(universe h)t).
Proof.
 pose(z:=AgreementScope.natural_row G 5 W R raw literals 0 ltac:(vm_compute;lia)).
 pose(one:=AgreementScope.natural_row G 5 W R raw literals 1 ltac:(vm_compute;lia)).
 pose(two:=AgreementScope.natural_row G 5 W R raw literals 2 ltac:(vm_compute;lia)).
 pose(three:=AgreementScope.natural_row G 5 W R raw literals 3 ltac:(vm_compute;lia)).
 pose(p:=Tuple.slots k w v(nc 1)h(nc 3)dummy dummy dummy dummy).
 assert(keep:derives G(sub W R(Succ k)v dummy dummy)).
 { exact(RawWrites.sort_copy G W R D p raw registers original_room (Succ(Var 0))(Var 2)(nc 2)(Succ(Succ Zero))
           ltac:(vm_compute;lia) vc two). }
 apply(put _ _ _ _ _ _ _ _ _ _ (universe h)).
 - exact(Tuple.transport G W R D k w v(nc 1)h(nc 3)dummy dummy dummy dummy(Succ Zero)(plus3 i)(Succ(Succ(Succ Zero)))
     raw registers original_room link wc vc z two one high three keep keep).
 - pose(eq:=ArithmeticOperationLeaves.substitution_sort_value G W R(Succ W)k u a t raw full).
   eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply ArithmeticEquality.symmetry;exact eq|apply eq_reflexivity|].
   exact(Six.universe _ _ _ _ _ _ _ _ _ _ six terms six_room digit high).
Qed.
Print Assumptions sort_answer.
