(** Obtain the original Shift at zero and the two one-field Code rows used
    by the raw substitution constructors inside the Church tuple. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticModelCarrier ArithmeticDiscreteOrder ArithmeticCallSyntax
 ArithmeticShiftScope ArithmeticShiftEnvelopes ArithmeticShiftTotality ArithmeticShiftOutputSyntax ArithmeticSerializationBounds ArithmeticScopeSerialization.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureSubstitute Require Import RawWrites.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.

Definition zero_shift G B S X P n t F
 (base:derives G(model B S(Succ B)))(raw:derives G(model X P(Succ X)))
 (room:derives G(Le(ArithmeticShiftEnvelopes.limit B)X))(scope:derives G(scoped B S n t))
 (use:forall J f x,moves G J f -> derives J(shifted(rn f X)(rn f P)(rn f t)x) -> derives J(rename_formula f F)):derives G F.
Proof. eapply ex_elim;[exact(ArithmeticShiftTotality.shift_total G B S X P n Zero t base raw room(zero _ _)scope)|].
 apply(use _ Datatypes.S (Var 0));[intros A a;apply under,renaming,a|eapply and_right;eapply and_right;apply here]. Qed.

Theorem codes G B S X P Y Q W R n t x
 (base:derives G(model B S(Succ B)))(shifts:derives G(model X P(Succ X)))
 (scopes:derives G(model Y Q(Succ Y)))(target:derives G(model W R(Succ W)))
 (bx:derives G(Le B X))(xy:derives G(Le X Y))(room:derives G(Le(Workspace.price X)Y))
 (serialize:derives G(Le(ArithmeticSerializationBounds.limit Y)W))
 (old:derives G(scoped B S n t))(link:derives G(shifted X P t x)):
 derives G(And(original W R Code[t])(original W R Code[x])).
Proof.
 pose(l:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ xy shifts scopes link).
 pose(sc:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (transitive _ _ _ _ bx xy)base scopes old).
 pose(p:=fun j=>nth j[n;x]Zero).
 assert(regs:Workspace.small G p X).
 { intros [|[|j]];unfold p;cbn [List.nth].
   - eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 old))|exact bx].
   - exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 link)).
   - destruct j;apply zero. }
 pose proof(Workspace.pay G(invoke Scope[Succ(Var 0);Var 1])p X ltac:(vm_compute;lia)regs)as addr.
 rewrite ArithmeticCallSyntax.invoke_subst in addr.
 pose(sx:=ArithmeticShiftScope.scope_shift G Y Q n Zero t x scopes sc l (transitive _ _ _ _ addr room)).
 apply and_intro;[exact(ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ scopes target serialize sc)|
                  exact(ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ scopes target serialize sx)].
Qed.
Print Assumptions zero_shift.
Print Assumptions codes.
