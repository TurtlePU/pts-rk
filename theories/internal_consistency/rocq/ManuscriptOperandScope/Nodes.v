(** Price raw Scope at every constructor from its physical fields. During
    a lookup or a dependent application the large receiver pays for the
    operation. Recover its result in the same small model used by recursion. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedLookupIndex ArithmeticLookupScope ArithmeticScopePolynomialRecovery
 ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeViews ArithmeticSubstitutionScope ArithmeticCallSyntax ArithmeticScopeCarrier.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptProbeDepth Require DepthCalls.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptOperandScope Require Telescope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sc a:= (scope(a 4)(a 5)).
Local Abbreviation lim:=ArithmeticScopeCarrier.scope_limit.
Definition ready(a:nat->term):=And(funded a)(Le(lim(a 4))(a 6)).
Lemma ready_sub a f:subst_formula f(ready a)=ready(mapped(subst_term f)a).
Proof. unfold ready;cbn[subst_formula];rewrite funded_sub,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Section Construction.
Context (G:list formula)(a:nat->term)(F:derives G(funded a)).
Definition recover n t (n0:derives G(Le n(a 0)))(t0:derives G(Le t(a 0)))(r:derives G(scope(a 6)(a 7)n t)):
 derives G(sc a n t).
Proof.
 pose(M:=base _ _ F);eapply ArithmeticScopePolynomialRecovery.from_fields;
 [exact(shift_raw _ _ M)|exact(scope_raw _ _ M)| |exact r|exact n0|exact t0].
 eapply transitive;[|exact(and_left _ _ _(and_right _ _ _ F))].
 pose(fee:=ArithmeticScopePolynomialRecovery.capacity(lim(Var 0))).
 pose proof(Workspace.pay G fee (fun _=>a 0)(a 0)ltac:(vm_compute;lia)(fun _=>reflexive G(a 0)))as p.
 unfold fee in p;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst in p;exact p.
Qed.
Definition head n t (n0:derives G(Le n(a 0)))(t0:derives G(Le t(a 0))):derives G(Le(invoke Scope[n;t])(a 4)).
Proof. eapply ArithmeticScopeCarrier.head_bound;[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ F)))|exact n0|exact t0]. Qed.
Lemma product n i j A B d e (n0:derives G(Le n(a 0)))(fit:derives G(Le(prod i j A B)(a 0)))
 (di:derives G(ShiftFrame.raw(a 2)(a 3)Natural[i;d]))(dj:derives G(ShiftFrame.raw(a 2)(a 3)Natural[j;e]))
 (dom:derives G(sc a n A))(fam:derives G(sc a(Succ n)B)):derives G(sc a n(prod i j A B)).
Proof.
 pose(m:=scope_raw _ _(base _ _ F)).
 pose(L:=fun tag x y=>ArithmeticCallBounds.forget_successor _ _ _(DepthCalls.bin_left G tag x y)).
 pose(R:=fun tag x y=>ArithmeticCallBounds.forget_successor _ _ _(DepthCalls.bin_right G tag x y)).
 pose(sp:=transitive _ _ _ _ (L TPi _ _)fit);pose(tags:=transitive _ _ _ _ (L TApp _ _)sp).
 apply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.PiNode);[exact m| |exact fam|exact(head _ _ n0 fit)].
 apply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode);[exact m| |exact dom|exact(head _ _ n0 sp)].
 apply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode);[exact m| | |exact(head _ _ n0 tags)].
 - apply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ d m(old_mid _ _ _ _ F di)(eq_reflexivity _ _));apply head;[exact n0|exact(transitive _ _ _ _ (L TApp _ _)tags)].
 - apply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ e m(old_mid _ _ _ _ F dj)(eq_reflexivity _ _));apply head;[exact n0|exact(transitive _ _ _ _ (R TApp _ _)tags)].
Qed.
Lemma variable n D E c i T (wide:derives G(Le(lim(a 4))(a 6)))
 (n0:derives G(Le n(a 0)))(s0:derives G(Le(var c)(a 0)))(t0:derives G(Le T(a 0)))
 (wf:derives G(VariablePremises.wf(a 0)(a 1)n D E))(num:derives G(ShiftFrame.raw(a 2)(a 3)Natural[c;i]))
 (look:derives G(ShiftFrame.raw(a 2)(a 3)Lookup[D;i;T])):derives G(And(sc a n(var c))(sc a n T)).
Proof.
 pose(M:=base _ _ F);pose(ctx:=Telescope.from_wf _ _ _ _ _ F wf);pose(lk:=old_mid _ _ _ _ F look).
 apply and_intro.
 - apply(ArithmeticScopeConstructors.leaf _ true _ _ _ _ i(scope_raw _ _ M)(old_mid _ _ _ _ F num));
   [exact(ArithmeticFusedLookupIndex.bound _ _ _ _ _ _ _ (scope_raw _ _ M)ctx lk)|exact(head _ _ n0 s0)].
 - apply recover;[exact n0|exact t0|exact(ArithmeticLookupScope.scope_lookup _ _ _ _ _ _ _ _ _ wide(scope_raw _ _ M)(shift_raw _ _ M)ctx lk)].
Qed.
Lemma application n u b t (wide:derives G(Le(lim(a 4))(a 6)))(n0:derives G(Le n(a 0)))(t0:derives G(Le t(a 0)))
 (arg:derives G(sc a n u))(family:derives G(sc a(Succ n)b))(cut:derives G(sub(a 2)(a 3)u b t)):derives G(sc a n t).
Proof.
 pose(M:=base _ _ F);apply recover;[exact n0|exact t0|].
 apply(ArithmeticSubstitutionScope.scope_substitute _ (a 4)(a 6)(a 5)(a 7)n Zero u b t wide(scope_raw _ _ M)(shift_raw _ _ M)(zero _ _)family);
 [exact(copy _ _ _ _ _ _ _ (mid_shift _ _ M)(scope_raw _ _ M)(shift_raw _ _ M)arg)|exact(old_mid _ _ _ _ F cut)].
Qed.
End Construction.
Print Assumptions application.
