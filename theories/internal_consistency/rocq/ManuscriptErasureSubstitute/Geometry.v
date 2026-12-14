(** Monotonicity of the fixed sequence of original workspaces. The source
    and carried Code rows furnish both erased scopes at its first raw layer. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptErasureScope Require Scope.
From ManuscriptErasureShift Require DigitRoom.
From ManuscriptErasureSubstitute Require Import Frame RawWrites.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition level (e:nat->term) j:=match j with
 |0=>e 6|1=>e 22|2=>e 10|3=>e 14|4=>e 16|5=>e 18|6=>e 20|_=>e 12 end.
Lemma step G e j (f:derives G(frame e)):derives G(Le(level e j)(level e(S j))).
Proof. destruct j as [|[|[|[|[|[|[|j]]]]]]];first[exact(get _ _ max_seed f)|exact(get _ _ seed_answer f)|
 exact(get _ _ answer_base f)|exact(get _ _ base_scope f)|exact(get _ _ scope_shift f)|exact(get _ _ shift_target f)|
 exact(get _ _ target_six_width f)|destruct j;apply reflexive]. Qed.
Lemma grow G e i j (le:i<=j) (f:derives G(frame e)):derives G(Le(level e i)(level e j)).
Proof.
 revert i le;induction j as [|j ih];intros i le.
 - assert(i=0)by lia;subst;apply reflexive.
 - destruct(Nat.eq_dec i(S j))as [->|diff];[apply reflexive|].
   exact(transitive _ _ _ _ (ih i ltac:(lia))(step _ _ _ f)).
Qed.

Lemma source_size G e j (f:derives G(frame e)):derives G(Le(e 1)(level e j)).
Proof. exact(transitive _ _ _ _ (get _ _ source_fit f)(grow G e 0 j ltac:(lia)f)). Qed.
Lemma raw_size G e j (f:derives G(frame e)):derives G(Le(e 3)(level e j)).
Proof. exact(transitive _ _ _ _ (get _ _ original_fit f)(grow G e 0 j ltac:(lia)f)). Qed.
Lemma within G W R op xs j (c:derives G(fact R(Succ W)op xs)):derives G(Le(nth j xs Zero)W).
Proof. exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ j c)). Qed.
Lemma digits G e(f:derives G(frame e)):derives G(Le(AgreementScope.scope_width 5)(e 22)).
Proof. eapply transitive;[exact(DigitRoom.room G(e 6))|].
 eapply transitive;[|exact(get _ _ seed_price f)].
 unfold Workspace.price;apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Lemma price G e v (f:derives G(frame e))(fit:derives G(Le v(e 6))):derives G(Le(Workspace.price v)(e 22)).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.monotone,fit|exact(get _ _ seed_price f)]. Qed.
Definition body_scope G e n t a(f:derives G(frame e))(src:derives G(erases(e 1)(e 2)n t a)):
 derives G(scoped(e 22)(e 23)n a).
Proof. exact(Scope.scope G (e 1)(e 2)(e 3)(e 4)(e 22)(e 23)(get _ _ source_six f)(get _ _ source_raw f)
 (get _ _ seed_raw f)(raw_size _ _ 1 f)(price _ _ _ f(get _ _ source_fit f))(digits _ _ f)n t a src). Qed.
Print Assumptions body_scope.
