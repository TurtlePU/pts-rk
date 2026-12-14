(** The physical selector certificate from ordinary scopes and the two stored shifts. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticNumeralDeductions ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTypedVariable ArithmeticContextInsertionSyntax
 ArithmeticModelCarrier ArithmeticRawSubstitutionModelSyntax ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticScopeConstructors ArithmeticScopeViews
 ArithmeticSuccessorDeductions.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptWeakHead Require TaggedSyntax.
From AgreementIntegration Require Import AgreementApplicationResult AgreementSelectorEvaluation AgreementSelectorTails AgreementSelectorPath AgreementChurchSelector AgreementSelectorStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
From AgreementIntegration Require Import AgreementSelectorScope.
From ManuscriptProjectionCost Require SelectorKey SelectorRows.
Section Projection.
Variables(G:list formula)(B S W R V K D n a b ga gb xs ys x y:term)(f:field_id).
Context (small:derives G(model B S(Succ B)))(large:derives G(model W R(Succ W)))(M:derives G(TypingProgram.model V R(Succ W)K))
 (le:derives G(Le B W))(sub_room:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))(room:derives G(Le(tier 11 W)V))
 (regs:Workspace.small G(frame n a b xs)D)(headroom:derives G(Le(Workspace.price D)B))(base:derives G(Le(scope_width 5)B))
 (a0:derives G(fact S(Succ B)Natural[a;ga]))(b0:derives G(fact S(Succ B)Natural[b;gb]))
 (X:derives G(lift R W x xs))(Y:derives G(lift R W y ys))
 (whole:derives G(scope S B n(pi_code a b xs ys)))(xx:derives G(scope S B n x))(yy:derives G(scope S B n y)).
Local Definition p:=frame n a b xs.
Local Ltac cost:=vm_compute;lia.
Local Ltac sc:=
 first [eapply AgreementSelectorScope.xs_scope;eassumption
 |apply(sc_lam G B S D p small regs headroom);[cost|sc|sc]
 |eapply(sc_leaf G B S D p small regs headroom _ false);[cost|num|apply eq_reflexivity]
 |eapply(sc_leaf G B S D p small regs headroom _ true);[cost|num|repeat apply ArithmeticSuccessorDeductions.successor_monotone;apply ArithmeticOrderDeductions.zero]]
with num:=
 first [exact a0|exact b0|
 match goal with |-derives _ (fact _ _ Natural [subst_term _ (nc ?i);_])=>
  unfold nc;rewrite subst_lit;exact(AgreementSelectorScope.nat_at G B S small base i ltac:(vm_compute;lia)) end].
Theorem write:derives G(row V K n(SelectorKey.key f a b xs ys x y)(ap(pi_code a b xs ys)(selector f))(result f a b x y)).
Proof.
 eapply(SelectorRows.written _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ small large M le sub_room room).
 - eapply ArithmeticOrderDeductions.transitive;[|exact le].
   eapply ArithmeticOrderDeductions.transitive;[|exact base].
   apply ArithmeticNumeralDeductions.order,AgreementBounds.cap_mono;lia.
 - eapply(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ le small large).
   destruct f;eapply (AgreementSelectorScope.nat_at G B S small base);vm_compute;lia.
 - exact X.
 - exact Y.
 - exact whole.
 - change (derives G(scope_at B S p(Var 0)(sort(nc 0))));sc.
 - change (derives G(scope_at B S p(Var 0)(sort(Var 1))));sc.
 - change (derives G(scope_at B S p(Var 0)(sort(Var 2))));sc.
 - exact xx.
 - exact yy.
 - eapply AgreementSelectorScope.side_scope; eassumption.
 - destruct f;[change (derives G(scope_at B S p(Var 0)(sel 4 3)))|change (derives G(scope_at B S p(Var 0)(sel 4 2)))|change (derives G(scope_at B S p(Var 0)(sel 4 1)))|change (derives G(scope_at B S p(Var 0)(sel 4 0)))];sc.
 - destruct f;[change (derives G(scope_at B S p(Var 0)(dots 3(sort(Var 1)))))|
   change (derives G(scope_at B S p(Var 0)(sel 3 2)))|change (derives G(scope_at B S p(Var 0)(sel 3 1)))|
   change (derives G(scope_at B S p(Var 0)(sel 3 0)))];sc.
 - destruct f;[change (derives G(scope_at B S p(Var 0)(dots 2(sort(Var 1)))))|
   change (derives G(scope_at B S p(Var 0)(dots 2(sort(Var 2)))))|change (derives G(scope_at B S p(Var 0)(sel 2 1)))|
   change (derives G(scope_at B S p(Var 0)(sel 2 0)))];sc.
 - destruct f;[change (derives G(scope_at B S p(Var 0)(dots 1(sort(Var 1)))))|
   change (derives G(scope_at B S p(Var 0)(dots 1(sort(Var 2)))))|change (derives G(scope_at B S p(Var 0)(dots 1(Var 3))))|
   change (derives G(scope_at B S p(Var 0)(sel 1 0)))];sc.
Qed.
End Projection.
Print Assumptions write.
