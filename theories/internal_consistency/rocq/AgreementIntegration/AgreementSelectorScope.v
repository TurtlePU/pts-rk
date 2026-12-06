(** Manufacture every intermediate selector scope from its syntax in a
    small original table. The three arbitrary raw endpoints have ordinary
    scopes; even the lifted domain used by the fourth beta is read from the
    pi code, not supplied as an intermediate receipt. *)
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
Definition native f:TaggedSyntax.select_type 0:=match f with first_grade=>TaggedSyntax.field1 0|second_grade=>TaggedSyntax.field2 0|
 domain=>TaggedSyntax.field3 0|codomain=>TaggedSyntax.field4 0 end.
Lemma actual f:AgreementChurchSelector.selector f=AgreementSelectorStep.selector_at(native f).
Proof. destruct f;reflexivity. Qed.
Lemma subst_lit c p:subst_term p(literal c)=literal c.
Proof. induction c;cbn [literal];[apply ArithmeticCallSyntax.numeral_subst|rewrite ArithmeticCallSyntax.pair_subst,IHc1,IHc2;reflexivity]. Qed.
Section Template.
Variables(G:list formula)(B S D:term)(p:nat->term).
Context (M:derives G(model B S(Succ B)))(regs:Workspace.small G p D)(room:derives G(Le(Workspace.price D)B)).
Local Abbreviation atp:= (subst_term p).
Definition scope_at k t:=scope S B(atp k)(atp t).
Local Definition fits k t:=ArithmeticTermTowerBounds.height(invoke Scope[k;t])<=256.
Local Definition head k t(h:fits k t):derives G(Le(invoke Scope[atp k;atp t])B).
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
Definition frame n a b xs i:=nth i[n;a;b;xs] Zero.
Section Projection.
Variables(G:list formula)(B S W R V K D n a b ga gb xs ys x y:term)(f:field_id).
Context (small:derives G(model B S(Succ B)))(large:derives G(model W R(Succ W)))(M:derives G(TypingProgram.model V R(Succ W)K))
 (le:derives G(Le B W))(sub_room:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))(room:derives G(Le(tier 11 W)V))
 (regs:Workspace.small G(frame n a b xs)D)(headroom:derives G(Le(Workspace.price D)B))(base:derives G(Le(scope_width 5)B))
 (a0:derives G(fact S(Succ B)Natural[a;ga]))(b0:derives G(fact S(Succ B)Natural[b;gb]))
 (X:derives G(lift R W x xs))(Y:derives G(lift R W y ys))
 (whole:derives G(scope S B n(pi_code a b xs ys)))(xx:derives G(scope S B n x))(yy:derives G(scope S B n y)).
Local Definition p:=frame n a b xs.
Local Definition nat_at i (h:code_size(encode_nat i)<=5):derives G(natrow S B i):=natural_row G 5 B S small base i h.
Local Definition xs_scope:derives G(scope S B(Succ n)xs).
Proof.
 pose(q:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ n dummy (pi_body a b xs ys) small whole).
 pose(v:=and_right _ _ _ q).
 unfold pi_body,spine in v.
 pose(l:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ (Succ n) _ _ small v).
 pose(l':=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ (Succ n) _ _ small(and_left _ _ _ l)).
 exact(and_right _ _ _ l').
Qed.
Local Ltac cost:=vm_compute;lia.
Local Ltac sc:=
 first [exact xs_scope
 |apply(sc_lam G B S D p small regs headroom);[cost|sc|sc]
 |eapply(sc_leaf G B S D p small regs headroom _ false);[cost|num|apply eq_reflexivity]
 |eapply(sc_leaf G B S D p small regs headroom _ true);[cost|num|repeat apply ArithmeticSuccessorDeductions.successor_monotone;apply ArithmeticOrderDeductions.zero]]
with num:=
 first [exact a0|exact b0|
 match goal with |-derives _ (fact _ _ Natural [subst_term _ (nc ?i);_])=>
  unfold nc;rewrite subst_lit;exact(nat_at i ltac:(vm_compute;lia)) end].
Lemma side_scope:derives G(scope S B n(AgreementChurchSelector.selector f)).
Proof. destruct f;[change (derives G(scope_at B S p(Var 0)(sel 5 3)))|change (derives G(scope_at B S p(Var 0)(sel 5 2)))|change (derives G(scope_at B S p(Var 0)(sel 5 1)))|change (derives G(scope_at B S p(Var 0)(sel 5 0)))];sc. Qed.
Theorem projection:paid G V K W 11 Tree n(ap(pi_code a b xs ys)(AgreementChurchSelector.selector f))(AgreementChurchSelector.result f a b x y).
Proof.
 eapply(AgreementChurchSelector.projection _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ small large M le sub_room room).
 - eapply ArithmeticOrderDeductions.transitive;[|exact le].
   eapply ArithmeticOrderDeductions.transitive;[|exact base].
   apply ArithmeticNumeralDeductions.order,AgreementBounds.cap_mono;lia.
 - eapply(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ le small large).
   destruct f;apply nat_at;vm_compute;lia.
 - exact X.
 - exact Y.
 - exact whole.
 - change (derives G(scope_at B S p(Var 0)(sort(nc 0))));sc.
 - change (derives G(scope_at B S p(Var 0)(sort(Var 1))));sc.
 - change (derives G(scope_at B S p(Var 0)(sort(Var 2))));sc.
 - exact xx.
 - exact yy.
 - exact side_scope.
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
Print Assumptions projection.
