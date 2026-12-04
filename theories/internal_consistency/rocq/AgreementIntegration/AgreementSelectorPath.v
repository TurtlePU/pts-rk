(** Fixed-length contextual paths in one receiver. The price counts the
    actual SAppLeft, EReduce, and ETrans addresses, including intermediates. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticCallBounds ArithmeticTermTowerBounds ArithmeticOrderDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require EquationStorage.
From AgreementIntegration Require Import AgreementApplicationResult AgreementSelectorBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation slots xs:=(fun i=>nth i xs Zero).
Fixpoint tier j W:=match j with 0=>W|S j=>Workspace.price(tier j W)end.
Lemma tiers G W i j:i<=j->derives G(Le(tier i W)(tier j W)).
Proof. induction j as [|j ih];intro le;[replace i with 0 by lia;apply reflexive|].
 destruct(Nat.eq_dec i (S j))as [->|ne];[apply reflexive|eapply transitive;[apply ih;lia|apply(ArithmeticTermTowerBounds.increasing 256)]]. Qed.
Definition paid G V K W j op n s t:={e:term &
 (derives G(fact K(Succ V)op[n;e;s;t])*derives G(Le(invoke op[n;e;s;t])(tier j W)))%type}.
Definition copy G V K W i j op n s t (le:i<=j)(h:paid G V K W i op n s t):paid G V K W j op n s t.
Proof. destruct h as [e [r b]];exists e;split;[exact r|exact(transitive _ _ _ _ b (tiers _ _ _ _ le))]. Defined.
Definition pf G op xs j b (h:derives G(Le(invoke op xs)b)):derives G(Le(nth j xs Zero)b):=
 transitive _ _ _ _ (ArithmeticCallBounds.call_field G op xs j) h.
Definition begin_beta G V K W n A b u x
 (p:EquationStorage.written G V K(Workspace.price W) contract (slots[n;A;b;u;x])):
 paid G V K W 1 Context n(ap(lam A b)u)x.
Proof. exists(ticket A b u);exact p. Defined.
Section Receiver.
Variables (G:list formula)(W R V K n:term)(max:nat)(M:derives G(TypingProgram.model V R(Succ W)K))(space:derives G(Le(tier max W)V)).
Local Definition room j (le:j<=max):derives G(Le(tier j W)V):=transitive _ _ _ _ (tiers _ _ _ _ le) space.
Definition operator j s t a (le:S j<=max)(p:paid G V K W j Context n s t)(a0:derives G(scope R W n a)):
 paid G V K W (S j) Context n(ap s a)(ap t a).
Proof.
 destruct p as [e [r b]]. exists(binary SAppLeft e a).
 apply(EquationStorage.store G V R(Succ W) K(tier j W)(left app)(slots[n;e;s;t;a]) M);
 [|exact(room _ le)|exact(and_intro _ _ _ r(eq_reflexivity _ _))|exact(and_intro _ _ _ a0(eq_reflexivity _ _))].
 intros [|[|[|[|[|[|i]]]]]];cbn [nth];first[exact(pf _ _ _ 0 _ b)|exact(pf _ _ _ 1 _ b)|exact(pf _ _ _ 2 _ b)|exact(pf _ _ _ 3 _ b)|apply zero|idtac].
 exact(transitive _ _ _ _ (field _ _ _ _ _ 1 a0)(tiers G W 0 j ltac:(lia))).
Defined.
Definition single j s t (le:S j<=max)(p:paid G V K W j Context n s t):paid G V K W(S j) Tree n s t.
Proof.
 destruct p as [e [r b]];exists(unary EReduce e).
 apply(EquationStorage.store G V R(Succ W) K(tier j W)reduce(slots[n;e;s;t]) M);
 [|exact(room _ le)|exact(and_intro _ _ _ r(eq_reflexivity _ _))|apply eq_reflexivity].
 intros [|[|[|[|[|i]]]]];cbn [nth];first[exact(pf _ _ _ 0 _ b)|exact(pf _ _ _ 1 _ b)|exact(pf _ _ _ 2 _ b)|exact(pf _ _ _ 3 _ b)|apply zero].
Defined.
End Receiver.
Section Signed.
Variables (G:list formula)(W R m V K n:term)(max:nat)(M:derives G(TypingProgram.model V R m K))(space:derives G(Le(tier max W)V)).
Definition reverse j s t (le:S j<=max)(p:paid G V K W j Tree n s t):paid G V K W(S j)Tree n t s.
Proof.
 destruct p as [e [r b]];exists(unary ESym e).
 apply(EquationStorage.store G V R m K(tier j W)sym(slots[n;e;s;t]) M);
 [|exact(transitive _ _ _ _ (tiers _ _ _ _ le)space)|exact(and_intro _ _ _ r(eq_reflexivity _ _))|apply eq_reflexivity].
 intros [|[|[|[|[|i]]]]];cbn [nth];first[exact(pf _ _ _ 0 _ b)|exact(pf _ _ _ 1 _ b)|exact(pf _ _ _ 2 _ b)|exact(pf _ _ _ 3 _ b)|apply zero].
Defined.
Definition join_at i j s t u (le:S(Nat.max i j)<=max)(p:paid G V K W i Tree n s t)(q:paid G V K W j Tree n t u):
 paid G V K W(S(Nat.max i j))Tree n s u.
Proof.
 destruct (copy _ _ _ _ _ _ _ _ _ _ (Nat.le_max_l i j)p)as [e [l lb]].
 destruct (copy _ _ _ _ _ _ _ _ _ _ (Nat.le_max_r i j)q)as [d [r rb]].
 exists(binary ETrans e d).
 apply(EquationStorage.store G V R m K(tier(Nat.max i j)W)trans(slots[n;e;d;s;t;u]) M);
 [|exact(transitive _ _ _ _ (tiers _ _ _ _ le)space)|exact(and_intro _ _ _ l(and_intro _ _ _ r(eq_reflexivity _ _)))|apply eq_reflexivity].
 intros [|[|[|[|[|[|[|k]]]]]]];cbn [nth];first[exact(pf _ _ _ 0 _ lb)|exact(pf _ _ _ 1 _ lb)|exact(pf _ _ _ 1 _ rb)|
 exact(pf _ _ _ 2 _ lb)|exact(pf _ _ _ 3 _ lb)|exact(pf _ _ _ 3 _ rb)|apply zero].
Defined.
End Signed.
Definition join G W R V K n max:=join_at G W R (Succ W) V K n max.
Print Assumptions join.
