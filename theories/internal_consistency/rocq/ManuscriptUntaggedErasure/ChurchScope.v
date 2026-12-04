(** Scope in the receiving raw checker at every actual Church constructor. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticEquality ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticNumericConstructors ArithmeticPositiveCases
 ArithmeticTermTowerBounds ArithmeticNumeralDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticScopeCarrier ArithmeticCallBounds.
From ManuscriptArithmeticPass Require Workspace RawViews.
From ManuscriptArithmeticTyping Require Import TypingProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation sc:=RawViews.sc.
Local Ltac size:=vm_compute;lia.
Section Receiver.
Variables (G:list formula)(B W R:term).
Context (model:derives G(ArithmeticCheckerFacts.model W R(Succ W)))(room:derives G(Le(Workspace.price B)W)).
Local Lemma constant t (h:ArithmeticTermTowerBounds.height t<=256):derives G(Le(subst_term(fun _=>Zero)t)W).
Proof. eapply transitive;[apply Workspace.pay;[exact h|intro;apply zero]|exact room]. Qed.
Local Ltac closed t:=exact(constant t ltac:(size)).
Lemma digit n (h:n<=3):derives G(fact R(Succ W)Natural[nc n;numeral n]).
Proof.
 assert(one:derives G(fact R(Succ W) Positive[nc 1;numeral 1])) by
 (apply ArithmeticNumericConstructors.one;[exact model|closed(invoke Positive[nc 1;numeral 1])]).
 destruct n as [|[|[|[|n]]]];try lia.
 - apply ArithmeticNumericConstructors.zero;[exact model|closed(invoke Natural[nc 0;Zero])].
 - apply ArithmeticNumericConstructors.from_positive;[exact model|exact one|closed(invoke Natural[nc 1;numeral 1])].
 - apply ArithmeticNumericConstructors.from_positive;[exact model| |closed(invoke Natural[nc 2;numeral 2])].
   eapply two_equal;[apply eq_reflexivity|apply(ArithmeticNumeralDeductions.add 1 1)|].
   apply(ArithmeticNumericConstructors.digit _ false _ _ (nc 1)(numeral 1)model one).
   closed(invoke Positive[nc 2;Add(numeral 1)(numeral 1)]).
 - apply ArithmeticNumericConstructors.from_positive;[exact model| |closed(invoke Natural[nc 3;numeral 3])].
   eapply two_equal;[apply eq_reflexivity|apply successor,(ArithmeticNumeralDeductions.add 1 1)|].
   apply(ArithmeticNumericConstructors.digit _ true _ _ (nc 1)(numeral 1)model one).
   closed(invoke Positive[nc 3;Succ(Add(numeral 1)(numeral 1))]).
Qed.
Lemma address n t (N:derives G(Le n B))(T:derives G(Le t B)):derives G(Le(invoke Scope[n;t])W).
Proof. eapply transitive;[exact(ArithmeticScopeCarrier.field_limit _ _ _ _ N T)|].
 eapply transitive;[exact(Workspace.pay _ (invoke Scope[Var 0;Var 0])(fun _=>B) B ltac:(size)(fun _=>reflexive _ _))|exact room]. Qed.
Lemma numeral_sort n a i (N:derives G(Le n B))(T:derives G(Le(sort a)B))
 (num:derives G(fact R(Succ W)Natural[a;i])):derives G(sc W R n(sort a)).
Proof. exact(ArithmeticScopeConstructors.leaf _ false _ _ n _ i model num (eq_reflexivity _ _)(address _ _ N T)). Qed.
Lemma node k n a b (N:derives G(Le n B))(T:derives G(Le(binary(ArithmeticBinaryConstructors.tag k)a b)B))
 (left:derives G(sc W R n a))(right:derives G(sc W R(ArithmeticBinaryConstructors.next k n)b)):
 derives G(sc W R n(binary(ArithmeticBinaryConstructors.tag k)a b)).
Proof. exact(ArithmeticScopeConstructors.node _ k _ _ _ _ _ model left right(address _ _ N T)). Qed.
Local Ltac descend H:=
 lazymatch type of H with
 | derives _ (Le (binary ?tag ?u ?v) _)=>
 let U:=fresh in let V:=fresh in
 pose(U:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.first_bound G tag u v))H);
 pose(V:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.second_bound G tag u v))H);
 try descend U;try descend V
 end.
Lemma tuple_row n a b c x y i j k (depth:derives G(Le(Succ n)B))
 (limit:derives G(Le(TypingProgram.tuple(sort a)(sort b)(sort c)x y)B))
 (I:derives G(fact R(Succ W)Natural[a;i]))(J:derives G(fact R(Succ W)Natural[b;j]))
 (K:derives G(fact R(Succ W)Natural[c;k]))(X:derives G(sc W R(Succ n)x))(Y:derives G(sc W R(Succ n)y)):
 derives G(sc W R n(TypingProgram.tuple(sort a)(sort b)(sort c)x y)).
Proof.
 pose(d:=ArithmeticCallBounds.forget_successor _ _ _ depth).
 unfold TypingProgram.tuple,lam,ap in limit|-*;descend limit.
 apply(node ArithmeticBinaryConstructors.LamNode);[exact d|exact limit|eapply numeral_sort;[exact d|assumption|exact(digit 2 ltac:(lia))]|].
 repeat first[exact X|exact Y|apply(node ArithmeticBinaryConstructors.AppNode);[exact depth|assumption| |]|
 eapply numeral_sort;[exact depth|assumption|first[exact I|exact J|exact K]]|
 eapply(ArithmeticScopeConstructors.leaf _ true);[exact model|exact(digit 0 ltac:(lia))|apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply address;assumption]].
Qed.
End Receiver.
