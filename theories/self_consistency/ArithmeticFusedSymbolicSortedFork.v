(** At a reachable sorted product, the domain and codomain are strict
    branches of the very same path. Typing the domain pays formation of
    the extended target context before the codomain branch is opened. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSymbolicProductSource ArithmeticFusedSymbolicRecursiveBinder ArithmeticFusedSymbolicProductReturn ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicSortedChildren
 ArithmeticFusedSymbolicSortedReach ArithmeticFusedSymbolicSortedGraph ArithmeticFusedSymbolicSortedEdge ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicLambdaReturn
 ArithmeticTypingRowDescent ArithmeticCallBounds ArithmeticPairDeductions ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticFactTransport.
From Stdlib Require Import Lists.List.
Module ArithmeticFusedSymbolicSortedFork.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation state:=ArithmeticFusedSymbolicSortedSite.state. Local Abbreviation result:=ArithmeticFusedSymbolicSortedSite.result.
Local Abbreviation left:=ArithmeticFusedSymbolicSortedChildren.left. Local Abbreviation right:=ArithmeticFusedSymbolicSortedChildren.right.
Local Abbreviation link:=ArithmeticFusedSymbolicSortedEdge.link. Local Abbreviation path:=ArithmeticFusedSymbolicSortedGraph.path.
Local Abbreviation fields:=ArithmeticFusedSymbolicProductSource.fields. Local Abbreviation kids:=ArithmeticFusedSymbolicRecursiveBinder.children.
Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation radius:=ArithmeticFusedSymbolicTargetWindow.radius.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition domain (s:nat->term) j A a v L:=left j (s 1)(s 2)(s 3)(s 4)A a (s 10)(s 12)v L.
Definition codomain (s:nat->term) j A B b v K:=right j (s 1)(s 2)(s 3) A B b(s 10)(s 12)v K.
Section One.
Context (G:list formula)(Q Z:parameters)(p s:nat->term)(root j A B a av b bv c cv:term)(v:nat->term)(L K:term)
 (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))
 (ss:derives G (state Q Z p s))(hit:derives G (path Q Z p root s))(stamp:derives G (Eq (s 0)(Succ j)))(shape:derives G (Eq (s 5)(pi A B)))
 (source:derives G (fields Q j (Succ(s 1))(s 2)A B(srt(s 6))a av b bv c cv))
 (ops:derives G (kids Q p false (s 1)(s 3)(s 4)A B(s 7)(s 8)(s 9)(s 10)v L K)).
Definition predecessor:derives G (Le j(low Q)).
Proof. eapply ArithmeticCallBounds.forget_successor;eapply left_equality;[exact stamp|exact (and_left _ _ _ ss)]. Defined.
Definition first_state:derives G (state Q Z p (domain s j A a v L)).
Proof. eapply ArithmeticFusedSymbolicSortedChildren.domain;[exact predecessor|exact source|exact ops|eapply and_left;do 3 eapply and_right;exact ss|do 4 eapply and_right;exact ss]. Defined.
Definition left_edge:derives G (link false Q s (domain s j A a v L) B(v 6)).
Proof. unfold link,domain,left,ArithmeticFusedSymbolicSortedChildren.slots;cbn [nth];
 repeat first [exact stamp|exact shape|apply eq_reflexivity|field ops|apply and_intro]. Qed.
Definition first_path:derives G (path Q Z p root (domain s j A a v L)).
Proof. eapply ArithmeticFusedSymbolicSortedReach.extend;[exact ss|exact first_state|exact left_edge|exact hit]. Defined.
Definition second_state (d:derives G (result Z (domain s j A a v L))):derives G (state Q Z p (codomain s j A B b v K)).
Proof. eapply ArithmeticFusedSymbolicSortedChildren.codomain;[exact mq|exact mz|exact incl|exact pay|exact predecessor|exact source|exact ops|eapply and_left;do 3 eapply and_right;exact ss|exact d]. Defined.
Definition right_edge:derives G (link true Q s (codomain s j A B b v K) A(v 5)).
Proof. unfold link,codomain,right,ArithmeticFusedSymbolicSortedChildren.slots;cbn [nth];
 repeat first [exact stamp|exact shape|apply eq_reflexivity|field ops|apply and_intro]. Qed.
Definition second_path (d:derives G (result Z (domain s j A a v L))):derives G (path Q Z p root (codomain s j A B b v K)).
Proof. eapply ArithmeticFusedSymbolicSortedReach.extend;[exact ss|exact (second_state d)|exact right_edge|exact hit]. Defined.
Definition restore (d:derives G (result Z (domain s j A a v L)))(u:derives G (result Z (codomain s j A B b v K))):derives G (result Z s).
Proof.
 pose (W:=normal_bound Q);pose (cap:=radius W);pose (room:=ArithmeticTermTowerBounds.increasing 128 G W).
 pose (ty0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ ss)))).
 pose (read:=and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ss))))).
 pose (readbound:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [s 1;s 7;s 8;s 9]i read)).
 pose (srcbound:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ(s 1);s 2;s 5;srt(s 6)]i ty0)).
 assert (w:derives G (win W (s 2)(s 12))) by (eapply and_left;do 3 eapply and_right;exact ss).
 pose (dt:=ArithmeticFusedSymbolicTargetWindow.bound G W (s 2)(s 12)w (srcbound 1)).
 pose (sor:=and_left _ _ _ source).
 assert (grade:derives G (Le c cap)).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
   eapply left_equality;[exact sor|eapply transitive;[exact (srcbound 3)|exact room]]. }
 pose (built:=ArithmeticFusedSymbolicProductReturn.build G Q Z p j (s 1)(s 2)(s 3)(s 4)A B (srt(s 6))(s 7)(s 8)(s 9)(s 10)(s 12)a av b bv c cv v L K mq mz incl pay source ops
 (transitive _ _ _ _ (readbound 0) room) dt (transitive _ _ _ _ (readbound 3) room) grade d u).
 pose (e:=symmetry _ _ _ sor);eapply ArithmeticFactTransport.transport;[|exact built];eqs.
Qed.
Definition apply_children (previous:forall v,derives G (Eq (v 0)j)->derives G (state Q Z p v)->
 derives G (path Q Z p root v)->derives G (result Z v)):derives G (result Z s).
Proof. pose (d:=previous (domain s j A a v L)(eq_reflexivity _ _)first_state first_path).
 exact (restore d (previous (codomain s j A B b v K)(eq_reflexivity _ _)(second_state d)(second_path d))). Defined.
End One.
End ArithmeticFusedSymbolicSortedFork.
Print Assumptions ArithmeticFusedSymbolicSortedFork.restore.
