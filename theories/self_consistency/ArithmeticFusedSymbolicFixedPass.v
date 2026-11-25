(** Both genuine child pass queries fit under their literal parent, including
    the increased binder depth. Thus a virtual identity on a normal child
    can be realized in the original pass table at this very step. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticBinaryConstructors ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticCallCongruence ArithmeticWorkerBodyParallelProgram
 ArithmeticGreedyProjectionObserver ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticDiscreteOrder ArithmeticFactTransport.
Module ArithmeticFusedSymbolicFixedPass.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs. Local Abbreviation pass:=ArithmeticParallelPassObservation.actual.
Definition grow G a b c d (ab:derives G (Le (Succ a) b))(cd:derives G (Le c d)):derives G (Le (Succ(pair_term a c))(pair_term b d)).
Proof. eapply ArithmeticPairDeductions.ordered,left_equality;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticAdditionOrder.monotone;assumption]. Defined.
Definition first G tag n a b x y:derives G (Le (query n a x)(query n (binary tag a b)(binary tag x y))).
Proof. do 2 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]).
 apply ArithmeticStructuralCallBounds.pair_monotone;[|
 apply ArithmeticStructuralCallBounds.pair_monotone;[|apply reflexive]].
 all:eapply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.first_bound.
Defined.
Definition second G tag n a b x y:derives G (Le (query (Succ n) b y)(query n (binary tag a b)(binary tag x y))).
Proof.
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.ordered].
 eapply left_equality.
 - eapply transitivity;[apply arithmetic,addition_successor|]. eapply transitivity;[apply successor,arithmetic,addition_successor|].
   apply successor,symmetry,ArithmeticSuccessorDeductions.left_successor.
 - apply ArithmeticAdditionOrder.right_monotone. eapply ArithmeticOrderDeductions.transitive.
   + apply ArithmeticSuccessorDeductions.successor_monotone,grow;[apply reflexive|apply reflexive].
   + apply grow;[apply ArithmeticStructuralCallBounds.second_double|apply ArithmeticStructuralCallBounds.pair_monotone;[|apply reflexive]].
     eapply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.second_bound.
Defined.
Definition realize G p n t u (mp:derives G (frm p))(v:derives G (obs p n t u))(pay:derives G (Le (query n t u)(p 0))):derives G (pass p n t u).
Proof.
 eapply or_elim;[exact v| |apply here].
 match goal with |-derives (?C::?J) _=>pose (fix0:=and_left _ _ _ (here J C));pose (eq:=and_right _ _ _ (here J C)) end.
 eapply ArithmeticFactTransport.transport;[|eapply ArithmeticWorkerBodyParallelProgram.fixed;[do 2 eapply and_right;apply under;exact mp|
 eapply ArithmeticGreedyProjectionObserver.promote;[apply under;exact mp|exact fix0]|]].
 - repeat first [split|exact tt|apply eq_reflexivity|exact eq].
 - eapply left_equality;[|apply under;exact pay]. apply ArithmeticFactTransport.call_equal;
   repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact eq].
Defined.
End ArithmeticFusedSymbolicFixedPass.
Print Assumptions ArithmeticFusedSymbolicFixedPass.first.
Print Assumptions ArithmeticFusedSymbolicFixedPass.second.
Print Assumptions ArithmeticFusedSymbolicFixedPass.realize.
