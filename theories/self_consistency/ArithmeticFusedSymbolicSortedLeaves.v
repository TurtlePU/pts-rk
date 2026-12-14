(** The only terminal obligations for a sorted product subtree are a
    variable or an application. A source lambda cannot have a sort
    classifier. A source sort retypes at the actual well-formed context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSortedHeadExclusion
 ArithmeticSortEndpointTyping ArithmeticTypingLeafValues ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicReachedSort ArithmeticFusedSymbolicLambdaReturn
 ArithmeticFusedSymbolicTargetWindow ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions ArithmeticTermTowerBounds ArithmeticFactTransport.
Module ArithmeticFusedSymbolicSortedLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation srt:=(unary TSort). Local Abbreviation lam:=(binary TLam). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation state:=ArithmeticFusedSymbolicSortedSite.state. Local Abbreviation result:=ArithmeticFusedSymbolicSortedSite.result.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation radius:=ArithmeticFusedSymbolicTargetWindow.radius. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition source G Q Z p s (st:derives G (state Q Z p s)):derives G (ty Q (Succ(s 1))(s 2)(s 5)(srt(s 6))).
Proof. exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ st)))). Defined.
Definition lambda G Q Z p s a b (mq:derives G (conditions Q))(st:derives G (state Q Z p s))(shape:derives G (Eq (s 5)(lam a b))):derives G Bot.
Proof. eapply (ArithmeticSortedHeadExclusion.lambda G Q (Succ(s 1))(s 2)a b(s 6) mq);eapply ArithmeticFactTransport.transport;[|exact (source _ _ _ _ _ st)];eqs. Qed.
Definition sort G Q Z p s a (mq:derives G (conditions Q))(mz:derives G (conditions Z))(pay:derives G (price Q Z))
 (st:derives G (state Q Z p s))(shape:derives G (Eq (s 5)(srt a))):derives G (result Z s).
Proof.
 pose (src:=source _ _ _ _ _ st);assert (lit:derives G (ty Q (Succ(s 1))(s 2)(srt a)(srt(s 6)))) by (eapply ArithmeticFactTransport.transport;[|exact src];eqs).
 pose (sc:=ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mq) lit).
 pose (row:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ st)))).
 pose (term:=ArithmeticFusedSymbolicReachedSort.fixed G Q (s 1)(s 3)(s 4)(s 5)(s 7)(s 8)(s 9)a mq row shape).
 pose (W:=normal_bound Q). pose (cap:=radius W). pose (r:=ArithmeticTermTowerBounds.increasing 128 G W).
 pose (bs:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [s 1;s 7;s 8;s 9] i (and_right _ _ _ row))).
 pose (ctx:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ(s 1);s 2;s 5;srt(s 6)]1 src)).
 assert (w:derives G (win W (s 2)(s 12))) by (eapply and_left;do 3 eapply and_right;exact st).
 pose (d:=ArithmeticFusedSymbolicTargetWindow.bound _ _ _ _ w ctx).
 assert (grade:derives G (Le a cap)).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
   eapply left_equality;[apply symmetry;exact term|exact (transitive _ _ _ _ (bs 3)r)]. }
 pose (room:=ArithmeticSortEndpointTyping.funding G Z Q cap (s 1)(s 12)a mz mq (and_left _ _ _ pay)(and_right _ _ _ pay)(transitive _ _ _ _ (bs 0)r)d grade).
 pose (wf:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))).
 pose (value:=ArithmeticSortEndpointTyping.any_context _ _ _ _ _ _ _ _ _ room wf lit).
 eapply ArithmeticFactTransport.transport;[|eapply and_left;exact value];eqs.
Qed.
End ArithmeticFusedSymbolicSortedLeaves.
Print Assumptions ArithmeticFusedSymbolicSortedLeaves.sort.
