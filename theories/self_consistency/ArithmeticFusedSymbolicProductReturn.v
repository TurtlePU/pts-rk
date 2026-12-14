(** Reassemble a product at an arbitrary reachable cutoff from exactly the
    normalized domain and codomain formations. Each child's normality is
    recovered independently from its own physical ReadN certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicReachedSort ArithmeticFusedSymbolicProductSource
 ArithmeticFusedSymbolicRecursiveBinder ArithmeticCapturedBinderRows ArithmeticReadbackNormalTransport ArithmeticNormalCarrier ArithmeticFusedZeroBinderPrice
 ArithmeticTermTowerBounds ArithmeticProductEndpointTyping ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticArgumentPruning ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticFactTransport.
Module ArithmeticFusedSymbolicProductReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation srt:=(unary TSort).
Local Abbreviation state:=ArithmeticFusedSymbolicSite.state. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation radius:=ArithmeticFusedSymbolicTargetWindow.radius. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation fields:=ArithmeticFusedSymbolicProductSource.fields.
Local Abbreviation children:=ArithmeticFusedSymbolicRecursiveBinder.children. Local Abbreviation cell:=ArithmeticFusedSymbolicRecursiveBinder.cell.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition normal G Q Z n k U t raw h z (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))
 (rr:derives G (row Q n k U t raw h z)):derives G (nf Z n z).
Proof.
 eapply (ArithmeticReadbackNormalTransport.readback_normal G true);[field incl| |exact (original_model _ _ mq)|exact (original_model _ _ mz)|
 exact (normal_model _ _ mq)|exact (normal_model _ _ mz)|exact (and_right _ _ _ rr)].
 pose (B:=normal_bound Q). pose (K:=height (ArithmeticNormalCarrier.limit (Var 0))).
 eapply transitive;[exact (ArithmeticFusedZeroBinderPrice.one _ K ArithmeticNormalCarrier.limit_subst eq_refl G B B (reflexive _ _))|].
 eapply transitive;[apply (height_monotone K 128);unfold K;vm_compute;repeat constructor|].
 eapply transitive;[apply increasing|exact (and_right _ _ _ pay)].
Qed.
Definition build G Q Z p j n C k U A B T x h z r D a av b bv c cv v L H
 (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))
 (source:derives G (fields Q j (Succ n)C A B T a av b bv c cv))(ops:derives G (children Q p false n k U A B x h z r v L H))
 (nn:derives G (Le n (radius(normal_bound Q))))(dd:derives G (Le D (radius(normal_bound Q))))
 (zz:derives G (Le z (radius(normal_bound Q))))(cn:derives G (Le c (radius(normal_bound Q))))
 (dom:derives G (ty Z n D(v 5)(srt a)))(cod:derives G (ty Z (Succ n)(xt D(v 5))(v 6)(srt b))):derives G (ty Z n D z(srt c)).
Proof. pose (shape:=and_left _ _ _ (and_right _ _ _ ops)). pose (cap:=radius(normal_bound Q)).
 assert (pn:derives G (Le (pi(v 5)(v 6))cap)) by (eapply left_equality;[exact shape|exact zz]).
 assert (dn:derives G (nf Z n (v 5))).
 { eapply (normal G Q Z n k U A (v 1)(v 3)(v 5));[exact mq|exact mz|exact incl|exact pay|].
   exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ops)))))))). }
 assert (bn:derives G (nf Z (Succ n)(v 6))).
 { eapply (normal G Q Z (Succ n)(Succ k)(v 0)B(v 2)(v 4)(v 6));[exact mq|exact mz|exact incl|exact pay|].
   eapply and_left;eapply and_right;do 6 eapply and_right;exact ops. }
 assert (built:derives G (ty Z n D (pi(v 5)(v 6))(srt c))).
 { eapply and_left;eapply (ArithmeticProductEndpointTyping.product G Z cap n D (v 5)(v 6)a av b bv c cv);
   [exact mz|field pay|field pay|exact nn|exact dd|
   exact pn|exact cn|apply and_intro;assumption|apply and_intro;assumption| | | |].
   all: eapply ArithmeticTypedSourceTransfer.numeric;[exact incl|field source]. }
 pose (z0:=symmetry _ _ _ shape);eapply ArithmeticFactTransport.transport;[|exact built];eqs.
Qed.
Definition typed G Q Z p q s D A B j a av b bv c cv v L H
 (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))
 (st:derives G (state Q p q s))(w:derives G (win (normal_bound Q)(s 1)D))
 (source:derives G (fields Q j (Succ(s 0))(s 1)A B (s 5)a av b bv c cv))
 (ops:derives G (children Q p false (s 0)(s 2)(s 3)A B(s 6)(s 7)(s 8)(s 12)v L H))
 (dom:derives G (ty Z (s 0)D(v 5)(srt a)))(cod:derives G (ty Z (Succ(s 0))(xt D(v 5))(v 6)(srt b))):derives G (ty Z (s 0)D(s 8)(s 11)).
Proof.
 pose (classifier:=ArithmeticFusedSymbolicReachedSort.fixed G Q (s 0)(s 2)(s 3)(s 5)(s 9)(s 10)(s 11)c mq
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st))))) (and_left _ _ _ source)).
 pose (bs:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ st). pose (W:=normal_bound Q). pose (cap:=radius W).
 assert (room:derives G (Le W cap)) by apply increasing.
 assert (cn:derives G (Le c cap)).
 { eapply transitive;[unfold srt,unary;apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
   eapply left_equality;[apply symmetry;exact classifier|]. eapply transitive;[field bs|exact room]. }
 assert (built:derives G (ty Z (s 0)D(s 8)(srt c))).
 { eapply (build G Q Z p j (s 0)(s 1)(s 2)(s 3)A B(s 5)(s 6)(s 7)(s 8)(s 12)D a av b bv c cv v L H);
   [exact mq|exact mz|exact incl|exact pay|exact source|exact ops|eapply transitive;[field bs|exact room]|eapply ArithmeticFusedSymbolicTargetWindow.bound;[exact w|field bs]|
   eapply transitive;[field bs|exact room]|exact cn|exact dom|exact cod]. }
 eapply ArithmeticFactTransport.transport;[|exact built];eqs.
Qed.
End ArithmeticFusedSymbolicProductReturn.
Print Assumptions ArithmeticFusedSymbolicProductReturn.typed.
