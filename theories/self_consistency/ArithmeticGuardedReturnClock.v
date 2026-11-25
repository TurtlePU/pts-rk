(** Read the clock transition from the two actual return rows. Restart
    a newly exposed head at the full available typing table. For a literal
    head, extract its binder rule at the preceding stage of the supplied
    source occurrence, together with the shared table of both children. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticTypingRowDescent ArithmeticGuardedPlateauSource ArithmeticGuardedPlateauDescent
 ArithmeticGuardedMixedChain ArithmeticGuardedMixedCharge ArithmeticGuardedReturnCost ArithmeticGuardedReturnStream.
Module ArithmeticGuardedReturnClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation link:=ArithmeticGuardedMixedChain.link. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation key:=ArithmeticGuardedPlateauDescent.key. Local Abbreviation lower O k x:=(ArithmeticTypingRowDescent.result false O k x).
Local Abbreviation common:=ArithmeticGuardedPlateauSource.common.
Section Actual.
Context (G:list formula) (k l i j:term) (e:link G k l i j).
Let Q:=ArithmeticGuardedMixedChain.target _ _ _ _ _ e. Let s:=ArithmeticGuardedMixedChain.new _ _ _ _ _ e.
Let c:=ArithmeticGuardedMixedChain.body1 _ _ _ _ _ e. Let mark:=ArithmeticGuardedMixedChain.charged _ _ _ _ _ e.
Let ann:=ArithmeticGuardedMixedChain.ann _ _ _ _ _ e. Let child:=ArithmeticGuardedMixedChain.child _ _ _ _ _ e.
Let n:=Succ (s 0). Let D:=binary GExtend (s 1)(s 3). Let T:=s 4.
Definition after p:=if mark then low Q else p.
Definition next_source p:=if mark then lower Q (low Q) (key n D c T) else common Q p n D ann child T.
Definition seen p:=lower Q (Succ p) (key n D c T).
Definition guard p:=if mark then Eq Zero Zero else seen p.
Definition observed p cap:=
 And (ArithmeticGuardedReturnCost.clock _ _ _ _ _ e cap (Succ p) (after p))
 (And (Le (after p) cap) (next_source p)).
Let mq:=ArithmeticGuardedMixedChain.checked _ _ _ _ _ e.
Let later:=ArithmeticGuardedMixedChain.second _ _ _ _ _ e.
Let typed:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ later))).
Definition select p cap (fit:derives G (Le (Succ p) (low Q))) (max0:derives G (Le (low Q) cap))
 (occ:derives G (guard p)):derives G (observed p cap).
Proof.
 pose proof (ArithmeticGuardedMixedChain.shape _ _ _ _ _ e) as shape;change (derives G (ArithmeticGuardedMixedCharge.head mark c ann child)) in shape.
 unfold observed,ArithmeticGuardedReturnCost.clock,after,next_source,guard in *;fold mark.
 destruct mark;cbn [ArithmeticGuardedMixedCharge.head] in shape.
 - apply and_intro;[exact max0|apply and_intro;[exact max0|apply ArithmeticTypingRowDescent.from_typing;[exact mq|exact typed]]].
 - apply and_intro;[apply reflexive|apply and_intro;[apply ArithmeticCallBounds.forget_successor;exact (transitive _ _ _ _ fit max0)|]].
   assert (equal:derives G (Eq (key n D c T) (ArithmeticGuardedPlateauSource.code n D ann child T))).
   { eapply ArithmeticFactTransport.call_equal;repeat first [split|exact (and_left _ _ _ shape)|apply eq_reflexivity|exact tt]. }
   eapply ArithmeticGuardedPlateauSource.descend;[exact fit|eapply left_equality;[apply successor;exact equal|exact (and_left _ _ _ typed)]|
   eapply ArithmeticGuardedPlateauDescent.recurred;[exact equal|exact occ]].
Defined.
Definition initial cap (m:derives G (Le (low Q) cap)):derives G (observed (normal_bound Q) cap).
Proof.
 apply select;[apply reflexive|exact m|]. unfold guard;destruct mark;[apply eq_reflexivity|].
 exact (ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mq typed).
Defined.
Definition progress p cap start pos (fit:derives G (Le (Succ p) (low Q))) (max0:derives G (Le (low Q) cap))
 (occ:derives G (guard p)) (old:derives G (ArithmeticGuardedReturnStream.progress cap start pos k i (Succ p))):
 derives G (And (ArithmeticGuardedReturnStream.progress cap start (Succ pos) l j (after p)) (next_source p)).
Proof.
 pose (picked:=select _ _ fit max0 occ). apply and_intro;[exact (ArithmeticGuardedReturnStream.advance _ _ _ _ _ _ _ _ _ _ e old (and_left _ _ _ picked))|
 exact (and_right _ _ _ (and_right _ _ _ picked))].
Defined.
End Actual.
End ArithmeticGuardedReturnClock.
Print Assumptions ArithmeticGuardedReturnClock.select.
Print Assumptions ArithmeticGuardedReturnClock.progress.
