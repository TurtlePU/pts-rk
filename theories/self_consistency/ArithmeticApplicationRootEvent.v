(** Record the genuine contraction, its source caller, both returned operands,
    and a length-zero suffix at the exact output of the contracted pass. *)
From Stdlib Require Import Lists.List Arith.Compare_dec Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteInduction ArithmeticOccurrenceWordSuffix ArithmeticRetainedRouteSyntax ArithmeticApplicationRouteSplitSetup ArithmeticApplicationRouteSplitSyntax ArithmeticApplicationRouteSuffix ArithmeticFirstApplicationReturn ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases.
Module ArithmeticApplicationRootEvent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticApplicationRouteSplitSyntax.ArithmeticApplicationRouteSplitSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation app:=(binary TApp).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation seed:=ArithmeticApplicationRouteSplitSetup.seed.
Local Abbreviation head:=ArithmeticOccurrenceRouteInduction.head.
Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation graph:=ArithmeticLiftedPassProgram.fact.
Local Abbreviation obs:=ArithmeticLiftedPassCases.observations.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Definition with_time (s:fs) t w i:=match i with 18=>t|19=>w|_=>s i end.
Theorem record G p d w n u a s (M:derives G (seed p))(B:forall i,i<18->derives G (Le(s i)(p 7)))
 (N:derives G (Eq (s 0)n))(U:derives G (Eq (s 12)u))(A:derives G (Eq (s 13)a))(F:derives G (obs (pass p) beta s))
 (P:derives G (head p d w (s 0)(app (s 1)(s 2))(mark(s 5)(s 3)(s 4))))(R:derives G (graph (p 6)(p 7)(s 0)(app(s 1)(s 2))(mark(s 5)(s 3)(s 4))(s 12)(s 13)))
 (L:derives G (live p (p 12)(Succ d)w (p 14)(p 17)(p 19)(s 0)(lam(s 7)(s 11))(bind(s 14)(s 15)(s 16)(s 17))))(X:derives G (live p (p 12)(Succ d)w (p 14)(p 18)(p 20)(s 0)(s 8)(s 10))):derives G (output p (Succ d) w n u a).
Proof.
 pose proof (and_left _ _ _ M) as funds.
 assert (coords:forall i,i<18->derives G (Le(s i)(p 12))) by (intros i h;eapply transitive;[exact (B i h)|get funds]).
 pose (t:=with_time s d w).
 eapply (ArithmeticApplicationRouteSuffix.pack_suffix G p (Succ d) w n u a t Zero Zero).
 - intros i h;destruct (lt_dec i 18) as [prior|after].
   + replace (t i) with (s i) by (unfold t,with_time;do 18 (destruct i as [|i];[reflexivity|]);lia).
     eapply (ArithmeticOccurrenceRouteBudget.local G p (p 12)(p 13));[get funds|apply ArithmeticOccurrenceRouteBudget.small;apply coords;exact prior].
   + destruct (Nat.eq_dec i 18) as [->|other];[|assert (i=19) as -> by lia];apply reflects;first [exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 1 P)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 2 P)].
 - apply and_intro;[exact P|apply and_intro;[exact R|apply and_intro;[exact F|apply and_intro;assumption]]].
 - apply ArithmeticOccurrenceWordSuffix.start.
 - apply zero.
 - eapply ArithmeticFirstApplicationReturn.current;[exact N|exact U|exact A|eapply (ArithmeticOccurrenceRouteLive.start _ _ _ (p 13));[exact funds|apply and_intro;[apply coords;lia|apply and_intro;apply coords;lia]]].
Qed.
End ArithmeticApplicationRootEvent.
Print Assumptions ArithmeticApplicationRootEvent.record.
