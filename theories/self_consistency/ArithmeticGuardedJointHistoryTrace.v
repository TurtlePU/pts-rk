(** Construct the requested subject history in the original shared pass
    graph, using the remaining part of a physical tower segment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticParallelPassBounds ArithmeticParallelPassExistence ArithmeticParallelPassData ArithmeticParallelRoundStep
 ArithmeticParallelRoundSyntax ArithmeticParallelRoundResources ArithmeticParallelRounds ArithmeticNormalHistorySyntax ArithmeticTowerRowSyntax ArithmeticTowerSyntax
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticProjectedRawInput
 ArithmeticAdditionCancellation ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameWitnesses ArithmeticParallelPassObservation ArithmeticGuardedSubstitutionSweep
 ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistorySupply.
Module ArithmeticGuardedJointHistoryTrace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticGuardedJointHistorySyntax.ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistorySupply.ArithmeticGuardedJointHistorySupply.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation seg:=ArithmeticTowerSyntax.segment. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation runs:=ArithmeticParallelPassBounds.runs. Local Abbreviation scopes:=ArithmeticParallelPassBounds.scopes.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation trace:=ArithmeticParallelRoundSyntax.trace.
Local Abbreviation setup:=ArithmeticParallelRoundStep.setup.
Record layout (p:nat->term) M (q:nat->term):=Layout {
 run_capacity:p 8=runs M; pass_table:p 9=q 4; scope_capacity:p 11=scopes M; scope_table:p 12=q 2 }.
Definition layout_up p M q f (I:layout p M q):layout (ren f p)(rn f M)(ren f q).
Proof. destruct I as [a b c d];constructor;unfold ren;rewrite ?a,?b,?c,?d,?ArithmeticParallelPassBounds.runs_rename,?ArithmeticParallelPassBounds.scopes_rename;reflexivity. Defined.
Definition inputs p i b a x:=And (Le i (p 1))(And(body_digit p i b)(And(arg_digit p i a)
 (And(raw (p 6)(p 7)b a x)(And(scoped (p 11)(p 12)(Succ(p 0))b)(scoped (p 11)(p 12)(p 0)a))))).
Lemma inputs_ren p i b a x f:rename_formula f (inputs p i b a x)=inputs (ren f p)(rn f i)(rn f b)(rn f a)(rn f x).
Proof. unfold inputs,body_digit,arg_digit,scoped;cbn [rename_formula];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticGuardedSubstitutionSweep.raw_ren,!fact_rename;reflexivity. Qed.
Definition open_trace G h M B T q n x i X (tr:derives G (trace (setup h M B T n q)x i))
 (go:forall J f,mv G J f->forall u L,derives J (hist (rn f (runs M))(rn f (q 4))(rn f n)(rn f x)u(rn f i)L)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact tr];unfold ArithmeticQuantifierBlocks.raise.
 eapply (go _ (fun j=>2+j)(ArithmeticSourceModelWitnesses.under_block _ _ _ _)(Var 1)(Var 0));rewrite ArithmeticParallelPassBounds.runs_rename;apply here.
Defined.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Theorem witness G p h M B T q j w i b a x (I:layout p M q)(mr:derives G (ready M q))(sg:derives G (seg h M B T))
 (room:derives G (Le (last j i)h))(dw:derives G (digit T B j w))(sz:derives G (Le (Add(p 0)x)w))
 (sx:sc G (p 0)x)(at0:derives G (inputs p i b a x)):derives G (request p i b a).
Proof.
 assert (small:derives G (Le w M)).
 { eapply and_left;eapply ArithmeticTowerRowSyntax.node_value;[eapply ArithmeticTowerRowSyntax.segment_node;[exact sg|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact room]]|exact dw]. }
 destruct sx as [V [R [vm sv]]].
 pose (s:=ArithmeticParallelPassExistence.scoped G V R M q (p 0)x vm mr (transitive _ _ _ _ sz small) sv).
 pose (run:=ArithmeticParallelRounds.run G h M B T (p 0)q i j w x mr sg (and_intro _ _ _ room (and_intro _ _ _ dw (and_intro _ _ _ sz s)))).
 eapply (open_trace G h M B T q (p 0)x i _ run);intros J f move u L H;rewrite request_ren.
 destruct I as [rr pq ss sq].
 assert (scope0:derives G (scoped (p 11)(p 12)(p 0)x)) by (rewrite ss,sq;exact s).
 pose proof (move _ scope0) as sc0;unfold scoped in sc0;rewrite fact_rename in sc0.
 pose proof (move _ at0) as info;rewrite inputs_ren in info.
 eapply (build J (ren f p)(rn f i)(rn f b)(rn f a)(rn f x)u L);unfold data.
 repeat first [exact sc0|field info|solve [unfold ren;rewrite rr,pq;exact H]|apply and_intro].
Qed.
End ArithmeticGuardedJointHistoryTrace.
Print Assumptions ArithmeticGuardedJointHistoryTrace.witness.
