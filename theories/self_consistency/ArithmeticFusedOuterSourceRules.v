(** These are the original application's two modes and the original beta rule.
    Each supplies the compact output and its two actual greedy observations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticFusedOuterSourceSelect ArithmeticFusedOuterSourceRows ArithmeticFusedOuterSourcePass ArithmeticFusedOuterSourceTrace
 ArithmeticSourceBinderOffsets ArithmeticFusedOuterApplicationFamily ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom
 ArithmeticSourceApplicationObservations ArithmeticSourceApplicationSelection ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceParallelContractum
 ArithmeticSourceLocations ArithmeticEquality ArithmeticWorkerTransportNeutral ArithmeticMaximumFunctionality ArithmeticSelectedCodomainLeaves ArithmeticHereditaryNormalSetup.
Module ArithmeticFusedOuterSourceRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation one:=(Succ Zero). Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation joint:=ArithmeticFusedOuterSourceTrace.joint. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work.
Local Abbreviation choices:=ArithmeticFusedOuterSourceSelect.root_case. Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation method:=ArithmeticFusedOuterApplicationFamily.physical. Local Abbreviation sub:=ArithmeticTypedSourceParallelEntries.subject.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition beta (run:method) G e a b c r d i k w p wa wc wt wx v q j h u z lo hi budget X
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (mx:derives G (ArithmeticMaximumFunctionality.view (Succ lo) hi (p 12)))(low:derives G (Le (p 12) one))
 (use:derives G (joint (share v q)(p 2)(wt 7)(wc 7)(wx 7) u z)->
 choices true G (at_model w)(p 2)(p 3)(wa 7)(wx 7)budget(wt 7)(wc 7)(p 13) X):derives G X.
Proof.
 pose (trace:=ArithmeticFusedOuterSourceTrace.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs (ArithmeticFusedOuterSourcePass.grade _ _ _ _ mx low)).
 pose (rows:=ArithmeticFusedOuterSourceRows.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs low).
 pose (room:=ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 eapply (ArithmeticFusedOuterSourceSelect.run run true);[exact (ArithmeticSourceBetaCommonRoom.source_model _ _ _ _ _ _ room)|field rows|exact low|
 unfold work,ArithmeticSelectedCodomainLeaves.sorted;repeat first [field rows|apply and_intro]|exact (use trace)].
Defined.
Definition both (mode:option ArithmeticWorkerTransportNeutral.kind):=match mode with None=>true|Some _=>false end.
Definition application_work G b e mid stop r d h C p w s mode v q j k u z
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z):
 derives G (work (both mode) (at_model mid)(p 0)(p 1)(w 10)(sub mode w)(w 11)(w 16)).
Proof.
 destruct obs as [base ch digit frame su co]. destruct base as [ce sg fund en rest head sb gr old].
 pose (m:=ArithmeticSourceApplicationSelection.input _ _ _ fund).
 pose (parts:=ArithmeticTypedSourceParallelEntries.selected G (at_model mid) p w mode m ch).
 pose (typed:=ArithmeticSourceApplicationObservations.source_type G (at_model mid) p w mode m ch).
 pose (types:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ ch))))).
 destruct mode as [kind|];unfold both,work,ArithmeticSelectedCodomainLeaves.sorted;
 repeat first [exact typed|field parts|field types|apply eq_reflexivity|apply and_intro].
Defined.
Definition application (run:method) G b e mid stop r d h C p w s mode v q j k u z lo hi budget X
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z)
 (mx:derives G (ArithmeticMaximumFunctionality.view (Succ lo) hi (w 15)))(low:derives G (Le (w 15) one))
 (use:derives G (joint (share v q)(p 0)(sub mode w)(w 11)(w 2) u z)->
 choices (both mode) G (at_model mid)(p 0)(p 1)(w 10)(w 2)budget(sub mode w)(w 11)(w 16) X):derives G X.
Proof.
 pose (trace:=ArithmeticFusedOuterSourceTrace.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs (ArithmeticFusedOuterSourcePass.grade _ _ _ _ mx low)).
 pose (rows:=application_work _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose (input:=ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 destruct obs as [base ch digit frame su co]. destruct base as [ce sg fund en rest head sb gr old].
 eapply ArithmeticFusedOuterSourceSelect.run;[exact run|exact (ArithmeticSourceApplicationSelection.input _ _ _ fund)|exact input|exact low|exact rows|exact (use trace)].
Defined.
End ArithmeticFusedOuterSourceRules.
Print Assumptions ArithmeticFusedOuterSourceRules.beta.
Print Assumptions ArithmeticFusedOuterSourceRules.application.
