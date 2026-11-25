(** A grade-one operand discharges a generated return directly in the
    original destination, also when the two readbacks are given as ordinary
    substitution and ReadN histories rather than greedy pass observations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticTypedSourceTransfer
 ArithmeticSourceBinderOffsets ArithmeticFusedOuterSourceSelect ArithmeticFusedOuterRootOutput ArithmeticFusedOuterRootIdentity ArithmeticFusedOuterSourceCases
 ArithmeticFusedOuterApplication ArithmeticFusedOuterCapturedEndpoint ArithmeticFusedContractedPriceOrigins ArithmeticFusedContractedPriceDestination
 ArithmeticCapturedLowerEntry ArithmeticGuardedCapturedStream ArithmeticTermTowerBounds ArithmeticSourceTypedEndpoint ArithmeticParallelPassObservation
 ArithmeticSelectedCodomainLeaves ArithmeticTypedSingleModelLimits ArithmeticCapturedIntermediate ArithmeticGuardedStreamStart.
Module ArithmeticGuardedCapturedOne.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation single:=ArithmeticTypedSingleSetup.rename_parameters.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work.
Local Abbreviation input:=ArithmeticFusedOuterRootOutput.input. Local Abbreviation cap:=ArithmeticGuardedCapturedStream.cap.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Local Ltac deep a:=first [field a|let b:=constr:(and_left _ _ _ a) in field b|let b:=constr:(and_right _ _ _ a) in deep b].
Definition argument G P s b x h y j (previous:derives G (row P s b x h y j)):derives G (arg P (s 0)(s 1)(s 2)(s 3)(s 7)(s 8)).
Proof. unfold arg;repeat first [field previous|apply and_intro]. Defined.
Definition source G P s b x h y j (previous:derives G (row P s b x h y j)):derives G (work true P (s 0)(s 1)(s 3)b(s 4)(s 9)).
Proof. unfold work,ArithmeticSelectedCodomainLeaves.sorted;repeat first [deep previous|apply and_intro]. Defined.
Definition reserve Z v:=And (Le (it 13669 v)(syntax_bound Z))(Le (it 13669 v)(normal_bound Z)).
Lemma reserve_ren Z v f:rename_formula f (reserve Z v)=reserve (rename_parameters f Z)(rn f v).
Proof. unfold reserve;cbn [rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Section Actual.
Context (G:list formula)(P Z:parameters)(v:term)(s:nat->term)(b x h y j:term)(mp:derives G (conditions P))(mz:derives G (conditions Z))
 (bs:derives G (Le (syntax_bound P)(cap v)))(bn:derives G (Le (normal_bound P)(cap v)))
 (pr:derives G (reserve Z v))(previous:derives G (row P s b x h y j))(low:derives G (Le (s 8) one)).
Let a:=argument _ _ _ _ _ _ _ _ previous. Let r:=source _ _ _ _ _ _ _ _ previous.
Definition available:derives G (ArithmeticFusedContractedPriceOrigins.result 10000 P Z (s 0)(s 1)(s 3)(s 2)(cap v)).
Proof.
 apply and_intro;[exact (ArithmeticFusedContractedPriceOrigins.fields _ _ _ _ _ _ _ _ _ a bs bn)|].
 change (it 10000 (cap v)) with (it 10000 (it 3669 v));rewrite <-(ArithmeticTermTowerBounds.iterate_add 10000 3669);exact pr.
Defined.
Local Abbreviation goal:=(typed Z (s 0)(s 1)(s 5)(s 6)(s 9)).
Definition result:derives G goal.
Proof.
 pose (cost:=ArithmeticFusedContractedPriceDestination.covered G P Z (fun _=>Zero)(s 0)(s 1)(s 3)(s 2)b(s 4)(cap v)mz available).
 eapply (ArithmeticFusedOuterSourceSelect.run ArithmeticFusedOuterApplication.physical true G P (s 0)(s 1)(s 3)(s 2)(s 7)(s 8) Zero b(s 4)(s 9));[exact mp|exact a|exact low|exact r|].
 intros J f R V IR IV IT IU IA tags m H setup L g next I bound id0 M k step W maps tabs R1 N cuts V1 Z1 E root priced selected out.
 pose (hi:=cost J f R V IR IV IT IU IA tags m setup L g next I bound id0 M k step W maps tabs R1 N cuts V1 Z1 priced selected).
 pose proof (next _ setup) as m2;rewrite ArithmeticTypedSingleSetup.conditions_rename in m2.
 pose proof (step _ m2) as m3;rewrite ArithmeticTypedSingleSetup.conditions_rename in m3.
 pose proof (m _ a) as a1;rewrite ArithmeticSourceBinderOffsets.input_ren in a1. pose proof (next _ a1) as a2;rewrite ArithmeticSourceBinderOffsets.input_ren in a2.
 pose (fr:=ArithmeticFusedOuterRootIdentity.frame_at L (single g H) (rn g(rn f(s 0)))(rn g(rn f(s 1)))(rn g(rn f(s 3)))(rn g(rn f(s 2)))
 (rn g(rn f(s 7)))(rn g(rn f(s 8))) I m2 a2 (next _ (m _ low)) id0).
 pose proof (step _ fr) as fr3;rewrite ArithmeticTypedSingleFrame.frame_rename in fr3.
 pose proof (m _ previous) as p1;rewrite ArithmeticCapturedLowerEntry.row_ren in p1.
 pose proof (next _ p1) as p2;rewrite ArithmeticCapturedLowerEntry.row_ren in p2.
 pose proof (step _ p2) as p3;rewrite ArithmeticCapturedLowerEntry.row_ren in p3.
 rewrite !ArithmeticSourceTypedEndpoint.typed_ren.
 eapply (ArithmeticFusedOuterCapturedEndpoint.conclude M (single k (single g H)) root _ _ _ _ _ (rn k(rn g(rn f(s 7)))) (rn k(rn g(rn f(s 8)))) _ _ _ _ _ _
 (rn k(rn g(rn f x))) (rn k(rn g(rn f h))) (rn k(rn g(rn f y))) (rn k(rn g(rn f j))));[|exact selected|exact hi|field p3|field p3|exact out].
 unfold input;repeat first [exact m3|exact fr3|deep p3|apply and_intro].
Defined.
End Actual.
End ArithmeticGuardedCapturedOne.
Print Assumptions ArithmeticGuardedCapturedOne.result.
