(** Typed re-entry for the selected-variable body with arbitrary dependent
    domain. Both original histories have their endpoints determined by the
    child packets, including the type of the argument in the parent context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticTypedSourcePackets ArithmeticTypedSourceImages ArithmeticTypedSourceImageBinders ArithmeticTypedSourceBetaFrame
 ArithmeticTypedSourceTransfer ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedVariableClassifier ArithmeticSelectedSubstitutionLeaves ArithmeticSourceTypedEndpoint ArithmeticSourceBetaSelection
 ArithmeticSourceBinderTrip ArithmeticSourceBinderPass ArithmeticSourceStageUse ArithmeticSourceBetaChildren ArithmeticSourceBinderDomain ArithmeticSourceLocations
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticTypedSourceParallelContractum ArithmeticSelectedSourceHistories ArithmeticParallelPassBounds.
Module ArithmeticSourceBetaSelectedVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation raw P op xs:=(ArithmeticCheckerFacts.fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation var:=(unary TVar).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation result:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition subject G P q n t a x L r u (M:derives G (conditions P)) (F:derives G (frame q)) (E:derives G (Eq t (var a))) (N:derives G (raw P Natural [a;Zero]))
 (X:derives G (ArithmeticHereditaryNormalSyntax.normal P n x)) (H:derives G (next q n t x L r u)):derives G (Eq u x).
Proof.
 eapply ArithmeticSelectedSubstitutionLeaves.pinned;[exact M|exact F|exact X|exact H|];intros J f y m h.
 pose proof (m _ E) as ee;cbn [rename_formula] in ee;rewrite ArithmeticArgumentPruning.unary_rename in ee.
 pose proof (m _ M) as mm;rewrite conditions_rename in mm;pose proof (m _ F) as fr;rewrite ArithmeticParallelPassObservation.frame_rename in fr.
 eapply ArithmeticSelectedSubstitutionLeaves.selected_cross;[exact (original_model _ _ mm)|exact (and_left _ _ _ fr)|pose proof (m _ N) as nn;rewrite ArithmeticCheckerFacts.fact_rename in nn;exact nn|].
 eapply ArithmeticFactTransport.transport;[|exact h];fields.
Defined.
Theorem reenter G P Q q n D A C t x a av b c r L K u z (M:derives G (conditions P)) (I:derives G (inc P Q)) (F:derives G (frame q))
 (T:derives G (typing P (Succ n)(extend D A) t C)) (C0:derives G (typing P (Succ n)(extend D A) C (srt b)))
 (TA:derives G (typing P n D A (srt a))) (NA:derives G (ArithmeticHereditaryNormalSyntax.normal P n A)) (AV:derives G (raw P Natural [a;av]))
 (TX:derives G (typing P n D x A)) (NX:derives G (ArithmeticHereditaryNormalSyntax.normal P n x)) (E:derives G (Eq t (var c))) (NV:derives G (raw P Natural [c;Zero]))
 (H:derives G (next q n t x L r u)) (Hc:derives G (next q n C x K r z)):derives G (result Q n D u z b).
Proof.
 assert (ty:derives G (typing P (Succ n)(extend D A)(var c) C)) by (eapply ArithmeticFactTransport.transport;[|exact T];fields).
 pose proof (ArithmeticSelectedVariableClassifier.variable_shift G P n D A c C M NV ty) as sh.
 pose proof (ArithmeticSelectedVariableClassifier.grade G P n D A C a av b M TA NA AV C0 sh) as grades.
 pose proof (subject G P q n t c x L r u M F E NV NX H) as ux.
 pose proof (ArithmeticSelectedSubstitutionLeaves.weakened G P q n A C x K r z M F NA sh Hc) as za.
 pose proof (symmetry _ _ _ ux) as xu;pose proof (symmetry _ _ _ za) as az.
 apply and_intro;[|apply and_intro;[|apply and_intro]];eapply ArithmeticFactTransport.transport;
 [|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I TX)|
 |exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I NX)|
 |exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I TA)|
 |exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I NA)];fields.
Qed.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z varcode (B:ArithmeticSourceBetaSelection.basis G e a b c r d i k w p wa wc wt wx)
 (R:derives G (ArithmeticParallelPassBounds.ready v q)) (E:derives G (Eq (wt 7) (var varcode))) (N:derives G (raw (at_model w) Natural [varcode;Zero]))
 (U:derives G (seen v q (p 2)(wa 7)(wt 7)(wx 7)(p 12) u j)) (Z:derives G (seen v q (p 2)(wa 7)(wc 7)(wx 7)(p 12) z h)):
 derives G (result (at_model b) (p 2)(p 3) u z (p 13)).
Proof.
 destruct B as [tr o bg rr da dc dt dx];pose (P:=at_model w);pose proof (ArithmeticSourceBinderTrip.body_paid tr) as funded.
 assert (M:derives G (conditions P)) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact funded).
 pose (n:=p 2);pose (D:=p 3).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P n D (p 5)(p 11) wa M da) as ia.
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (Succ n)(extend D (wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dt ic) as it.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dx ia) as ix.
 eapply (reenter G P (at_model b)(ArithmeticTypedSourceParallelContractum.shared v q) n D (wa 7)(wc 7)(wt 7)(wx 7)(p 11)(p 12)(p 13) varcode (p 12) j h u z);
 [exact M|exact (ArithmeticSourceBinderPass.in_last tr)|exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ R)|
 eapply ArithmeticTypedSourceImages.typed;exact it|eapply ArithmeticTypedSourceImages.typed;exact ic|eapply ArithmeticTypedSourceImages.typed;exact ia|
 eapply ArithmeticTypedSourceImages.normal_value;exact ia|eapply (ArithmeticSourceStageUse.original G e w);[get bg|exact funded|get bg]|
 eapply ArithmeticTypedSourceImages.typed;exact ix|eapply ArithmeticTypedSourceImages.normal_value;exact ix|exact E|exact N|eapply and_right;exact U|eapply and_right;exact Z].
Qed.
End ArithmeticSourceBetaSelectedVariable.
Print Assumptions ArithmeticSourceBetaSelectedVariable.beta.
