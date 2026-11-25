(** The first residual of each actual source history has a checked stamp.
    Application and its congruence select the same grade data. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceBetaDispatch ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation
 ArithmeticGradedSourceRemainder ArithmeticSourceContractumGrades ArithmeticSourceLocations ArithmeticSourceStageUse ArithmeticSourceStageConstruction
 ArithmeticSourceBinderTrip ArithmeticSourceBinderDomain ArithmeticSourceBetaChildren ArithmeticSourceEqualityPackets ArithmeticTypedSourceImages ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGradedSourceCases.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation graded:=ArithmeticGradedSourceRemainder.graded.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation data:=ArithmeticTypedSourceApplicationCases.data.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in get q].
Theorem application_type G P q mode (p w:fs) L u (M:derives G (conditions P)) (D:derives G (data P p mode w)) (Q:derives G (frm q))
 (H:derives G (next q (p 0) (w 11) (w 2) L (w 15) u)):derives G (graded P q (p 0) (w 11) (w 2) L (w 15) u Zero).
Proof. eapply ArithmeticGradedSourceRemainder.enrich;[exact H|];intros J f y m h.
 eapply (ArithmeticSourceContractumGrades.application_type _ (rename_parameters f P) (ren f p) (ren f w) mode (rename_term f (q 2)) (rename_term f (q 1)));
 [pose proof (m _ M) as z;rewrite conditions_rename in z;exact z|pose proof (m _ D) as z;rewrite ArithmeticTypedSourceApplicationCases.data_rename in z;exact z|
 pose proof (m _ Q) as z;rewrite ArithmeticParallelPassObservation.frame_rename in z;exact (and_left _ _ _ z)|exact h].
Qed.
Theorem application_body G P q (p w:fs) L u (M:derives G (conditions P)) (D:derives G (data P p None w)) (Q:derives G (frm q))
 (H:derives G (next q (p 0) (w 1) (w 2) L (w 15) u)):derives G (graded P q (p 0) (w 1) (w 2) L (w 15) u (w 17)).
Proof. eapply ArithmeticGradedSourceRemainder.enrich;[exact H|];intros J f y m h.
 eapply (ArithmeticSourceContractumGrades.application_body _ (rename_parameters f P) (ren f p) (ren f w) (rename_term f (q 2)) (rename_term f (q 1)));
 [pose proof (m _ M) as z;rewrite conditions_rename in z;exact z|pose proof (m _ D) as z;rewrite ArithmeticTypedSourceApplicationCases.data_rename in z;exact z|
 pose proof (m _ Q) as z;rewrite ArithmeticParallelPassObservation.frame_rename in z;exact (and_left _ _ _ z)|exact h].
Qed.
Theorem beta G (subject:bool) P q (p wa wc wt wx:fs) L u (M:derives G (conditions P)) (Q:derives G (frm q))
 (A:derives G (number P (p 6) (p 7))) (B:derives G (number P (p 8) (p 9)))
 (DA:derives G (ArithmeticTypedSourceBetaDispatch.domain P p wa)) (DC:derives G (ArithmeticTypedSourceBetaDispatch.cod P p wa wc))
 (DT:derives G (ArithmeticTypedSourceBetaDispatch.body P p wa wt)) (DX:derives G (ArithmeticTypedSourceBetaDispatch.argument P p wx))
 (H:derives G (next q (p 0) (if subject then wt 7 else wc 7) (wx 7) L (p 7) u)):
 derives G (graded P q (p 0) (if subject then wt 7 else wc 7) (wx 7) L (p 7) u (if subject then p 9 else Zero)).
Proof. eapply ArithmeticGradedSourceRemainder.enrich;[exact H|];intros J f y m h.
 pose proof (m _ M) as mm;rewrite conditions_rename in mm;pose proof (m _ Q) as q0;rewrite ArithmeticParallelPassObservation.frame_rename in q0.
 pose proof (m _ A) as a;rewrite number_rename in a;pose proof (m _ B) as b;rewrite number_rename in b.
 pose proof (m _ DA) as da;unfold ArithmeticTypedSourceBetaDispatch.domain,ArithmeticSourceEqualityPackets.left_point in da;rewrite ArithmeticTypedSourceImages.point_rename,?ArithmeticArgumentPruning.unary_rename in da.
 pose proof (m _ DC) as dc;rewrite ArithmeticTypedSourceBetaDispatch.cod_rename in dc;pose proof (m _ DT) as dt;rewrite ArithmeticTypedSourceBetaDispatch.body_rename in dt.
 pose proof (m _ DX) as dx;rewrite ArithmeticTypedSourceBetaDispatch.arg_rename in dx.
 destruct subject;[exact (ArithmeticSourceContractumGrades.beta _ true _ (ren f p) (ren f wa) (ren f wc) (ren f wt) (ren f wx) _ _ _ mm a b da dc dt dx (and_left _ _ _ q0) h)|
 exact (ArithmeticSourceContractumGrades.beta _ false _ (ren f p) (ren f wa) (ren f wc) (ren f wt) (ren f wx) _ _ _ mm a b da dc dt dx (and_left _ _ _ q0) h)].
Qed.
Theorem beta_window G (subject:bool) e a b s i j w p wa wc wt wx q L u (T:ArithmeticSourceBinderTrip.trip G e a b s i j w)
 (D:derives G (ArithmeticSourceBinderDomain.basis false e a s p)) (Q:derives G (frm q))
 (DA:derives G (ArithmeticTypedSourceBetaDispatch.domain (ArithmeticSourceLocations.at_model w) (ArithmeticSourceBetaChildren.params p) wa))
 (DC:derives G (ArithmeticTypedSourceBetaDispatch.cod (ArithmeticSourceLocations.at_model w) (ArithmeticSourceBetaChildren.params p) wa wc))
 (DT:derives G (ArithmeticTypedSourceBetaDispatch.body (ArithmeticSourceLocations.at_model w) (ArithmeticSourceBetaChildren.params p) wa wt))
 (DX:derives G (ArithmeticTypedSourceBetaDispatch.argument (ArithmeticSourceLocations.at_model w) (ArithmeticSourceBetaChildren.params p) wx))
 (H:derives G (next q (p 2) (if subject then wt 7 else wc 7) (wx 7) L (p 12) u)):
 derives G (graded (ArithmeticSourceLocations.at_model w) q (p 2) (if subject then wt 7 else wc 7) (wx 7) L (p 12) u (if subject then p 14 else Zero)).
Proof. eapply (beta _ subject _ q (ArithmeticSourceBetaChildren.params p) wa wc wt wx);[|exact Q| | |exact DA|exact DC|exact DT|exact DX|exact H].
 - eapply (ArithmeticSourceLocations.conditions_at _ e);do 2 eapply and_left;exact (ArithmeticSourceBinderTrip.body_paid T).
 - eapply (ArithmeticSourceStageUse.original G e w ArithmeticCheckerProgram.Natural [p 11;p 12]);[get D|exact (ArithmeticSourceBinderTrip.body_paid T)|get D].
 - eapply (ArithmeticSourceStageUse.original G e w ArithmeticCheckerProgram.Natural [p 13;p 14]);[get D|exact (ArithmeticSourceBinderTrip.body_paid T)|get D].
Qed.
End ArithmeticGradedSourceCases.
Print Assumptions ArithmeticGradedSourceCases.application_type.
Print Assumptions ArithmeticGradedSourceCases.application_body.
Print Assumptions ArithmeticGradedSourceCases.beta_window.
