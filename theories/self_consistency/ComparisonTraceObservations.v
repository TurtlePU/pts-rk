(** Actual acceptance observations of comparison agreement.  The negative
    specialization consumes a trace of the false output; it does not assert
    that arbitrary source programs, or the Bottom checker, have such traces. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes GuardedTables
  InternalExecutionGraph BooleanAgreement InternalComparisonGraph
  CodeComparisonRealization ComparisonGraphRealization NamedTemplates NamedBeta
  RepresentedCheckerClauses ComparisonTraceAgreement ComparisonTraceRealization.
Import ListNotations.

Module ComparisonTraceObservations.
Import CommonCodes Core Structural.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Module GT := GuardedTables.GuardedTables.
Module BA := BooleanAgreement.BooleanAgreement.
Module IG := InternalComparisonGraph.InternalComparisonGraph.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.
Module IC := InternalCarrier.InternalCarrier.
Module CMP := InternalCodeComparison.InternalCodeComparison.
Module CR := CodeComparisonRealization.CodeComparisonRealization.
Module CG := ComparisonGraphRealization.ComparisonGraphRealization.
Module CC := CheckerComparisons.CheckerComparisons.
Module TA := ComparisonTraceAgreement.ComparisonTraceAgreement.
Module TR := ComparisonTraceRealization.ComparisonTraceRealization.

Definition B := NClosed GT.boolean.
Definition Same b c := napps (NClosed EG.same) [b;c].
Definition Holds b := napps b [NSort 1;NClosed Top;NClosed Bottom].
Definition observation := close (NLam 60 B (Holds (NVar 60))) eq_refl.
Theorem observation_typed : Typed ε observation (Arrow GT.boolean (𝓤 1)).
Proof. RkCheck.certify_with 256. Qed.

Definition observe_fields := [(0,B);(1,B);(2,Same (NVar 0) (NVar 1))].
Definition observe_type := close (npis observe_fields
  (nArrow (Holds (NVar 0)) (Holds (NVar 1)))) eq_refl.
Definition observe := close (nlams (observe_fields ++ [(3,Holds (NVar 0))])
  (napps (NVar 2) [NClosed observation;NVar 3])) eq_refl.
Theorem observe_type_sorted : Typed ε observe_type (𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem observe_typed : Typed ε observe observe_type.
Proof. RkCheck.certify_with 512. Qed.

Definition reject_fields := [(0,B);(2,Same (NVar 0) (NClosed (GT.point false)))].
Definition reject_type := close (npis reject_fields
  (nArrow (Holds (NVar 0)) (NClosed Bottom))) eq_refl.
Definition reject := close (nlams (reject_fields ++ [(3,Holds (NVar 0))])
  (napps (NClosed observe) [NVar 0;NClosed (GT.point false);NVar 2;NVar 3])) eq_refl.
Theorem reject_type_sorted : Typed ε reject_type (𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem reject_typed : Typed ε reject reject_type.
Proof. RkCheck.certify_with 512. Qed.

Lemma holds_application {n} (G:Ctx nat n) b :
  Typed G b (lift_closed GT.boolean) -> Typed G (EG.holds_at b) (𝓤 1).
Proof.
  intro Hb; change (Typed G b (Π (𝓤 0) (Arrow V0 (Arrow V0 V0)))) in Hb.
  pose proof (tApp Hb (tU G 1)) as H; unfold V0 in H; structural_substitution_in H.
  assert (HT : Typed ε Top (𝓤 1)) by RkCheck.certify_with 64.
  assert (HF : Typed ε Bottom (𝓤 1)) by RkCheck.certify_with 64.
  unfold EG.holds_at; eapply arrow_application;
    [eapply arrow_application; [exact H|exact (lift_closed_typed G _ _ HT)]|
      exact (lift_closed_typed G _ _ HF)].
Qed.

Definition observe_at {n} (b c h : Term nat n) :=
  app (app (app (lift_closed observe) b) c) h.
Definition reject_at {n} (b h : Term nat n) :=
  app (app (lift_closed reject) b) h.
Ltac observation_substitution H :=
  unfold EG.same_at,EG.holds_at,BA.v1,BA.v2,BA.v3,V0 in H;
  structural_substitution_in H.

Theorem observe_application {n} (G:Ctx nat n) b c h :
  Typed G b (lift_closed GT.boolean) -> Typed G c (lift_closed GT.boolean) ->
  Typed G h (EG.same_at b c) ->
  Typed G (observe_at b c h) (Arrow (EG.holds_at b) (EG.holds_at c)).
Proof.
  intros Hb Hc Hh; pose proof (lift_closed_typed G _ _ observe_typed) as H.
  change (Typed G (lift_closed observe)
    (Π (lift_closed GT.boolean) (Π (lift_closed GT.boolean)
      (Arrow (EG.same_at BA.v1 V0)
        (Arrow (EG.holds_at BA.v1) (EG.holds_at V0)))))) in H.
  pose proof (tApp H Hb) as H1; observation_substitution H1.
  pose proof (tApp H1 Hc) as H2; observation_substitution H2.
  unfold observe_at; eapply arrow_application; eassumption.
Qed.

Theorem reject_application {n} (G:Ctx nat n) b h :
  Typed G b (lift_closed GT.boolean) ->
  Typed G h (EG.same_at b (lift_closed (GT.point false))) ->
  Typed G (reject_at b h) (Arrow (EG.holds_at b) (lift_closed Bottom)).
Proof.
  intros Hb Hh; pose proof (lift_closed_typed G _ _ reject_typed) as H.
  change (Typed G (lift_closed reject)
    (Π (lift_closed GT.boolean)
      (Arrow (EG.same_at V0 (lift_closed (GT.point false)))
        (Arrow (EG.holds_at V0) (lift_closed Bottom))))) in H.
  pose proof (tApp H Hb) as H1; observation_substitution H1.
  unfold reject_at; eapply arrow_application; eassumption.
Qed.

(** These equations retain the supplied agreement witness. *)
Theorem observe_beta {n} (b c h p:Term nat n) :
  reduces_to nat n (app (observe_at b c h) p)
    (app (app h (lift_closed observation)) p).
Proof.
  change (reduces_to nat n (NB.apply_spine (lift_closed observe) [b;c;h;p])
    (app (app h (lift_closed observation)) p)).
  unfold observe; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem reject_beta {n} (b h p:Term nat n) :
  reduces_to nat n (app (reject_at b h) p)
    (app (app h (lift_closed observation)) p).
Proof.
  eapply rtc_trans with (y:=app (observe_at b (lift_closed (GT.point false)) h) p).
  - change (reduces_to nat n (NB.apply_spine (lift_closed reject) [b;h;p])
      (app (observe_at b (lift_closed (GT.point false)) h) p)).
    unfold reject; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
  - apply observe_beta.
Qed.

(** Arbitrary represented traces, not merely the standard quotations. *)
Definition trace_observe_at {n} (x y z b tr:Term nat n) :=
  observe_at (CMP.compare_at x y z) b (TA.agreement_at x y z b tr).
Definition trace_reject_at {n} (x y z tr:Term nat n) :=
  reject_at (CMP.compare_at x y z)
    (TA.agreement_at x y z (lift_closed (GT.point false)) tr).
Theorem trace_observe_application {n} (G:Ctx nat n) x y z b tr :
  Typed G x (lift_closed IC.carrier) -> Typed G y (lift_closed IC.carrier) ->
  Typed G z (CMP.zip_at x y) -> Typed G b (lift_closed GT.boolean) ->
  Typed G tr (IG.trace_at x y z b) ->
  Typed G (trace_observe_at x y z b tr)
    (Arrow (EG.holds_at (CMP.compare_at x y z)) (EG.holds_at b)).
Proof.
  intros Hx Hy Hz Hb Htr; apply observe_application; try assumption.
  - apply IG.compare_application; assumption.
  - apply TA.agreement_application; assumption.
Qed.
Theorem trace_reject_application {n} (G:Ctx nat n) x y z tr :
  Typed G x (lift_closed IC.carrier) -> Typed G y (lift_closed IC.carrier) ->
  Typed G z (CMP.zip_at x y) ->
  Typed G tr (IG.trace_at x y z (lift_closed (GT.point false))) ->
  Typed G (trace_reject_at x y z tr)
    (Arrow (EG.holds_at (CMP.compare_at x y z)) (lift_closed Bottom)).
Proof.
  intros Hx Hy Hz Htr; apply reject_application.
  - apply IG.compare_application; assumption.
  - apply TA.agreement_application; try assumption; apply lift_closed_typed,GT.point_typed.
Qed.
Theorem trace_observe_beta {n} (x y z b tr p:Term nat n) :
  reduces_to nat n (app (trace_observe_at x y z b tr) p)
    (app (app (TA.agreement_at x y z b tr) (lift_closed observation)) p).
Proof. apply observe_beta. Qed.
Theorem trace_reject_beta {n} (x y z tr p:Term nat n) :
  reduces_to nat n (app (trace_reject_at x y z tr) p)
    (app (app (TA.agreement_at x y z (lift_closed (GT.point false)) tr)
      (lift_closed observation)) p).
Proof. apply reject_beta. Qed.

Lemma false_trace_variable {n} (G:Ctx nat n) x y z :
  Typed (G & IG.trace_at x y z (lift_closed (GT.point false))) (var fzero)
    (IG.trace_at (shift x) (shift y) (shift z) (lift_closed (GT.point false))).
Proof.
  pose proof (TA.trace_variable G x y z (lift_closed (GT.point false))) as H.
  rewrite <- lift_closed_shift in H; exact H.
Qed.

(** Closed uniform operations abstract the SAME represented indices and
    trace. Formation is at a fixed rank, independent of the raw operands. *)
Definition trace_observe_type := close (npis TA.agreement_fields
  (nArrow (Holds (IG.Compare (NVar 0) (NVar 1) (NVar 2))) (Holds (NVar 3)))) eq_refl.
Definition trace_observe := close (nlams TA.agreement_fields
  (napps (NClosed observe)
    [IG.Compare (NVar 0) (NVar 1) (NVar 2);NVar 3;
     napps (NClosed TA.agreement) [NVar 0;NVar 1;NVar 2;NVar 3;NVar 4]])) eq_refl.

Local Opaque IC.carrier GT.boolean GT.point CMP.zip CMP.compare IG.trace
  EG.same TA.agreement observe reject.
Theorem trace_observe_type_sorted : Typed ε trace_observe_type (𝓤 7).
Proof.
  unfold trace_observe_type; TA.expose_close; rewrite ?lift_closed_zero.
  eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=7); [apply IC.carrier_sorted| |reflexivity].
  eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=7);
    [exact (lift_closed_typed _ _ _ IC.carrier_sorted)| |reflexivity].
  eapply typ_Π with (ℓₜ:=4) (ℓᵤ:=7);
    [apply IG.zip_application; TA.local_variable| |reflexivity].
  eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=7);
    [exact (lift_closed_typed _ _ _ GT.boolean_sorted)| |reflexivity].
  eapply typ_Π with (ℓₜ:=6) (ℓᵤ:=2);
    [apply IG.trace_application; TA.local_variable| |reflexivity].
  eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=1); [| |reflexivity].
  - apply holds_application,IG.compare_application; TA.local_variable.
  - apply holds_application; TA.local_variable.
Qed.
Theorem trace_observe_typed : Typed ε trace_observe trace_observe_type.
Proof.
  unfold trace_observe,trace_observe_type; TA.expose_close; rewrite ?lift_closed_zero.
  eapply (tLam (a:=2)); [apply IC.carrier_sorted|].
  eapply (tLam (a:=2)); [exact (lift_closed_typed _ _ _ IC.carrier_sorted)|].
  eapply (tLam (a:=4)); [apply IG.zip_application; TA.local_variable|].
  eapply (tLam (a:=1)); [exact (lift_closed_typed _ _ _ GT.boolean_sorted)|].
  eapply (tLam (a:=6)); [apply IG.trace_application; TA.local_variable|].
  apply trace_observe_application.
  - TA.local_variable.
  - TA.local_variable.
  - TA.local_variable.
  - TA.local_variable.
  - exact (TA.trace_variable _ (var (fsucc (fsucc (fsucc fzero))))
      (var (fsucc (fsucc fzero))) (var (fsucc fzero)) (var fzero)).
Qed.
Definition trace_reject_fields := [(0,IG.C);(1,IG.C);(2,IG.Zip (NVar 0) (NVar 1));
  (4,IG.Trace (NVar 0) (NVar 1) (NVar 2) (NClosed (GT.point false)))].
Definition trace_reject_type := close (npis trace_reject_fields
  (nArrow (Holds (IG.Compare (NVar 0) (NVar 1) (NVar 2))) (NClosed Bottom))) eq_refl.
Definition trace_reject := close (nlams trace_reject_fields
  (napps (NClosed reject) [IG.Compare (NVar 0) (NVar 1) (NVar 2);
     napps (NClosed TA.agreement)
       [NVar 0;NVar 1;NVar 2;NClosed (GT.point false);NVar 4]])) eq_refl.
Theorem trace_reject_type_sorted : Typed ε trace_reject_type (𝓤 7).
Proof.
  unfold trace_reject_type; TA.expose_close; rewrite ?lift_closed_zero.
  eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=7); [apply IC.carrier_sorted| |reflexivity].
  eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=7);
    [exact (lift_closed_typed _ _ _ IC.carrier_sorted)| |reflexivity].
  eapply typ_Π with (ℓₜ:=4) (ℓᵤ:=7);
    [apply IG.zip_application; TA.local_variable| |reflexivity].
  eapply typ_Π with (ℓₜ:=6) (ℓᵤ:=2);
    [apply IG.trace_application;
      first [apply lift_closed_typed,GT.point_typed|TA.local_variable]| |reflexivity].
  eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=1); [| |reflexivity].
  - apply holds_application,IG.compare_application; TA.local_variable.
  - assert (H : Typed ε Bottom (𝓤 1)) by RkCheck.certify_with 64.
    exact (lift_closed_typed _ _ _ H).
Qed.
Theorem trace_reject_typed : Typed ε trace_reject trace_reject_type.
Proof.
  unfold trace_reject,trace_reject_type; TA.expose_close; rewrite ?lift_closed_zero.
  eapply (tLam (a:=2)); [apply IC.carrier_sorted|].
  eapply (tLam (a:=2)); [exact (lift_closed_typed _ _ _ IC.carrier_sorted)|].
  eapply (tLam (a:=4)); [apply IG.zip_application; TA.local_variable|].
  eapply (tLam (a:=6)); [apply IG.trace_application;
    first [apply lift_closed_typed,GT.point_typed|TA.local_variable]|].
  apply trace_reject_application.
  - TA.local_variable.
  - TA.local_variable.
  - TA.local_variable.
  - exact (false_trace_variable _ (var (fsucc (fsucc fzero)))
      (var (fsucc fzero)) (var fzero)).
Qed.
Local Transparent IC.carrier GT.boolean GT.point CMP.zip CMP.compare IG.trace
  EG.same TA.agreement observe reject.
Theorem closed_trace_observe_beta {n} (x y z b tr:Term nat n) :
  reduces_to nat n (NB.apply_spine (lift_closed trace_observe) [x;y;z;b;tr])
    (trace_observe_at x y z b tr).
Proof.
  unfold trace_observe; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem closed_trace_reject_beta {n} (x y z tr:Term nat n) :
  reduces_to nat n (NB.apply_spine (lift_closed trace_reject) [x;y;z;tr])
    (trace_reject_at x y z tr).
Proof.
  unfold trace_reject; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
Qed.

(** Standard trace generation performs the local operations, not an external
    Bottom-emptiness argument. The false-output witness below is constructed
    from literal operand inequality and the proved symbolic computation law. *)
Definition standard_agreement x y := TA.agreement_at
  (IC.quote x) (IC.quote y) (CR.quote_zip x y) (CG.symbolic_output x y) (TR.quote_trace x y).
Theorem standard_agreement_typed x y : Typed ε (standard_agreement x y)
  (EG.same_at (CR.comparison x y) (CG.symbolic_output x y)).
Proof.
  pose proof (TA.agreement_application ε (IC.quote x) (IC.quote y)
    (CR.quote_zip x y) (CG.symbolic_output x y) (TR.quote_trace x y)) as H.
  unfold CMP.compare_at in H; rewrite !lift_closed_zero in H.
  apply H; auto using IC.quote_typed,CR.quote_zip_typed,
    CG.symbolic_output_typed,TR.quote_trace_typed.
Qed.
Theorem standard_agreement_canonical x y : Typed ε (standard_agreement x y)
  (EG.same_at (CR.comparison x y) (GT.point (CC.code_eqb x y))).
Proof.
  eapply tConv; [apply standard_agreement_typed|apply EG.same_application;
    auto using CR.comparison_typed,GT.point_typed|].
  unfold EG.same_at; apply beta_app; [reflexivity|apply CG.symbolic_output_beta].
Qed.
Theorem standard_false_trace_typed x y : x <> y ->
  Typed ε (TR.quote_trace x y)
    (IG.trace_at (IC.quote x) (IC.quote y) (CR.quote_zip x y) (GT.point false)).
Proof.
  intro Hxy; eapply tConv; [apply TR.quote_trace_typed|apply IG.trace_application;
    auto using IC.quote_typed,CR.quote_zip_typed,GT.point_typed|].
  unfold IG.trace_at; apply beta_app; [reflexivity|].
  rewrite <- (proj2 (CC.code_eqb_false x y) Hxy); apply CG.symbolic_output_beta.
Qed.
Definition standard_refuter x y := trace_reject_at
  (IC.quote x) (IC.quote y) (CR.quote_zip x y) (TR.quote_trace x y).
Theorem standard_refuter_typed x y : x <> y ->
  Typed ε (standard_refuter x y) (Arrow (EG.holds_at (CR.comparison x y)) Bottom).
Proof.
  intro Hxy; pose proof (trace_reject_application ε (IC.quote x) (IC.quote y)
    (CR.quote_zip x y) (TR.quote_trace x y)) as H.
  unfold CMP.compare_at in H; rewrite !lift_closed_zero in H.
  apply H;
    auto using IC.quote_typed,CR.quote_zip_typed,standard_false_trace_typed.
Qed.

End ComparisonTraceObservations.
