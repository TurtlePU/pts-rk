(** Consumers of independently guarded comparison execution.  Head invariants
    are explicit semantic inputs, not fields of trace admission.  Exact-rank
    Boolean transport connects actual comparison acceptance to its output. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import InternalCarrier GuardedTables
  InternalCodeComparison InternalExecutionGraph InternalHeadObservation
  InternalComparisonGraph ComparisonTraceAgreement GuardedComparisonTrace
  GuardedComparisonAgreement GuardedHeadComparison
  CodeComparisonRealization ComparisonGraphRealization GuardedComparisonRealization
  NamedTemplates NamedBeta RepresentedCheckerClauses.
Import ListNotations.

Module GuardedComparisonObservations.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module GT := GuardedTables.GuardedTables.
Module CMP := InternalCodeComparison.InternalCodeComparison.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Module IH := InternalHeadObservation.InternalHeadObservation.
Module IG := InternalComparisonGraph.InternalComparisonGraph.
Module TA := ComparisonTraceAgreement.ComparisonTraceAgreement.
Module GCT := GuardedComparisonTrace.GuardedComparisonTrace.
Module GCA := GuardedComparisonAgreement.GuardedComparisonAgreement.
Module GHC := GuardedHeadComparison.GuardedHeadComparison.
Module CR := CodeComparisonRealization.CodeComparisonRealization.
Module CG := ComparisonGraphRealization.ComparisonGraphRealization.
Module GCR := GuardedComparisonRealization.GuardedComparisonRealization.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.

Definition B := NClosed GT.boolean.
Definition Holds b := IH.Holds b.
Definition transport_fields := [(0,B);(1,B);
  (2,napps (NClosed EG.same) [NVar 0;NVar 1])].
Definition transport_result := nArrow (Holds (NVar 0)) (Holds (NVar 1)).
Definition transport_type := close (npis transport_fields transport_result) eq_refl.
Definition observation := NLam 60 B (Holds (NVar 60)).
Definition observation_term := close observation eq_refl.
Definition transport := close
  (nlams (transport_fields++[(3,Holds (NVar 0))])
    (napps (NVar 2) [observation;NVar 3])) eq_refl.
Theorem transport_type_sorted : Typed ε transport_type (𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem transport_typed : Typed ε transport transport_type.
Proof. RkCheck.certify_with 512. Qed.
Definition transport_at {n} (b c h:Term nat n) :=
  NB.apply_spine (lift_closed transport) [b;c;h].
Theorem transport_application {n} (G:Ctx nat n) b c h :
  Typed G b (lift_closed GT.boolean) -> Typed G c (lift_closed GT.boolean) ->
  Typed G h (EG.same_at b c) ->
  Typed G (transport_at b c h) (Arrow (EG.holds_at b) (EG.holds_at c)).
Proof.
  intros Hb Hc Hh; unfold transport_at.
  eapply NB.named_spine_application with (fields:=transport_fields)
    (e:=fun _=>None) (body:=transport_result).
  - eapply NB.named_spine_cons; [reflexivity|exact Hb|].
    eapply NB.named_spine_cons; [reflexivity|exact Hc|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|constructor].
  - exact (NT.evaluate_close (npis transport_fields transport_result) eq_refl n (fun _=>None)).
  - reflexivity.
  - exact (lift_closed_typed G _ _ transport_typed).
Qed.
Theorem transport_beta {n} (b c h p:Term nat n) :
  reduces_to nat n (app (transport_at b c h) p)
    (app (app h (lift_closed observation_term)) p).
Proof.
  change (reduces_to nat n (NB.apply_spine (lift_closed transport) [b;c;h;p])
    (app (app h (lift_closed observation_term)) p)).
  unfold transport; eapply RC.closed_spine_reduce;
    [repeat constructor|reflexivity].
Qed.

Definition observe_at {n} (x y z b tr:Term nat n) :=
  transport_at (CMP.compare_at x y z) b (GCA.agreement_at x y z b tr).
Theorem observe_application {n} (G:Ctx nat n) x y z b tr :
  Typed G x (lift_closed IC.carrier) -> Typed G y (lift_closed IC.carrier) ->
  Typed G z (CMP.zip_at x y) -> Typed G b (lift_closed GT.boolean) ->
  Typed G tr (GCT.trace_at x y z b) ->
  Typed G (observe_at x y z b tr)
    (Arrow (EG.holds_at (CMP.compare_at x y z)) (EG.holds_at b)).
Proof.
  intros Hx Hy Hz Hb Htr; unfold observe_at; apply transport_application.
  - apply IG.compare_application; assumption.
  - exact Hb.
  - apply GCA.agreement_application; assumption.
Qed.

Definition reject_at {n} (x y z b tr hx hy p:Term nat n) :=
  app (app (app (GHC.refute_at x y z b tr) hx) hy)
    (app (observe_at x y z b tr) p).
Theorem reject_application {n} (G:Ctx nat n) x y z b tr hx hy p :
  Typed G x (lift_closed IC.carrier) -> Typed G y (lift_closed IC.carrier) ->
  Typed G z (CMP.zip_at x y) -> Typed G b (lift_closed GT.boolean) ->
  Typed G tr (GCT.trace_at x y z b) ->
  Typed G hx (IH.IsSort x) -> Typed G hy (IH.IsNotSort y) ->
  Typed G p (EG.holds_at (CMP.compare_at x y z)) ->
  Typed G (reject_at x y z b tr hx hy p) (lift_closed Bottom).
Proof.
  intros Hx Hy Hz Hb Htr Hhx Hhy Hp; unfold reject_at.
  eapply arrow_application.
  - eapply arrow_application; [|exact Hhy].
    eapply arrow_application; [apply GHC.refute_application; assumption|exact Hhx].
  - eapply arrow_application; [apply observe_application; assumption|exact Hp].
Qed.

Definition refuter_fields := GCA.agreement_fields ++
  [(5,GHC.Sort (NVar 0));(6,IH.NotSort (NVar 1));
   (7,Holds (IG.Compare (NVar 0) (NVar 1) (NVar 2)))].
Definition refuter_body := napps (NClosed GHC.refuter)
  [NVar 0;NVar 1;NVar 2;NVar 3;NVar 4;NVar 5;NVar 6;
   napps (NClosed transport)
     [IG.Compare (NVar 0) (NVar 1) (NVar 2);NVar 3;
      napps (NClosed GCA.agreement) [NVar 0;NVar 1;NVar 2;NVar 3;NVar 4];NVar 7]].
Definition refuter_type := close (npis refuter_fields (NClosed Bottom)) eq_refl.
Definition refuter := close (nlams refuter_fields refuter_body) eq_refl.

Local Opaque IC.carrier GT.boolean GT.point CMP.zip CMP.compare GCT.trace
  IH.head IH.not_head EG.same GCA.agreement GHC.refuter transport.
Theorem refuter_type_sorted : Typed ε refuter_type (𝓤 7).
Proof.
  unfold refuter_type; TA.expose_close; rewrite ?lift_closed_zero.
  eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=7); [apply IC.carrier_sorted| |reflexivity].
  eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=7);
    [exact (lift_closed_typed _ _ _ IC.carrier_sorted)| |reflexivity].
  eapply typ_Π with (ℓₜ:=4) (ℓᵤ:=7);
    [apply IG.zip_application; TA.local_variable| |reflexivity].
  eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=7);
    [exact (lift_closed_typed _ _ _ GT.boolean_sorted)| |reflexivity].
  eapply typ_Π with (ℓₜ:=6) (ℓᵤ:=2);
    [apply GCT.trace_application; TA.local_variable| |reflexivity].
  eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=2);
    [apply IH.IsSort_sorted; TA.local_variable| |reflexivity].
  eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=2);
    [apply IH.IsNotSort_sorted; TA.local_variable| |reflexivity].
  eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=1); [| |reflexivity].
  - apply IH.holds_application,IG.compare_application; TA.local_variable.
  - assert (H:Typed ε Bottom (𝓤 1)) by RkCheck.certify_with 64.
    exact (lift_closed_typed _ _ _ H).
Qed.
Theorem refuter_typed : Typed ε refuter refuter_type.
Proof.
  unfold refuter,refuter_type; TA.expose_close; rewrite ?lift_closed_zero.
  eapply (tLam (a:=2)); [apply IC.carrier_sorted|].
  eapply (tLam (a:=2)); [exact (lift_closed_typed _ _ _ IC.carrier_sorted)|].
  eapply (tLam (a:=4)); [apply IG.zip_application; TA.local_variable|].
  eapply (tLam (a:=1)); [exact (lift_closed_typed _ _ _ GT.boolean_sorted)|].
  eapply (tLam (a:=6)); [apply GCT.trace_application; TA.local_variable|].
  eapply (tLam (a:=1)); [apply IH.IsSort_sorted; TA.local_variable|].
  eapply (tLam (a:=1)); [apply IH.IsNotSort_sorted; TA.local_variable|].
  eapply (tLam (a:=1)); [apply IH.holds_application,IG.compare_application; TA.local_variable|].
  eapply (reject_application _
    (var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))))
    (var (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))))
    (var (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))
    (var (fsucc (fsucc (fsucc (fsucc fzero)))))
    (var (fsucc (fsucc (fsucc fzero))))
    (var (fsucc (fsucc fzero))) (var (fsucc fzero)) (var fzero)).
  - TA.local_variable.
  - TA.local_variable.
  - TA.local_variable.
  - TA.local_variable.
  - exact (GHC.trace_after_three _ (var (fsucc (fsucc (fsucc fzero))))
      (var (fsucc (fsucc fzero))) (var (fsucc fzero)) (var fzero) _ _ _).
  - TA.local_variable.
  - TA.local_variable.
  - TA.local_variable.
Qed.
Definition refuter_at {n} (x y z b tr:Term nat n) :=
  NB.apply_spine (lift_closed refuter) [x;y;z;b;tr].
Theorem refuter_application {n} (G:Ctx nat n) x y z b tr :
  Typed G x (lift_closed IC.carrier) -> Typed G y (lift_closed IC.carrier) ->
  Typed G z (CMP.zip_at x y) -> Typed G b (lift_closed GT.boolean) ->
  Typed G tr (GCT.trace_at x y z b) ->
  Typed G (refuter_at x y z b tr)
    (Arrow (IH.IsSort x) (Arrow (IH.IsNotSort y)
      (Arrow (EG.holds_at (CMP.compare_at x y z)) (lift_closed Bottom)))).
Proof.
  intros Hx Hy Hz Hb Htr; unfold refuter_at.
  eapply NB.named_spine_application with (fields:=GCA.agreement_fields)
    (e:=fun _=>None) (body:=npis
      [(5,GHC.Sort (NVar 0));(6,IH.NotSort (NVar 1));
       (7,Holds (IG.Compare (NVar 0) (NVar 1) (NVar 2)))] (NClosed Bottom)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hx|].
    eapply NB.named_spine_cons; [reflexivity|exact Hy|].
    eapply NB.named_spine_cons; [reflexivity|exact Hz|].
    eapply NB.named_spine_cons; [reflexivity|exact Hb|].
    eapply NB.named_spine_cons; [reflexivity|exact Htr|constructor].
  - exact (NT.evaluate_close (npis refuter_fields (NClosed Bottom)) eq_refl n (fun _=>None)).
  - cbn [npis fold_right GHC.Sort IH.NotSort Holds IH.Holds IG.Compare
      napps fold_left NT.evaluate NT.extend NT.update Nat.eqb option_map fst snd].
    unfold IH.IsSort,IH.IsNotSort,IH.head_at,IH.not_head_at,EG.holds_at,CMP.compare_at,
      Arrow,shift.
    repeat rewrite rename_product.
    repeat rewrite rename_application.
    repeat rewrite rename_lift_closed.
    repeat rewrite rename_comp.
    reflexivity.
  - exact (lift_closed_typed G _ _ refuter_typed).
Qed.
Local Transparent IC.carrier GT.boolean GT.point CMP.zip CMP.compare GCT.trace
  IH.head IH.not_head EG.same GCA.agreement GHC.refuter transport.
Theorem refuter_beta {n} (x y z b tr hx hy p:Term nat n) :
  reduces_to nat n (NB.apply_spine (refuter_at x y z b tr) [hx;hy;p])
    (reject_at x y z b tr hx hy p).
Proof.
  change (reduces_to nat n
    (NB.apply_spine (lift_closed refuter) [x;y;z;b;tr;hx;hy;p])
    (reject_at x y z b tr hx hy p)).
  unfold refuter; eapply RC.closed_spine_reduce;
    [repeat constructor|reflexivity].
Qed.

(** Canonical positive-head evidence is built independently of comparison
    acceptance.  Negative-head evidence is already provided by IH. *)
Theorem sort_standard_beta c : IH.raw_head c=true -> IH.IsSort (IC.quote c) =ᵝ Top.
Proof.
  intro H; unfold IH.IsSort.
  transitivity (EG.holds_at (GT.point (IH.raw_head c))).
  - unfold EG.holds_at; apply beta_app; [apply beta_app; [apply beta_app;
      [apply IH.head_quote_beta|reflexivity]|reflexivity]|reflexivity].
  - rewrite H; apply EG.holds_point_true_beta.
Qed.
Theorem sort_standard_typed c : IH.raw_head c=true ->
  Typed ε top_proof (IH.IsSort (IC.quote c)).
Proof.
  intro H; eapply tConv; [apply EG.top_proof_typed| |].
  - apply IH.IsSort_sorted; rewrite lift_closed_zero; apply IC.quote_typed.
  - symmetry; apply sort_standard_beta,H.
Qed.

(** The trace and both head witnesses are generated independently of any
    positive comparison evidence; no native comparison answer is assumed. *)
Definition standard_head_refuter x y :=
  app (app (refuter_at (IC.quote x) (IC.quote y) (CR.quote_zip x y)
    (CG.symbolic_output x y) (GCR.quote_trace x y)) top_proof) top_proof.
Theorem standard_head_refuter_typed x y :
  IH.raw_head x=true -> IH.raw_head y=false ->
  Typed ε (standard_head_refuter x y)
    (Arrow (EG.holds_at (CR.comparison x y)) Bottom).
Proof.
  intros Hx Hy; unfold standard_head_refuter.
  pose proof (refuter_application ε (IC.quote x) (IC.quote y)
    (CR.quote_zip x y) (CG.symbolic_output x y) (GCR.quote_trace x y)) as H.
  rewrite !lift_closed_zero in H.
  specialize (H (IC.quote_typed x) (IC.quote_typed y) (CR.quote_zip_typed x y)
    (CG.symbolic_output_typed x y) (GCR.quote_trace_typed x y)).
  unfold CMP.compare_at in H; rewrite !lift_closed_zero in H.
  eapply arrow_application.
  - eapply arrow_application; [exact H|apply sort_standard_typed,Hx].
  - apply IH.not_sort_standard_typed,Hy.
Qed.

End GuardedComparisonObservations.
