(** Constructors and all-raw realization of the independent guarded Trace.
    The witness retains the literal traversal and symbolic Boolean operations.
    No evaluator agreement, native comparison answer or rejection is a field.
    Standard realization is an executable external compiler, not an internal
    raw-pair-to-traversal generator or a canonicity theorem. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction Preservation Inversions DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectREval DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier GuardedTables
  InternalCodeComparison CodeComparisonRealization InternalComparisonGraph ComparisonGraphRealization
  NamedTemplates NamedBeta RepresentedCheckerClauses InternalHeadObservation
  GuardedComparisonTrace ComparisonTraceAgreement.
Import ListNotations.

Module GuardedComparisonRealization.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module GT := GuardedTables.GuardedTables.
Module CMP := InternalCodeComparison.InternalCodeComparison.
Module CR := CodeComparisonRealization.CodeComparisonRealization.
Module CG := ComparisonGraphRealization.ComparisonGraphRealization.
Module IG := InternalComparisonGraph.InternalComparisonGraph.
Module IH := InternalHeadObservation.InternalHeadObservation.
Module GCT := GuardedComparisonTrace.GuardedComparisonTrace.
Module TA := ComparisonTraceAgreement.ComparisonTraceAgreement.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.

Lemma variable_typed {n} (G : Ctx nat n) i A : G !! i = A -> Typed G (var i) A.
Proof. intro H; rewrite <- H; apply tV. Qed.
Lemma rename_closed_any {n} (rho : Fin 0 -> Fin n) t :
  rename rho t = lift_closed t.
Proof. unfold lift_closed; apply rename_ext; intro i; exact (match i with end). Qed.
Lemma closed_evaluation t ok u :
  NT.evaluate t (fun _=>None) = Some u -> close t ok = u.
Proof.
  intro H; pose proof (NT.evaluate_close t ok 0 (fun _=>None)) as K.
  rewrite lift_closed_zero in K; congruence.
Qed.
Ltac expose_close := repeat match goal with |- context[close ?t ?ok] =>
  rewrite (closed_evaluation t ok _ eq_refl) end.
Ltac local_variable :=
  eapply variable_typed; cbn [Context.index]; unfold shift;
  repeat first [progress rewrite rename_application | progress rewrite rename_comp
    | progress rewrite rename_lift_closed | progress rewrite rename_closed_any]; reflexivity.

(** Proof-engineering helper: independently known formation of the expected
    product supplies each lambda domain by ORIGINAL product inversion.
    Every annotation is checked for literal equality; only the terminal body
    is inferred.  Its soundness conclusion remains original [Typed]. *)
Definition leaf_check {n} fuel (G : Ctx nat n) t A :=
  RkCheck.bind (RkCheck.infer fuel G t) (fun B =>
    if RkEval.term_eqb B A then RkCheck.Accepted tt else RkCheck.check_conv fuel B A).
Fixpoint spine_check {n} fuel (G : Ctx nat n) (t A : Term nat n) {struct t} : RkCheck.answer unit :=
  match t with
  | lam D b => RkCheck.bind (RkCheck.as_pi fuel A) (fun AB =>
      let '(D',B) := AB in
      if RkEval.term_eqb D D' then spine_check fuel (G & D') b B
      else RkCheck.Rejected RkCheck.TypeMismatch)
  | _ => leaf_check fuel G t A
  end.
Lemma leaf_check_sound {n} fuel (G : Ctx nat n) t A r :
  @wf nat RankSorts n G -> Typed G A (𝓤 r) -> leaf_check fuel G t A = RkCheck.Accepted tt ->
  Typed G t A.
Proof.
  intros HW HA H; unfold leaf_check in H.
  apply RkCheck.bind_ok in H as [B [HB HC]].
  destruct (RkEval.term_eqb B A) eqn:HE.
  - apply RkEval.term_eqb_sound in HE; subst B; eapply RkCheck.infer_sound; eassumption.
  - eapply tConv; [eapply RkCheck.infer_sound; eassumption|exact HA|].
    eapply RkCheck.check_conv_sound; exact HC.
Qed.
Lemma spine_check_sound {n} fuel (t : Term nat n) : forall (G : Ctx nat n) A r,
  @wf nat RankSorts n G -> Typed G A (𝓤 r) -> spine_check fuel G t A = RkCheck.Accepted tt ->
  Typed G t A.
Proof.
  induction t as [n s|n D IHD b IHb|n i|n D IHD b IHb|n f IHf a IHa];
    intros G A r HW HA H; cbn [spine_check] in H;
    try solve [eapply leaf_check_sound; eassumption].
  apply RkCheck.bind_ok in H as [[D' B] [HP H]].
  destruct (RkEval.term_eqb D D') eqn:HE; [|discriminate H].
  apply RkEval.term_eqb_sound in HE; subst D'.
  pose proof (RkCheck.as_pi_sound _ _ _ _ HP) as HR.
  assert (HT : Typed G (Π D B) (𝓤 r)) by (eapply subject_reduction'; eassumption).
  destruct (Π_inversion RankSorts _ _ _ HT) as [ra [rb [rc [HC [HD [HB HE]]]]]].
  eapply (tConv (A:=Π D B)); [apply (tLam HD); eapply IHb; [eapply wf_cons; eassumption|exact HB|exact H]|exact HA|].
  symmetry; apply RkEval.reduction_equiv; exact HR.
Qed.

Definition atom_fields := [(0,IG.C);(10,IH.View(NVar 0))].
Definition atom_target t := GCT.Trace (NClosed (IC.atom t)) (NVar 0)
  (IG.AtomZip t (NVar 0)) (IG.Test t (NVar 0)).
Definition atom_trace_type t := close (npis atom_fields (atom_target t)) eq_refl.
Definition atom_trace t := close (nlams (atom_fields ++ GCT.fields)
  (napps (NVar (300+IC.tag_number t)) [NVar 0;NVar 10])) (ltac:(destruct t; reflexivity)).
Theorem atom_trace_type_sorted t : Typed ε (atom_trace_type t) (𝓤 6).
Proof.
  unfold atom_trace_type;TA.expose_close;rewrite?lift_closed_zero.
  eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=6);[apply IC.carrier_sorted| |reflexivity].
  eapply typ_Π with (ℓₜ:=4) (ℓᵤ:=6);[apply IH.view_application;TA.local_variable| |reflexivity].
  apply GCT.trace_application.
  - apply lift_closed_typed,IC.atom_typed.
  - TA.local_variable.
  - apply IG.atom_zip_application;TA.local_variable.
  - apply IG.is_atom_application;TA.local_variable.
Qed.
Theorem atom_trace_typed t : Typed ε (atom_trace t) (atom_trace_type t).
Proof.
  eapply (spine_check_sound 4096); [constructor|apply atom_trace_type_sorted|].
  destruct t; vm_compute; reflexivity.
Qed.

Definition pair_atom_fields := [(0,IG.C);(1,IG.C)].
Definition pair_atom_target t := GCT.Trace (IG.Pair (NVar 0) (NVar 1))
  (NClosed (IC.atom t)) (IG.PairAtomZip t (NVar 0) (NVar 1)) (NClosed (GT.point false)).
Definition pair_atom_trace_type t := close (npis pair_atom_fields (pair_atom_target t)) eq_refl.
Definition pair_atom_trace t := close (nlams (pair_atom_fields ++ GCT.fields)
  (napps (NVar (400+IC.tag_number t)) [NVar 0;NVar 1])) (ltac:(destruct t; reflexivity)).
Theorem pair_atom_trace_type_sorted t : Typed ε (pair_atom_trace_type t) (𝓤 6).
Proof.
  change (Typed ε (Π IC.carrier (Π (lift_closed IC.carrier)
    (GCT.trace_at (CMP.pair_at IG.v1 V0) (lift_closed (IC.atom t))
      (app (app (lift_closed (CMP.pair_atom_zip t)) IG.v1) V0)
      (lift_closed (GT.point false))))) (𝓤 6)).
  eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=6); [apply IC.carrier_sorted| |reflexivity].
  eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=6); [exact (lift_closed_typed _ _ _ IC.carrier_sorted)| |reflexivity].
  assert (HV0 : Typed (ε & IC.carrier & lift_closed IC.carrier) V0 (lift_closed IC.carrier)).
  { unfold V0; eapply variable_typed; vm_compute; reflexivity. }
  assert (HV1 : Typed (ε & IC.carrier & lift_closed IC.carrier) IG.v1 (lift_closed IC.carrier)).
  { unfold IG.v1; eapply variable_typed; vm_compute; reflexivity. }
  apply GCT.trace_application; auto using IG.pair_application,IG.pair_atom_zip_application.
  - apply lift_closed_typed,IC.atom_typed.
  - apply lift_closed_typed,GT.point_typed.
Qed.
Theorem pair_atom_trace_typed t : Typed ε (pair_atom_trace t) (pair_atom_trace_type t).
Proof.
  eapply (spine_check_sound 4096); [constructor|apply pair_atom_trace_type_sorted|].
  destruct t; vm_compute; reflexivity.
Qed.

Definition pair_pair_fields := [(0,IG.C);(1,IG.C);(2,IG.C);(3,IG.C);
  (4,IG.Zip (NVar 0) (NVar 2));(5,IG.Zip (NVar 1) (NVar 3));(6,IG.B);(7,IG.B);
  (8,GCT.Trace (NVar 0) (NVar 2) (NVar 4) (NVar 6));
  (9,GCT.Trace (NVar 1) (NVar 3) (NVar 5) (NVar 7))].
Definition pair_pair_target := GCT.Trace (IG.Pair (NVar 0) (NVar 1))
  (IG.Pair (NVar 2) (NVar 3))
  (IG.PairZip (NVar 0) (NVar 1) (NVar 2) (NVar 3) (NVar 4) (NVar 5))
  (IG.And (NVar 6) (NVar 7)).
Definition trace_arguments := map (fun field => NVar (fst field)) GCT.fields.
Definition use_trace t := napps t trace_arguments.
Definition pair_pair_body := napps (NVar 500)
  [NVar 0;NVar 1;NVar 2;NVar 3;NVar 4;NVar 5;NVar 6;NVar 7;
   use_trace (NVar 8);use_trace (NVar 9)].
Definition pair_pair_trace_type := close (npis pair_pair_fields pair_pair_target) eq_refl.
Definition pair_pair_trace := close (nlams (pair_pair_fields ++ GCT.fields) pair_pair_body) eq_refl.
Local Opaque IC.carrier IC.pair GT.boolean GT.point CMP.zip CMP.compare
  CMP.pair_pair_zip CMP.conjunction GCT.trace.
Theorem pair_pair_trace_type_sorted : Typed ε pair_pair_trace_type (𝓤 7).
Proof.
  unfold pair_pair_trace_type; expose_close; rewrite ?lift_closed_zero.
  eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=7); [apply IC.carrier_sorted| |reflexivity].
  do 3 (eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=7);
    [exact (lift_closed_typed _ _ _ IC.carrier_sorted)| |reflexivity]).
  do 2 (eapply typ_Π with (ℓₜ:=4) (ℓᵤ:=7);
    [apply IG.zip_application; local_variable| |reflexivity]).
  do 2 (eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=7);
    [exact (lift_closed_typed _ _ _ GT.boolean_sorted)| |reflexivity]).
  eapply typ_Π with (ℓₜ:=6) (ℓᵤ:=7); [apply GCT.trace_application; local_variable| |reflexivity].
  eapply typ_Π with (ℓₜ:=6) (ℓᵤ:=6); [apply GCT.trace_application; local_variable| |reflexivity].
  apply GCT.trace_application.
  - apply IG.pair_application; local_variable.
  - apply IG.pair_application; local_variable.
  - apply IG.pair_pair_zip_application; local_variable.
  - apply IG.conjunction_application; local_variable.
Qed.
Local Transparent IC.carrier IC.pair GT.boolean GT.point CMP.zip CMP.compare
  CMP.pair_pair_zip CMP.conjunction GCT.trace.
Theorem pair_pair_trace_typed : Typed ε pair_pair_trace pair_pair_trace_type.
Proof.
  eapply (spine_check_sound 8192); [constructor|apply pair_pair_trace_type_sorted|].
  vm_compute; reflexivity.
Qed.

Definition atom_trace_at {n} t (y v : Term nat n) := NB.apply_spine(lift_closed(atom_trace t))[y;v].
Definition pair_atom_trace_at {n} t (a b : Term nat n) := NB.apply_spine (lift_closed (pair_atom_trace t)) [a;b].
Definition pair_pair_trace_at {n} (a b c d z w p q h k : Term nat n) :=
  NB.apply_spine (lift_closed pair_pair_trace) [a;b;c;d;z;w;p;q;h;k].
Definition pair_zip_at {n} (a b c d z w : Term nat n) :=
  NB.apply_spine (lift_closed CMP.pair_pair_zip) [a;b;c;d;z;w].
Theorem atom_trace_at_typed {n} (G : Ctx nat n) t y v :
  Typed G y (lift_closed IC.carrier) ->
  Typed G v (IH.view_at y) ->
  Typed G (atom_trace_at t y v)
    (GCT.trace_at (lift_closed (IC.atom t)) y (app (lift_closed (CMP.atom_zip t)) y)
      (app (lift_closed (CMP.is_atom t)) y)).
Proof.
  intros Hy Hv; unfold atom_trace_at.
  change (Typed G (NB.apply_spine (lift_closed (atom_trace t)) [y;v])
    (GCT.trace_at (lift_closed (IC.atom t)) y (app (lift_closed (CMP.atom_zip t)) y)
      (app (lift_closed (CMP.is_atom t)) y))).
  eapply NB.named_spine_application with (fields:=atom_fields) (e:=fun _=>None) (body:=atom_target t).
  - eapply NB.named_spine_cons; [reflexivity|exact Hy|].
    eapply NB.named_spine_cons; [reflexivity|exact Hv|constructor].
  - exact (NT.evaluate_close (npis atom_fields (atom_target t)) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,atom_trace_typed.
Qed.
Theorem pair_atom_trace_at_typed {n} (G : Ctx nat n) t a b :
  Typed G a (lift_closed IC.carrier) -> Typed G b (lift_closed IC.carrier) ->
  Typed G (pair_atom_trace_at t a b)
    (GCT.trace_at (CMP.pair_at a b) (lift_closed (IC.atom t))
      (app (app (lift_closed (CMP.pair_atom_zip t)) a) b) (lift_closed (GT.point false))).
Proof.
  intros Ha Hb; unfold pair_atom_trace_at.
  eapply NB.named_spine_application with (fields:=pair_atom_fields) (e:=fun _=>None) (body:=pair_atom_target t).
  - eapply NB.named_spine_cons; [reflexivity|exact Ha|].
    eapply NB.named_spine_cons; [reflexivity|exact Hb|constructor].
  - exact (NT.evaluate_close (npis pair_atom_fields (pair_atom_target t)) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,pair_atom_trace_typed.
Qed.
Theorem pair_pair_trace_at_typed {n} (G : Ctx nat n) a b c d z w p q h k :
  Typed G a (lift_closed IC.carrier) -> Typed G b (lift_closed IC.carrier) ->
  Typed G c (lift_closed IC.carrier) -> Typed G d (lift_closed IC.carrier) ->
  Typed G z (CMP.zip_at a c) -> Typed G w (CMP.zip_at b d) ->
  Typed G p (lift_closed GT.boolean) -> Typed G q (lift_closed GT.boolean) ->
  Typed G h (GCT.trace_at a c z p) -> Typed G k (GCT.trace_at b d w q) ->
  Typed G (pair_pair_trace_at a b c d z w p q h k)
    (GCT.trace_at (CMP.pair_at a b) (CMP.pair_at c d) (pair_zip_at a b c d z w)
      (CMP.conjunction_at p q)).
Proof.
  intros Ha Hb Hc Hd Hz Hw Hp Hq Hh Hk; unfold pair_pair_trace_at.
  eapply NB.named_spine_application with (fields:=pair_pair_fields) (e:=fun _=>None) (body:=pair_pair_target).
  - eapply NB.named_spine_cons; [reflexivity|exact Ha|].
    eapply NB.named_spine_cons; [reflexivity|exact Hb|].
    eapply NB.named_spine_cons; [reflexivity|exact Hc|].
    eapply NB.named_spine_cons; [reflexivity|exact Hd|].
    eapply NB.named_spine_cons; [reflexivity|exact Hz|].
    eapply NB.named_spine_cons; [reflexivity|exact Hw|].
    eapply NB.named_spine_cons; [reflexivity|exact Hp|].
    eapply NB.named_spine_cons; [reflexivity|exact Hq|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|].
    eapply NB.named_spine_cons; [reflexivity|exact Hk|constructor].
  - exact (NT.evaluate_close (npis pair_pair_fields pair_pair_target) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,pair_pair_trace_typed.
Qed.

(** No equality test result chooses this trace: its recursion follows only
    the two raw tree shapes and retains literal tag-test/conjunction terms. *)
Fixpoint quote_trace (x y : code) : closed_term :=
  match x,y with
  | Atom t,y => atom_trace_at t (IC.quote y) (IH.quote_view y)
  | Pair a b,Atom t => pair_atom_trace_at t (IC.quote a) (IC.quote b)
  | Pair a b,Pair c d => pair_pair_trace_at
      (IC.quote a) (IC.quote b) (IC.quote c) (IC.quote d)
      (CR.quote_zip a c) (CR.quote_zip b d) (CG.symbolic_output a c) (CG.symbolic_output b d)
      (quote_trace a c) (quote_trace b d)
  end.
Theorem quote_trace_typed x y : Typed ε (quote_trace x y)
  (GCT.trace_at (IC.quote x) (IC.quote y) (CR.quote_zip x y) (CG.symbolic_output x y)).
Proof.
  revert y; induction x as [t|a IHa b IHb]; intro y.
  - pose proof (atom_trace_at_typed ε t (IC.quote y) (IH.quote_view y)) as H.
    rewrite !lift_closed_zero in H; apply H;auto using IC.quote_typed,IH.quote_view_typed.
  - destruct y as [t|c d].
    + pose proof (pair_atom_trace_at_typed ε t (IC.quote a) (IC.quote b)) as H.
      unfold CMP.pair_at in H; rewrite !lift_closed_zero in H.
      apply H; apply IC.quote_typed.
    + pose proof (pair_pair_trace_at_typed ε (IC.quote a) (IC.quote b) (IC.quote c) (IC.quote d)
        (CR.quote_zip a c) (CR.quote_zip b d) (CG.symbolic_output a c) (CG.symbolic_output b d)
        (quote_trace a c) (quote_trace b d)) as H.
      unfold CMP.pair_at,pair_zip_at,CMP.conjunction_at in H; rewrite !lift_closed_zero in H.
      apply H; auto using IC.quote_typed,CR.quote_zip_typed,CG.symbolic_output_typed.
Qed.

End GuardedComparisonRealization.
