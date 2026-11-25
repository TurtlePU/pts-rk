(** An accumulated failure status is SEPARATE from an analysis residual.
    Once actual rejected validity supplies Bottom0, the same proof is retained
    across independently supplied data operations. The data operation is still
    evaluated; no output, operation graph, Scope or typing is manufactured.
    In particular the false status need not be the next checker's result.
    This is a native failure protocol, not a uniform worker implementation. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import BranchingCarrier LowValidityObservations.
Import ListNotations.

Module ResourceFailureState.
Import CommonCodes Core Structural.

Definition C := BranchingCarrier.BranchingCarrier.C.
Definition Fun := nArrow C C.
(** The operational state is an index, not an asserted resource analysis. *)
Definition Dead (_:named) := NClosed Bottom.
Definition Status (_:named) := GuardedTables.GuardedTables.F.
Definition Holds := LowValidityObservations.LowValidityObservations.Holds.
Definition Can := LowValidityObservations.LowValidityObservations.Can.

Definition enter_type := close (npis [(0,C);(1,GuardedTables.GuardedTables.B);
  (2,nArrow(Holds(NVar 1))(NClosed Bottom));(3,Holds(NVar 1))]
  (Dead(NVar 0))) eq_refl.
Definition enter := close (nlams [(0,C);(1,GuardedTables.GuardedTables.B);
  (2,nArrow(Holds(NVar 1))(NClosed Bottom));(3,Holds(NVar 1))]
  (NApp(NVar 2)(NVar 3))) eq_refl.
Theorem enter_type_sorted : Typed ε enter_type (𝓤 4).
Proof. RkCheck.certify_with 256. Qed.
Theorem enter_typed : Typed ε enter enter_type.
Proof. RkCheck.certify_with 256. Qed.

(** Literal false observation enters failure without a supplied refuter. *)
Definition false_entry_type := close (npis [(0,C);(1,Holds GuardedTables.GuardedTables.F)]
  (Dead(NVar 0))) eq_refl.
Definition false_entry := close (nlams [(0,C);(1,Holds GuardedTables.GuardedTables.F)]
  (NVar 1)) eq_refl.
Theorem false_entry_type_sorted : Typed ε false_entry_type (𝓤 4).
Proof. RkCheck.certify_with 256. Qed.
Theorem false_entry_typed : Typed ε false_entry false_entry_type.
Proof. RkCheck.certify_with 256. Qed.

Definition status_type := close (npis [(0,C)] (Can(Status(NVar 0)))) eq_refl.
Definition status_guard := close (nlams [(0,C)]
  (NClosed(GuardedTables.GuardedTables.canonical 2 false))) eq_refl.
Theorem status_type_sorted : Typed ε status_type (𝓤 4).
Proof. RkCheck.certify_with 256. Qed.
Theorem status_guard_typed : Typed ε status_guard status_type.
Proof. RkCheck.certify_with 256. Qed.
Definition status_valid_type := close (npis [(0,C);(1,Dead(NVar 0))]
  (Holds(Status(NVar 0)))) eq_refl.
Definition status_valid := close (nlams [(0,C);(1,Dead(NVar 0))](NVar 1)) eq_refl.
Theorem status_valid_type_sorted : Typed ε status_valid_type (𝓤 4).
Proof. RkCheck.certify_with 256. Qed.
Theorem status_valid_typed : Typed ε status_valid status_valid_type.
Proof. RkCheck.certify_with 256. Qed.

(** Data and evidence have distinct projections. The data result is F x;
    failure evidence remains literally h. F must be independently implemented. *)
Definition step_inputs := [(0,Fun);(1,C)].
Definition data_type := close (npis step_inputs C) eq_refl.
Definition data := close (nlams step_inputs (NApp(NVar 0)(NVar 1))) eq_refl.
Theorem data_type_sorted : Typed ε data_type (𝓤 5).
Proof. RkCheck.certify_with 256. Qed.
Theorem data_typed : Typed ε data data_type.
Proof. RkCheck.certify_with 256. Qed.
Definition step_type := close (npis (step_inputs++[(2,Dead(NVar 1))])
  (Dead(NApp(NVar 0)(NVar 1)))) eq_refl.
Definition step := close (nlams (step_inputs++[(2,Dead(NVar 1))])(NVar 2)) eq_refl.
Theorem step_type_sorted : Typed ε step_type (𝓤 5).
Proof. RkCheck.certify_with 256. Qed.
Theorem step_typed : Typed ε step step_type.
Proof. RkCheck.certify_with 256. Qed.

Definition data_at {n}(f x:Term nat n) := app(app(lift_closed data)f)x.
Definition step_at {n}(f x h:Term nat n) := app(app(app(lift_closed step)f)x)h.
Definition x0 : Term nat 3 := var fzero.
Definition x1 : Term nat 3 := var(fsucc fzero).
Definition x2 : Term nat 3 := var(fsucc(fsucc fzero)).
Lemma data_schema : data_at x0 x1 =ᵝ app x0 x1.
Proof. apply(RkCheck.check_conv_sound 128);vm_compute;reflexivity. Qed.
Lemma step_schema : step_at x0 x1 x2 =ᵝ x2.
Proof. apply(RkCheck.check_conv_sound 128);vm_compute;reflexivity. Qed.
Theorem data_beta {n}(f x:Term nat n) : data_at f x =ᵝ app f x.
Proof.
 pose proof(replace_equiv(fin_match f(fin_match x(fin_match x
   (fun i:Fin 0=>match i with end)))) _ _ data_schema)as H.
 unfold data_at,x0,x1,x2 in *;structural_substitution_in H;exact H.
Qed.
Theorem step_beta {n}(f x h:Term nat n) : step_at f x h =ᵝ h.
Proof.
 pose proof(replace_equiv(fin_match f(fin_match x(fin_match h
   (fun i:Fin 0=>match i with end)))) _ _ step_schema)as H.
 unfold step_at,x0,x1,x2 in *;structural_substitution_in H;exact H.
Qed.

Theorem step_application {n}(G:Ctx nat n) f x h :
 Typed G f (lift_closed(Arrow BranchingCarrier.BranchingCarrier.carrier
   BranchingCarrier.BranchingCarrier.carrier)) ->
 Typed G x (lift_closed BranchingCarrier.BranchingCarrier.carrier) ->
 Typed G h (lift_closed Bottom) ->
 Typed G (step_at f x h) (lift_closed Bottom).
Proof.
 intros Hf Hx Hh.
 pose proof(lift_closed_typed G step step_type step_typed)as H.
 change(Typed G(lift_closed step)
   (Arrow (lift_closed(Arrow BranchingCarrier.BranchingCarrier.carrier
     BranchingCarrier.BranchingCarrier.carrier))
    (Arrow(lift_closed BranchingCarrier.BranchingCarrier.carrier)
      (Arrow(lift_closed Bottom)(lift_closed Bottom)))))in H.
 unfold step_at;repeat eapply arrow_application;eassumption.
Qed.

(** Two actual data operations compose, while the failure proof is preserved.
    This law imposes no canonicality or acceptance on their returned codes. *)
Theorem step_twice {n}(f g x h:Term nat n) :
 step_at g (data_at f x) (step_at f x h) =ᵝ h.
Proof. etransitivity;apply step_beta. Qed.
Theorem data_twice {n}(f g x:Term nat n) :
 data_at g (data_at f x) =ᵝ app g (app f x).
Proof. etransitivity;[apply data_beta|]. apply beta_app;[reflexivity|apply data_beta]. Qed.

(** Entry from the ACTUAL Boolean computation: conversion to false supplies
    the refutation, with no extra semantic refuter premise. *)
Lemma holds_false_closed :
 LowValidityObservations.LowValidityObservations.holds_at
   (GuardedTables.GuardedTables.point false) =ᵝ Bottom.
Proof. apply(RkCheck.check_conv_sound 128);vm_compute;reflexivity. Qed.
Lemma holds_false_beta {n} :
 LowValidityObservations.LowValidityObservations.holds_at
   (@lift_closed n (GuardedTables.GuardedTables.point false)) =ᵝ lift_closed Bottom.
Proof.
 pose proof(@rename_equiv nat 0 n (fun i:Fin 0=>match i with end) _ _ holds_false_closed)as H.
 unfold LowValidityObservations.LowValidityObservations.holds_at in *;
 structural_substitution_in H;exact H.
Qed.
Theorem computed_false_entry {n}(G:Ctx nat n) b h :
 b =ᵝ lift_closed(GuardedTables.GuardedTables.point false) ->
 Typed G h (LowValidityObservations.LowValidityObservations.holds_at b) ->
 Typed G h (lift_closed Bottom).
Proof.
 intros Hb Hh;eapply(tConv(r:=1)).
 - exact Hh.
 - change(Typed G(lift_closed Bottom)(lift_closed(𝓤 1))).
   apply lift_closed_typed;RkCheck.certify_with 64.
 - etransitivity;[|apply holds_false_beta].
   unfold LowValidityObservations.LowValidityObservations.holds_at.
   repeat apply beta_app;try reflexivity;exact Hb.
Qed.

(** These are external compositions of actual native programs, not an
    internally implemented schedule parser/iterator or a termination proof. *)
Fixpoint run_data {n}(fs:list(Term nat n))(x:Term nat n) := match fs with
 |[]=>x |f::rest=>run_data rest(data_at f x) end.
Fixpoint run_failure {n}(fs:list(Term nat n))(x h:Term nat n) := match fs with
 |[]=>h |f::rest=>run_failure rest(data_at f x)(step_at f x h) end.
Theorem run_failure_beta {n}(fs:list(Term nat n)) x h :
 run_failure fs x h =ᵝ h.
Proof.
 revert x h;induction fs as[|f fs IH];intros x h;cbn[run_failure];[reflexivity|].
 etransitivity;[apply IH|apply step_beta].
Qed.
Theorem data_application {n}(G:Ctx nat n) f x :
 Typed G f(lift_closed(Arrow BranchingCarrier.BranchingCarrier.carrier
   BranchingCarrier.BranchingCarrier.carrier)) ->
 Typed G x(lift_closed BranchingCarrier.BranchingCarrier.carrier) ->
 Typed G(data_at f x)(lift_closed BranchingCarrier.BranchingCarrier.carrier).
Proof.
 intros Hf Hx;pose proof(lift_closed_typed G data data_type data_typed)as H.
 change(Typed G(lift_closed data)
  (Arrow(lift_closed(Arrow BranchingCarrier.BranchingCarrier.carrier
    BranchingCarrier.BranchingCarrier.carrier))
   (Arrow(lift_closed BranchingCarrier.BranchingCarrier.carrier)
     (lift_closed BranchingCarrier.BranchingCarrier.carrier))))in H.
 unfold data_at;repeat eapply arrow_application;eassumption.
Qed.
Theorem finite_failure_reentry {n}(G:Ctx nat n) fs x h :
 Forall (fun f=>Typed G f(lift_closed(Arrow BranchingCarrier.BranchingCarrier.carrier
   BranchingCarrier.BranchingCarrier.carrier))) fs ->
 Typed G x(lift_closed BranchingCarrier.BranchingCarrier.carrier) ->
 Typed G h(lift_closed Bottom) ->
 Typed G(run_data fs x)(lift_closed BranchingCarrier.BranchingCarrier.carrier) /\
 Typed G(run_failure fs x h)(lift_closed Bottom).
Proof.
 intro HF;revert x h;induction HF as[|f fs Hf HF IH];intros x h Hx Hh.
 - split;assumption.
 - cbn[run_data run_failure];apply IH;
     eauto using data_application,step_application.
Qed.

End ResourceFailureState.
Print Assumptions ResourceFailureState.enter_typed.
Print Assumptions ResourceFailureState.false_entry_typed.
Print Assumptions ResourceFailureState.status_guard_typed.
Print Assumptions ResourceFailureState.step_application.
Print Assumptions ResourceFailureState.step_twice.
Print Assumptions ResourceFailureState.data_twice.
Print Assumptions ResourceFailureState.computed_false_entry.
Print Assumptions ResourceFailureState.finite_failure_reentry.
