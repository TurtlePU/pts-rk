(** A comparison trace with independent one-layer views at atom leaves.
    The literal operands, Zip witness and symbolic Boolean output are retained.
    No acceptance, rejection, evaluator equation or source typing is a field. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  GuardedTables InternalCodeComparison InternalComparisonGraph InternalHeadObservation
  NamedTemplates NamedBeta RepresentedCheckerClauses.
Import ListNotations.

Module GuardedComparisonTrace.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module CMP := InternalCodeComparison.InternalCodeComparison.
Module GT := GuardedTables.GuardedTables.
Module IG := InternalComparisonGraph.InternalComparisonGraph.
Module IH := InternalHeadObservation.InternalHeadObservation.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.

Definition predicate := IG.predicate.
Definition At := IG.At.
Definition atom_case t := npis [(201,IG.C);(211,IH.View (NVar 201))]
  (At (NClosed (IC.atom t)) (NVar 201)
    (IG.AtomZip t (NVar 201)) (IG.Test t (NVar 201))).
Definition pair_atom_case := IG.pair_atom_case.
Definition pair_case := IG.pair_case.
Definition fields := [(200,predicate)] ++
  map (fun t => (300+IC.tag_number t,atom_case t)) IC.tags ++
  map (fun t => (400+IC.tag_number t,pair_atom_case t)) IC.tags ++ [(500,pair_case)].
Definition indices := IG.indices.
Definition trace_type := close (npis indices (NSort 6)) eq_refl.
Definition trace_body := npis fields (At (NVar 0) (NVar 1) (NVar 2) (NVar 3)).
Definition trace := close (nlams indices trace_body) eq_refl.
Definition Trace x y z b := napps (NClosed trace) [x;y;z;b].
Definition trace_at {n} (x y z b:Term nat n) :=
  NB.apply_spine (lift_closed trace) [x;y;z;b].

Theorem trace_sorted : Typed ε trace trace_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem trace_type_sorted : Typed ε trace_type (𝓤 5).
Proof. RkCheck.certify_with 256. Qed.
Theorem trace_application {n}(G:Ctx nat n)x y z b :
  Typed G x(lift_closed IC.carrier) -> Typed G y(lift_closed IC.carrier) ->
  Typed G z(CMP.zip_at x y) -> Typed G b(lift_closed GT.boolean) ->
  Typed G(trace_at x y z b)(𝓤 6).
Proof.
  intros Hx Hy Hz Hb; unfold trace_at.
  eapply NB.named_spine_application with (fields:=indices)(e:=fun _=>None)(body:=NSort 6).
  - eapply NB.named_spine_cons;[reflexivity|exact Hx|].
    eapply NB.named_spine_cons;[reflexivity|exact Hy|].
    eapply NB.named_spine_cons;[reflexivity|exact Hz|].
    eapply NB.named_spine_cons;[reflexivity|exact Hb|constructor].
  - exact(NT.evaluate_close(npis indices(NSort 6))eq_refl n(fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,trace_sorted.
Qed.
Definition index_env {n}(x y z b:Term nat n) :=
  NT.update(NT.update(NT.update(NT.update(fun _=>None)0 x)1 y)2 z)3 b.
Definition trace_body_at {n}(x y z b:Term nat n) :=
  RC.open_term trace_body(index_env x y z b)eq_refl.
Theorem trace_body_beta {n}(x y z b:Term nat n) :
  reduces_to nat n(trace_at x y z b)(trace_body_at x y z b).
Proof.
  unfold trace_at,trace; eapply RC.closed_spine_reduce;[repeat constructor|reflexivity].
Qed.
Theorem trace_head_beta {n}(e:NT.environment n)x y z b result :
  NT.evaluate trace_body(NT.update(NT.update(NT.update(NT.update e 0 x)1 y)2 z)3 b)=Some result ->
  trace_at x y z b =ᵝ result.
Proof.
  intro H; unfold trace_at; cbn [NB.apply_spine].
  eapply NB.named_application4_beta;[apply NT.evaluate_close|exact H].
Qed.

End GuardedComparisonTrace.
