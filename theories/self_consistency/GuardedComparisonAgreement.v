(** Arbitrary guarded traces agree with the actual comparator.  The rank-three
    fold ignores the independent leaf views; it does not attempt to eliminate
    into the rank-six unguarded Trace type. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction Preservation DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectREval DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier GuardedTables
  InternalCodeComparison InternalExecutionGraph InternalComparisonGraph InternalHeadObservation
  BooleanAgreement NamedTemplates NamedBeta RepresentedCheckerClauses
  ComparisonTraceAgreement GuardedComparisonTrace.
Import ListNotations.

Module GuardedComparisonAgreement.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module GT := GuardedTables.GuardedTables.
Module CMP := InternalCodeComparison.InternalCodeComparison.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Module IG := InternalComparisonGraph.InternalComparisonGraph.
Module IH := InternalHeadObservation.InternalHeadObservation.
Module BA := BooleanAgreement.BooleanAgreement.
Module TA := ComparisonTraceAgreement.ComparisonTraceAgreement.
Module GCT := GuardedComparisonTrace.GuardedComparisonTrace.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.

Definition atom_fields := [(201,IG.C);(211,IH.View(NVar 201))].
Definition atom_result t := TA.AtM (NClosed(IC.atom t))(NVar 201)
  (IG.AtomZip t(NVar 201))(IG.Test t(NVar 201)).
Definition atom_case_type t := close(npis atom_fields(atom_result t))
  (ltac:(destruct t;reflexivity)).
Definition atom_handler t := close(nlams atom_fields
  (NApp(NClosed(TA.atom_handler t))(NVar 201)))eq_refl.
Local Opaque IC.carrier IC.atom GT.boolean CMP.zip CMP.atom_zip CMP.is_atom
  IH.view TA.atom_handler TA.motive_term.
Theorem atom_case_sorted t : Typed ε(atom_case_type t)(𝓤 5).
Proof.
  unfold atom_case_type;TA.expose_close;rewrite?lift_closed_zero.
  eapply(tPi(a:=2)(b:=5));[apply IC.carrier_sorted|].
  eapply(tPi(a:=4)(b:=3));[apply IH.view_application;TA.local_variable|].
  apply TA.observe_sorted.
  - apply lift_closed_typed,IC.atom_typed.
  - TA.local_variable.
  - apply IG.atom_zip_application;TA.local_variable.
  - apply IG.is_atom_application;TA.local_variable.
Qed.
Theorem atom_case_typed t : Typed ε(atom_handler t)(atom_case_type t).
Proof.
  unfold atom_handler,atom_case_type;TA.expose_close;rewrite?lift_closed_zero.
  eapply tLam;[apply IC.carrier_sorted|].
  eapply tLam;[apply IH.view_application;TA.local_variable|].
  pose proof(lift_closed_typed (ε & IC.carrier & IH.view_at V0) _ _ (TA.atom_case_typed t))as H.
  unfold TA.atom_case_type in H.
  repeat match type of H with
  | context[@lift_closed ?n(close ?u ?ok)]=>rewrite(@TA.lifted_evaluation n u ok _ eq_refl)in H
  end.
  pose proof(tApp H (tV (ε & IC.carrier & IH.view_at V0)(fsucc fzero)))as K.
  unfold TA.observe_at,NB.apply_spine in K;structural_substitution_in K.
  exact K.
Qed.
Local Opaque atom_handler.
Definition arguments {n}:list(Term nat n):=[lift_closed TA.motive_term]++
  map(fun t=>lift_closed(atom_handler t))IC.tags++
  map(fun t=>lift_closed(TA.pair_atom_handler t))IC.tags++[lift_closed TA.pair_handler].
Definition consume_at {n}(p:Term nat n):=NB.apply_spine p arguments.
Ltac normalize_case H :=
  unfold atom_case_type,TA.pair_atom_case_type,TA.pair_case_type in H;
  repeat match type of H with
  | context[@lift_closed ?n(close ?t ?ok)]=>rewrite(@TA.lifted_evaluation n t ok _ eq_refl)in H
  end;
  repeat progress rewrite <-lift_closed_shift;exact H.
Theorem consume_observe_typed {n}(G:Ctx nat n)x y z b p :
  @wf nat RankSorts n G ->
  Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
  Typed G z(CMP.zip_at x y)->Typed G b(lift_closed GT.boolean)->
  Typed G p(GCT.trace_at x y z b)->
  Typed G(consume_at p)(TA.observe_at x y z b).
Proof.
  intros W Hx Hy Hz Hb Hp.
  assert(HT:Typed G(GCT.trace_body_at x y z b)(𝓤 6)).
  { eapply subject_reduction';[exact(GCT.trace_application G x y z b Hx Hy Hz Hb)|exact W|apply GCT.trace_body_beta]. }
  pose proof(tConv Hp HT(RkEval.reduction_equiv _ _ (GCT.trace_body_beta x y z b)))as HP.
  unfold consume_at.
  eapply NB.named_spine_application with(fields:=GCT.fields)(e:=GCT.index_env x y z b)
    (body:=GCT.At(NVar 0)(NVar 1)(NVar 2)(NVar 3)).
  - unfold arguments,GCT.fields,IC.tags;cbn[map List.app].
    repeat(eapply NB.named_spine_cons;[reflexivity|
      lazymatch goal with
      | |-Typed _ (lift_closed TA.motive_term) _=>exact(lift_closed_typed G _ _ TA.motive_typed)
      | |-Typed _ (lift_closed(atom_handler ?t)) _=>let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ (atom_case_typed t))as H;normalize_case H
      | |-Typed _ (lift_closed(TA.pair_atom_handler ?t)) _=>let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ (TA.pair_atom_case_typed t))as H;normalize_case H
      | |-Typed _ (lift_closed TA.pair_handler) _=>let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ TA.pair_case_typed)as H;normalize_case H
      end|]);constructor.
  - exact(RC.open_term_evaluates GCT.trace_body(GCT.index_env x y z b)eq_refl).
  - reflexivity.
  - exact HP.
Qed.
Theorem consume_same_typed {n}(G:Ctx nat n)x y z b p :
  @wf nat RankSorts n G ->
  Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
  Typed G z(CMP.zip_at x y)->Typed G b(lift_closed GT.boolean)->
  Typed G p(GCT.trace_at x y z b)->
  Typed G(consume_at p)(EG.same_at(CMP.compare_at x y z)b).
Proof.
  intros W Hx Hy Hz Hb Hp;eapply tConv.
  - exact(consume_observe_typed G x y z b p W Hx Hy Hz Hb Hp).
  - apply BA.same_application;[apply IG.compare_application;assumption|exact Hb].
  - apply RkEval.reduction_equiv,TA.observe_beta.
Qed.
Definition agreement_args := [NClosed TA.motive_term]++
  map(fun t=>NClosed(atom_handler t))IC.tags++
  map(fun t=>NClosed(TA.pair_atom_handler t))IC.tags++[NClosed TA.pair_handler].
Definition agreement_fields := GCT.indices++[(4,GCT.Trace(NVar 0)(NVar 1)(NVar 2)(NVar 3))].
Definition agreement_body := napps(NVar 4)agreement_args.
Definition agreement_type := close(npis agreement_fields(TA.Observation(NVar 0)(NVar 1)(NVar 2)(NVar 3)))eq_refl.
Definition agreement := close(nlams agreement_fields agreement_body)eq_refl.
Local Opaque GCT.trace.
Theorem agreement_type_sorted : Typed ε agreement_type(𝓤 7).
Proof.
  unfold agreement_type;TA.expose_close;rewrite?lift_closed_zero.
  eapply(tPi(a:=2)(b:=7));[apply IC.carrier_sorted|].
  eapply(tPi(a:=2)(b:=7));[exact(lift_closed_typed _ _ _ IC.carrier_sorted)|].
  eapply(tPi(a:=4)(b:=7));[apply IG.zip_application;TA.local_variable|].
  eapply(tPi(a:=1)(b:=7));[exact(lift_closed_typed _ _ _ GT.boolean_sorted)|].
  eapply(tPi(a:=6)(b:=3));[apply GCT.trace_application;TA.local_variable|].
  apply BA.same_application;[apply IG.compare_application;TA.local_variable|TA.local_variable].
Qed.
Lemma trace_variable {n}(G:Ctx nat n)x y z b :
  Typed(G & GCT.trace_at x y z b)(var fzero)
    (GCT.trace_at(shift x)(shift y)(shift z)(shift b)).
Proof.
  assert(E:shift(GCT.trace_at x y z b)=
    GCT.trace_at(shift x)(shift y)(shift z)(shift b)).
  { unfold shift,GCT.trace_at;cbn[NB.apply_spine].
    rewrite?rename_application,?rename_lift_closed;reflexivity. }
  rewrite <-E;exact(tV(G & GCT.trace_at x y z b)fzero).
Qed.
Theorem agreement_typed : Typed ε agreement agreement_type.
Proof.
  unfold agreement,agreement_type;TA.expose_close;rewrite?lift_closed_zero.
  eapply tLam;[apply IC.carrier_sorted|].
  eapply tLam;[exact(lift_closed_typed _ _ _ IC.carrier_sorted)|].
  eapply tLam;[apply IG.zip_application;TA.local_variable|].
  eapply tLam;[exact(lift_closed_typed _ _ _ GT.boolean_sorted)|].
  eapply tLam;[apply GCT.trace_application;TA.local_variable|].
  eapply(consume_same_typed _ (var(fsucc(fsucc(fsucc(fsucc fzero)))))
    (var(fsucc(fsucc(fsucc fzero))))(var(fsucc(fsucc fzero)))(var(fsucc fzero))(var fzero)).
  - eapply wf_cons;[|apply GCT.trace_application;TA.local_variable].
    eapply wf_cons;[|exact(lift_closed_typed _ _ _ GT.boolean_sorted)].
    eapply wf_cons;[|apply IG.zip_application;TA.local_variable].
    eapply wf_cons;[|exact(lift_closed_typed _ _ _ IC.carrier_sorted)].
    eapply wf_cons;[constructor|apply IC.carrier_sorted].
  - TA.local_variable.
  - TA.local_variable.
  - TA.local_variable.
  - TA.local_variable.
  - exact(trace_variable _ (var(fsucc(fsucc(fsucc fzero))))
      (var(fsucc(fsucc fzero)))(var(fsucc fzero))(var fzero)).
Qed.
Definition agreement_at {n}(x y z b p:Term nat n) :=
  NB.apply_spine(lift_closed agreement)[x;y;z;b;p].
Theorem agreement_application {n}(G:Ctx nat n)x y z b p :
  Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
  Typed G z(CMP.zip_at x y)->Typed G b(lift_closed GT.boolean)->
  Typed G p(GCT.trace_at x y z b)->
  Typed G(agreement_at x y z b p)(EG.same_at(CMP.compare_at x y z)b).
Proof.
  intros Hx Hy Hz Hb Hp;unfold agreement_at.
  eapply NB.named_spine_application with(fields:=agreement_fields)(e:=fun _=>None)
    (body:=TA.Observation(NVar 0)(NVar 1)(NVar 2)(NVar 3)).
  - eapply NB.named_spine_cons;[reflexivity|exact Hx|].
    eapply NB.named_spine_cons;[reflexivity|exact Hy|].
    eapply NB.named_spine_cons;[reflexivity|exact Hz|].
    eapply NB.named_spine_cons;[reflexivity|exact Hb|].
    eapply NB.named_spine_cons;[reflexivity|exact Hp|constructor].
  - exact(NT.evaluate_close(npis agreement_fields(TA.Observation(NVar 0)(NVar 1)(NVar 2)(NVar 3)))eq_refl n(fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,agreement_typed.
Qed.
Theorem agreement_beta {n}(x y z b p:Term nat n) :
  reduces_to nat n(agreement_at x y z b p)(consume_at p).
Proof.
  unfold agreement_at,agreement;eapply RC.closed_spine_reduce;[repeat constructor|reflexivity].
Qed.
End GuardedComparisonAgreement.
