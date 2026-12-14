(** The SAME raw Analysis rules and operation guards, observed at motive U0.
    This is a distinct, weaker Church interface, not a replacement for original
    Typing or an assertion that a computed target has the old U4 Analysis.
    Old Analysis lowers by explicit padding. Low Bottom fills an opened low
    algebra, so the earlier false-source obstruction does not apply here.
    Worker construction, original-typing soundness and termination are absent. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisNative
  LowValidityRankPilot LowValidityObservations NamedBeta NamedInstantiation SortedLambdaCheck.
Import ListNotations.

Module ResourceAnalysisObservations.
Import CommonCodes Core Structural.
Import ResourceAnalysisNative.ResourceAnalysisNative.

Definition predicate0 := npis indices (NSort 0).
Definition fields0 trace := [(20,predicate0);(21,predicate0)] ++
  map (fun r => (method r,npis (args_from trace (NVar 20) (NVar 21) r)
    (conclusion (NVar 20) (NVar 21) r))) rules.
Definition globals := [(0,C)] ++ indices.
Definition template0 (arguments:bool) trace := nlams globals
  (npis (fields0 trace)
    (napps (NVar (if arguments then 21 else 20)) (map NVar [1;2;3;4;5]))).
Definition observation arguments := close
  (template0 arguments (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))
  (ltac:(destruct arguments;reflexivity)).
Definition Observes arguments s m d g a e :=
  napps (NClosed (observation arguments)) [s;m;d;g;a;e].
Lemma holds_is_existing b : LowValidityObservations.LowValidityObservations.Holds b =
  BranchingCarrier.BranchingCarrier.Holds b.
Proof. reflexivity. Qed.

Definition open_observation arguments : Term nat 1 :=
  match assemble (template0 arguments (NVar 90)) [90] with
  | Some t => t | None => 𝓤 0 end.
Lemma open_observation_typed arguments :
  Typed (ε & ResourceComparisonOperations.ResourceComparisonOperations.trace_type)
    (open_observation arguments) (lift_closed graph_type).
Proof. destruct arguments;RkCheck.certify_with 4096. Qed.
Theorem observation_sorted arguments : Typed ε (observation arguments) graph_type.
Proof.
  eapply (NamedInstantiation.NamedInstantiation.instantiate_closed
    (template0 arguments (NVar 90)) 90
    ResourceComparisonOperations.ResourceComparisonOperations.trace
    ResourceComparisonOperations.ResourceComparisonOperations.trace_type
    (open_observation arguments) graph_type).
  - destruct arguments;reflexivity.
  - destruct arguments;apply NamedTemplates.NamedTemplates.close_evaluate.
  - exact ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted.
  - exact (open_observation_typed arguments).
Qed.

Definition trace_parameters :=
  [(90,NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace_type)].
Definition trace_environment := NamedTemplates.NamedTemplates.update
  (NamedTemplates.NamedTemplates.names []) 90
  ResourceComparisonOperations.ResourceComparisonOperations.trace.
Lemma trace_spine : NamedBeta.NamedBeta.NamedSpine ε trace_parameters
  (NamedTemplates.NamedTemplates.names [])
  [ResourceComparisonOperations.ResourceComparisonOperations.trace] trace_environment.
Proof.
  unfold trace_parameters,trace_environment.
  eapply NamedBeta.NamedBeta.named_spine_cons with
    (U:=ResourceComparisonOperations.ResourceComparisonOperations.trace_type).
  - cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity.
  - exact ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted.
  - constructor.
Qed.
Lemma evaluate_update_closed t x c (e:NamedTemplates.NamedTemplates.environment 0) :
  NamedTemplates.NamedTemplates.evaluate t (NamedTemplates.NamedTemplates.update e x c)=
  NamedTemplates.NamedTemplates.evaluate
    (NamedTemplates.NamedTemplates.substitute_named x c t) e.
Proof.
  rewrite NamedTemplates.NamedTemplates.evaluate_substitute_named,lift_closed_zero;
  reflexivity.
Qed.

(** Low falsity supplies a result only AFTER its U0 algebra has been opened. *)
Definition abort_type_template arguments trace := npis (globals ++ [(6,NClosed Bottom)])
  (napps (template0 arguments trace) (map NVar [0;1;2;3;4;5])).
Definition abort_template (arguments:bool) trace :=
  nlams (globals ++ [(6,NClosed Bottom)] ++ fields0 trace)
    (NApp (NVar 6)
      (napps (NVar (if arguments then 21 else 20)) (map NVar [1;2;3;4;5]))).
Definition generic_abort_type arguments := close
  (npis trace_parameters (abort_type_template arguments (NVar 90)))
  (ltac:(destruct arguments;reflexivity)).
Definition generic_abort arguments := close
  (nlams trace_parameters (abort_template arguments (NVar 90)))
  (ltac:(destruct arguments;reflexivity)).
Theorem generic_abort_type_sorted arguments :
  Typed ε (generic_abort_type arguments) (𝓤 12).
Proof. destruct arguments;RkCheck.certify_with 4096. Qed.
Theorem generic_abort_typed arguments :
  Typed ε (generic_abort arguments) (generic_abort_type arguments).
Proof.
  apply (SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
    8192 (generic_abort arguments) ε (generic_abort_type arguments) 12).
  - constructor.
  - exact (generic_abort_type_sorted arguments).
  - destruct arguments;vm_compute;reflexivity.
Qed.
Definition abort_type arguments := close
  (abort_type_template arguments
    (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))
  (ltac:(destruct arguments;reflexivity)).
Definition abort arguments := app (generic_abort arguments)
  ResourceComparisonOperations.ResourceComparisonOperations.trace.
Theorem abort_typed arguments : Typed ε (abort arguments) (abort_type arguments).
Proof.
  change (Typed ε (NamedBeta.NamedBeta.apply_spine (generic_abort arguments)
    [ResourceComparisonOperations.ResourceComparisonOperations.trace]) (abort_type arguments)).
  eapply NamedBeta.NamedBeta.named_spine_application with
    (fields:=trace_parameters) (e:=NamedTemplates.NamedTemplates.names [])
    (F:=generic_abort_type arguments) (body:=abort_type_template arguments (NVar 90)).
  - exact trace_spine.
  - apply NamedTemplates.NamedTemplates.close_evaluate.
  - unfold trace_environment;rewrite evaluate_update_closed;
    destruct arguments;apply NamedTemplates.NamedTemplates.close_evaluate.
  - exact (generic_abort_typed arguments).
Qed.

(** Padding is explicit: Unit3 -> P(indices) has exact rank4, even though
    P(indices) has rank0. Every recursive premise is unpadded by star3. *)
Definition padded p := nlams indices
  (nArrow (NClosed LowValidityRankPilot.LowValidityRankPilot.unit3)
    (napps p (map NVar [1;2;3;4;5]))).
Definition lowered_case trace r :=
  nlams (args_from trace (padded (NVar 20)) (padded (NVar 21)) r)
    (NLam 80 (NClosed LowValidityRankPilot.LowValidityRankPilot.unit3)
      (napps (NVar (method r))
        (map (fun it => let i:=fst it in
          if recursive r i then
            NApp (NVar i) (NClosed LowValidityRankPilot.LowValidityRankPilot.star3)
          else NVar i)
        (args_from trace (padded (NVar 20)) (padded (NVar 21)) r)))).
Definition lowering_inputs arguments trace := globals ++
  [(6,napps (graph_template arguments trace) (map NVar [0;1;2;3;4;5]))].
Definition lowering_type_template arguments trace := npis (lowering_inputs arguments trace)
  (napps (template0 arguments trace) (map NVar [0;1;2;3;4;5])).
Definition lowering_template arguments trace :=
  nlams (lowering_inputs arguments trace ++ fields0 trace)
    (NApp (napps (NVar 6)
      ([padded (NVar 20);padded (NVar 21)] ++ map (lowered_case trace) rules))
      (NClosed LowValidityRankPilot.LowValidityRankPilot.star3)).
Definition generic_lowering_type arguments := close
  (npis trace_parameters (lowering_type_template arguments (NVar 90)))
  (ltac:(destruct arguments;reflexivity)).
Definition generic_lowering arguments := close
  (nlams trace_parameters (lowering_template arguments (NVar 90)))
  (ltac:(destruct arguments;reflexivity)).
Theorem generic_lowering_type_sorted arguments :
  Typed ε (generic_lowering_type arguments) (𝓤 13).
Proof. destruct arguments;RkCheck.certify_with 4096. Qed.
Theorem generic_lowering_typed arguments :
  Typed ε (generic_lowering arguments) (generic_lowering_type arguments).
Proof.
  apply (SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
    16384 (generic_lowering arguments) ε (generic_lowering_type arguments) 13).
  - constructor.
  - exact (generic_lowering_type_sorted arguments).
  - destruct arguments;vm_compute;reflexivity.
Qed.
Definition lowering_type arguments := close
  (lowering_type_template arguments
    (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))
  (ltac:(destruct arguments;reflexivity)).
Definition lowering arguments := app (generic_lowering arguments)
  ResourceComparisonOperations.ResourceComparisonOperations.trace.
Theorem lowering_typed arguments : Typed ε (lowering arguments) (lowering_type arguments).
Proof.
  change (Typed ε (NamedBeta.NamedBeta.apply_spine (generic_lowering arguments)
    [ResourceComparisonOperations.ResourceComparisonOperations.trace]) (lowering_type arguments)).
  eapply NamedBeta.NamedBeta.named_spine_application with
    (fields:=trace_parameters) (e:=NamedTemplates.NamedTemplates.names [])
    (F:=generic_lowering_type arguments) (body:=lowering_type_template arguments (NVar 90)).
  - exact trace_spine.
  - apply NamedTemplates.NamedTemplates.close_evaluate.
  - unfold trace_environment;rewrite evaluate_update_closed;
    destruct arguments;apply NamedTemplates.NamedTemplates.close_evaluate.
  - exact (generic_lowering_typed arguments).
Qed.

(** The installed interfaces name the actual closed graph families. They are
    not merely typings of the open templates used for economical checking. *)
Definition literal_abort_type arguments := close (npis (globals ++ [(6,NClosed Bottom)])
  (napps (NClosed (observation arguments)) (map NVar [0;1;2;3;4;5]))) eq_refl.
Lemma observation_inline arguments n (e:NamedTemplates.NamedTemplates.environment n) :
  NamedTemplates.NamedTemplates.evaluate
    (template0 arguments (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)) e =
  NamedTemplates.NamedTemplates.evaluate (NClosed (observation arguments)) e.
Proof. apply NamedTemplates.NamedTemplates.evaluate_close. Qed.
Lemma abort_type_literal arguments : abort_type arguments=literal_abort_type arguments.
Proof.
  pose proof (NamedTemplates.NamedTemplates.plug_congruence
    (npis (globals ++ [(6,NClosed Bottom)])
      (napps (NVar 98) (map NVar [0;1;2;3;4;5]))) 98
    (template0 arguments (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))
    (NClosed (observation arguments)) (observation_inline arguments) 0
    (NamedTemplates.NamedTemplates.names [])) as E.
  change (NamedTemplates.NamedTemplates.evaluate
    (abort_type_template arguments
      (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))
    (NamedTemplates.NamedTemplates.names []) =
    NamedTemplates.NamedTemplates.evaluate
    (npis (globals ++ [(6,NClosed Bottom)])
      (napps (NClosed (observation arguments)) (map NVar [0;1;2;3;4;5])))
    (NamedTemplates.NamedTemplates.names [])) in E.
  assert (L:NamedTemplates.NamedTemplates.evaluate
    (abort_type_template arguments
      (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))
    (NamedTemplates.NamedTemplates.names [])=Some (abort_type arguments))
    by apply NamedTemplates.NamedTemplates.close_evaluate.
  assert (R:NamedTemplates.NamedTemplates.evaluate
    (npis (globals ++ [(6,NClosed Bottom)])
      (napps (NClosed (observation arguments)) (map NVar [0;1;2;3;4;5])))
    (NamedTemplates.NamedTemplates.names [])=Some (literal_abort_type arguments))
    by apply NamedTemplates.NamedTemplates.close_evaluate.
  rewrite L,R in E;injection E;auto.
Qed.
Definition literal_lowering_type arguments := close
  (npis (globals ++ [(6,napps (NClosed (graph arguments)) (map NVar [0;1;2;3;4;5]))])
    (napps (NClosed (observation arguments)) (map NVar [0;1;2;3;4;5]))) eq_refl.
Lemma lowering_type_literal arguments : lowering_type arguments=literal_lowering_type arguments.
Proof.
  assert (Old:forall n (e:NamedTemplates.NamedTemplates.environment n),
    NamedTemplates.NamedTemplates.evaluate
      (graph_template arguments (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)) e =
    NamedTemplates.NamedTemplates.evaluate (NClosed (graph arguments)) e)
    by (intros;apply NamedTemplates.NamedTemplates.evaluate_close).
  pose (skeleton:=npis (globals ++ [(6,napps (NVar 97) (map NVar [0;1;2;3;4;5]))])
      (napps (NVar 98) (map NVar [0;1;2;3;4;5]))).
  pose proof (NamedTemplates.NamedTemplates.plug_congruence
    (NamedTemplates.NamedTemplates.plug 98
      (template0 arguments (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)) skeleton)
    97 (graph_template arguments (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))
    (NClosed (graph arguments)) Old 0 (NamedTemplates.NamedTemplates.names [])) as E1.
  pose proof (NamedTemplates.NamedTemplates.plug_congruence
    (NamedTemplates.NamedTemplates.plug 97 (NClosed (graph arguments)) skeleton)
    98 (template0 arguments (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))
    (NClosed (observation arguments)) (observation_inline arguments) 0
    (NamedTemplates.NamedTemplates.names [])) as E2.
  assert (E:NamedTemplates.NamedTemplates.evaluate
    (lowering_type_template arguments
      (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))
    (NamedTemplates.NamedTemplates.names []) =
    NamedTemplates.NamedTemplates.evaluate
      (npis (globals ++ [(6,napps (NClosed (graph arguments)) (map NVar [0;1;2;3;4;5]))])
          (napps (NClosed (observation arguments)) (map NVar [0;1;2;3;4;5])))
      (NamedTemplates.NamedTemplates.names [])).
  { destruct arguments; (etransitivity;[exact E1|exact E2]). }
  assert (L:NamedTemplates.NamedTemplates.evaluate
    (lowering_type_template arguments
      (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))
    (NamedTemplates.NamedTemplates.names [])=Some (lowering_type arguments))
    by apply NamedTemplates.NamedTemplates.close_evaluate.
  assert (R:NamedTemplates.NamedTemplates.evaluate
    (npis (globals ++ [(6,napps (NClosed (graph arguments)) (map NVar [0;1;2;3;4;5]))])
        (napps (NClosed (observation arguments)) (map NVar [0;1;2;3;4;5])))
    (NamedTemplates.NamedTemplates.names [])=Some (literal_lowering_type arguments))
    by apply NamedTemplates.NamedTemplates.close_evaluate.
  rewrite L,R in E;injection E;auto.
Qed.
Theorem literal_abort_typed arguments :
  Typed ε (abort arguments) (literal_abort_type arguments).
Proof. rewrite <-abort_type_literal;exact (abort_typed arguments). Qed.
Theorem literal_lowering_typed arguments :
  Typed ε (lowering arguments) (literal_lowering_type arguments).
Proof. rewrite <-lowering_type_literal;exact (lowering_typed arguments). Qed.

End ResourceAnalysisObservations.
Print Assumptions ResourceAnalysisObservations.observation_sorted.
Print Assumptions ResourceAnalysisObservations.abort_typed.
Print Assumptions ResourceAnalysisObservations.lowering_typed.
