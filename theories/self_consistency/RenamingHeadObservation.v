(** Head observations of the ORIGINAL annotated renaming graph.
    The graph's five literal constructors preserve the outer term constructor.
    The motive uses explicitly inhabited padding at EXACT rank twelve; no
    cumulativity, raw endpoint equality, FBound, or rejection premise is used.
    This statement does NOT extend to arbitrary term replacement. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  InternalResources InternalBinary InternalScope InternalRenamingLookup
  InternalRenaming InternalContextLookup InternalExecutionGraph BooleanAgreement
  InternalHeadObservation NamedTemplates NamedBeta RepresentedCheckerClauses
  RenamingRealization ScopeRealization RenamingLookupRealization BinaryRealization.
Import ListNotations.

Module RenamingHeadObservation.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module SC := InternalScope.InternalScope.
Module RL := InternalRenamingLookup.InternalRenamingLookup.
Module IR := InternalRenaming.InternalRenaming.
Module CL := InternalContextLookup.InternalContextLookup.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Module BA := BooleanAgreement.BooleanAgreement.
Module IH := InternalHeadObservation.InternalHeadObservation.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.
Module RR := RenamingRealization.RenamingRealization.
Module SR := ScopeRealization.ScopeRealization.
Module LR := RenamingLookupRealization.RenamingLookupRealization.
Module BR := BinaryRealization.BinaryRealization.
Module CMP := InternalCodeComparison.InternalCodeComparison.

Definition C := NClosed IC.carrier.
Fixpoint padding (depth : nat) : named :=
  match depth with 0 => NClosed Top | S k => nArrow (padding k) (NClosed Top) end.
Definition unit11 := close (padding 10) eq_refl.
Definition inhabit11 := close (NLam 90 (padding 9) (NClosed top_proof)) eq_refl.
Theorem unit11_sorted : Typed ε unit11 (𝓤 11).
Proof. RkCheck.certify_with 256. Qed.
Theorem inhabit11_typed : Typed ε inhabit11 unit11.
Proof. RkCheck.certify_with 256. Qed.

Definition observer (complement : bool) := if complement then IH.not_head else IH.head.
Definition Observe complement x := NApp (NClosed (observer complement)) x.
Definition Agreement complement x y :=
  napps (NClosed EG.same) [Observe complement x;Observe complement y].
Definition Padded complement x y := nArrow (NClosed unit11) (Agreement complement x y).
Definition motive complement := nlams [(10,C);(11,C);(12,C);(13,C);(14,C)]
  (Padded complement (NVar 13) (NVar 14)).
Definition motive_term complement := close (motive complement) (ltac:(destruct complement;reflexivity)).
Definition motive_type := close
  (nArrow C (nArrow C (nArrow C (nArrow C (nArrow C (NSort 12)))))) eq_refl.
Theorem motive_exact_rank complement : Typed ε (motive_term complement) motive_type.
Proof. destruct complement; RkCheck.certify_with 512. Qed.
Definition reflexive_point (complement is_sort : bool) :=
  NApp (NClosed EG.same_refl)
    (NClosed (GuardedTables.GuardedTables.point (if complement then negb is_sort else is_sort))).
Definition sort_case complement := nlams (IR.sort_arguments ++ [(90,NClosed unit11)])
  (reflexive_point complement true).
Definition var_case complement := nlams (IR.var_arguments ++ [(90,NClosed unit11)])
  (reflexive_point complement false).
Definition binder_case complement := nlams (IR.binder_codes ++ IR.binder_edges ++
  [(23,Padded complement (NVar 16) (NVar 17));
   (24,Padded complement (NVar 18) (NVar 19));(90,NClosed unit11)])
  (reflexive_point complement false).
Definition app_case complement := nlams (IR.app_codes ++
  [(17,Padded complement (NVar 13) (NVar 14));
   (18,Padded complement (NVar 15) (NVar 16));(90,NClosed unit11)])
  (reflexive_point complement false).
Definition observation_arguments := IR.rename_arguments ++
  [(7,IR.Rename (NVar 0) (NVar 1) (NVar 2) (NVar 3) (NVar 4) (NVar 5) (NVar 6))].
Definition observation_body complement := napps (NVar 7)
  [motive complement;sort_case complement;var_case complement;
   binder_case complement;binder_case complement;app_case complement;NClosed inhabit11].
Definition renaming_observation_type complement := close (npis observation_arguments
  (Agreement complement (NVar 5) (NVar 6))) (ltac:(destruct complement;reflexivity)).
Definition renaming_observation complement := close (nlams observation_arguments
  (observation_body complement)) (ltac:(destruct complement;reflexivity)).
Theorem renaming_observation_type_sorted complement :
  Typed ε (renaming_observation_type complement) (𝓤 17).
Proof. destruct complement; RkCheck.certify_with 16384. Qed.
Theorem renaming_observation_typed complement :
  Typed ε (renaming_observation complement) (renaming_observation_type complement).
Proof. destruct complement; RkCheck.certify_with 65536. Qed.

Definition observe_at {n} complement (x : Term nat n) := app (lift_closed (observer complement)) x.
Definition rename_at {n} (f base source target depth x y : Term nat n) :=
  NB.apply_spine (lift_closed IR.renaming) [f;base;source;target;depth;x;y].
Definition f_type : closed_term := close RL.FType eq_refl.
Definition renaming_observation_at {n} complement (f base source target depth x y h : Term nat n) :=
  NB.apply_spine (lift_closed (renaming_observation complement)) [f;base;source;target;depth;x;y;h].
Theorem renaming_observation_application {n} (G : Ctx nat n) complement f base source target depth x y h :
  Typed G f (lift_closed f_type) -> Typed G base (lift_closed IC.carrier) ->
  Typed G source (lift_closed IC.carrier) -> Typed G target (lift_closed IC.carrier) ->
  Typed G depth (lift_closed IC.carrier) -> Typed G x (lift_closed IC.carrier) ->
  Typed G y (lift_closed IC.carrier) -> Typed G h (rename_at f base source target depth x y) ->
  Typed G (renaming_observation_at complement f base source target depth x y h)
    (EG.same_at (observe_at complement x) (observe_at complement y)).
Proof.
  intros Hf Hb Hs Ht Hd Hx Hy Hh; unfold renaming_observation_at.
  eapply NB.named_spine_application with (fields:=observation_arguments)
    (e:=fun _=>None) (body:=Agreement complement (NVar 5) (NVar 6)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hf|].
    eapply NB.named_spine_cons; [reflexivity|exact Hb|].
    eapply NB.named_spine_cons; [reflexivity|exact Hs|].
    eapply NB.named_spine_cons; [reflexivity|exact Ht|].
    eapply NB.named_spine_cons; [reflexivity|exact Hd|].
    eapply NB.named_spine_cons; [reflexivity|exact Hx|].
    eapply NB.named_spine_cons; [reflexivity|exact Hy|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|constructor].
  - exact (NT.evaluate_close (npis observation_arguments
      (Agreement complement (NVar 5) (NVar 6)))
      (ltac:(destruct complement;reflexivity)) n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,renaming_observation_typed.
Qed.

Definition shift_arguments := [(0,C);(1,C);(2,C);(3,C);
  (4,CL.Shift (NVar 0) (NVar 1) (NVar 2) (NVar 3))].
Definition shift_observation_type complement := close (npis shift_arguments
  (Agreement complement (NVar 2) (NVar 3))) (ltac:(destruct complement;reflexivity)).
Definition shift_observation complement := close (nlams shift_arguments
  (napps (NClosed (renaming_observation complement))
    [RL.ShiftEnv (NVar 0);NVar 1;NVar 0;NVar 1;InternalResources.InternalResources.stop;
     NVar 2;NVar 3;NVar 4])) (ltac:(destruct complement;reflexivity)).
Theorem shift_observation_type_sorted complement : Typed ε (shift_observation_type complement) (𝓤 17).
Proof. destruct complement; RkCheck.certify_with 16384. Qed.
Theorem shift_observation_typed complement :
  Typed ε (shift_observation complement) (shift_observation_type complement).
Proof. destruct complement; RkCheck.certify_with 131072. Qed.

(** Scope supplies a view of the WHOLE endpoint. No inversion, alignment,
    or views of arbitrary subfields of an independent comparison witness
    are inferred. A comparison leaf still needs its own structural provenance. *)
Definition ViewPair a b := napps (NClosed IH.view_pair) [a;b].
Definition scope_view_motive := nlams [(10,C);(11,C)] (IH.View (NVar 11)).
Definition scope_view_sort := nlams [(10,C);(11,C);
  (14,InternalBinary.InternalBinary.Num (NVar 10));
  (15,InternalBinary.InternalBinary.Num (NVar 11))]
  (ViewPair (NClosed (IC.atom TSort)) (NVar 11)).
Definition scope_view_var := nlams [(10,C);(11,C);(14,SC.Index (NVar 10) (NVar 11))]
  (ViewPair (NClosed (IC.atom TVar)) (NVar 11)).
Definition scope_view_binder tag := nlams [(10,C);(11,C);(12,C);(13,C);
  (14,InternalBinary.InternalBinary.Succ (NVar 10) (NVar 11));
  (15,IH.View (NVar 12));(16,IH.View (NVar 13))]
  (ViewPair (NClosed (IC.atom tag)) (InternalResources.InternalResources.node (NVar 12) (NVar 13))).
Definition scope_view_app := nlams [(10,C);(12,C);(13,C);
  (15,IH.View (NVar 12));(16,IH.View (NVar 13))]
  (ViewPair (NClosed (IC.atom TApp)) (InternalResources.InternalResources.node (NVar 12) (NVar 13))).
Definition scope_view_arguments := [(0,C);(1,C);(2,SC.Scope (NVar 0) (NVar 1))].
Definition scope_view_body := napps (NVar 2)
  [scope_view_motive;scope_view_sort;scope_view_var;scope_view_binder TPi;
   scope_view_binder TLam;scope_view_app].
Definition scope_view_type := close (npis scope_view_arguments (IH.View (NVar 1))) eq_refl.
Definition scope_view := close (nlams scope_view_arguments scope_view_body) eq_refl.
Theorem scope_view_type_sorted : Typed ε scope_view_type (𝓤 13).
Proof. RkCheck.certify_with 4096. Qed.
Theorem scope_view_typed : Typed ε scope_view scope_view_type.
Proof. RkCheck.certify_with 32768. Qed.
Definition scope_at {n} (bound x:Term nat n) := NB.apply_spine (lift_closed SC.scope) [bound;x].
Definition scope_view_at {n} (bound x h:Term nat n) := NB.apply_spine (lift_closed scope_view) [bound;x;h].
Theorem scope_view_application {n} (G:Ctx nat n) bound x h :
  Typed G bound (lift_closed IC.carrier) -> Typed G x (lift_closed IC.carrier) ->
  Typed G h (scope_at bound x) -> Typed G (scope_view_at bound x h) (IH.view_at x).
Proof.
  intros Hb Hx Hh; unfold scope_view_at.
  eapply NB.named_spine_application with (fields:=scope_view_arguments)
    (e:=fun _=>None) (body:=IH.View (NVar 1)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hb|].
    eapply NB.named_spine_cons; [reflexivity|exact Hx|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|constructor].
  - exact (NT.evaluate_close (npis scope_view_arguments (IH.View (NVar 1))) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,scope_view_typed.
Qed.

Definition shift_at {n} (source target x y:Term nat n) :=
  rename_at (app (lift_closed RL.bounded_shift) source) target source target
    (lift_closed (IC.atom NZero)) x y.
Definition shift_observation_at {n} complement (source target x y h:Term nat n) :=
  NB.apply_spine (lift_closed (shift_observation complement)) [source;target;x;y;h].
Theorem shift_observation_application {n} (G:Ctx nat n) complement source target x y h :
  Typed G source (lift_closed IC.carrier) -> Typed G target (lift_closed IC.carrier) ->
  Typed G x (lift_closed IC.carrier) -> Typed G y (lift_closed IC.carrier) ->
  Typed G h (shift_at source target x y) ->
  Typed G (shift_observation_at complement source target x y h)
    (EG.same_at (observe_at complement x) (observe_at complement y)).
Proof.
  intros Hs Ht Hx Hy Hh; unfold shift_observation_at.
  eapply NB.named_spine_application with (fields:=shift_arguments)
    (e:=fun _=>None) (body:=Agreement complement (NVar 2) (NVar 3)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hs|].
    eapply NB.named_spine_cons; [reflexivity|exact Ht|].
    eapply NB.named_spine_cons; [reflexivity|exact Hx|].
    eapply NB.named_spine_cons; [reflexivity|exact Hy|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|constructor].
  - exact (NT.evaluate_close (npis shift_arguments (Agreement complement (NVar 2) (NVar 3)))
      (ltac:(destruct complement;reflexivity)) n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,shift_observation_typed.
Qed.

(** Specialize the proved Same transport to the actual negative-head
    observation. This is endpoint transport along Rename, not agreement
    with an independent comparison trace. *)
Definition B := NClosed GuardedTables.GuardedTables.boolean.
Definition Holds b := napps b [NSort 1;NClosed Top;NClosed Bottom].
Definition holds_transport_fields := [(0,B);(1,B);
  (2,napps (NClosed EG.same) [NVar 0;NVar 1])].
Definition holds_transport_result := nArrow (Holds (NVar 0)) (Holds (NVar 1)).
Definition holds_transport_type := close
  (npis holds_transport_fields holds_transport_result) eq_refl.
Definition holds_transport := close (nlams (holds_transport_fields ++ [(3,Holds (NVar 0))])
  (napps (NVar 2) [NLam 60 B (Holds (NVar 60));NVar 3])) eq_refl.
Theorem holds_transport_type_sorted : Typed ε holds_transport_type (𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem holds_transport_typed : Typed ε holds_transport holds_transport_type.
Proof. RkCheck.certify_with 512. Qed.
Definition holds_transport_at {n}(b c h:Term nat n) :=
  NB.apply_spine (lift_closed holds_transport) [b;c;h].
Theorem holds_transport_application {n}(G:Ctx nat n)b c h :
  Typed G b (lift_closed GuardedTables.GuardedTables.boolean) ->
  Typed G c (lift_closed GuardedTables.GuardedTables.boolean) ->
  Typed G h (EG.same_at b c) ->
  Typed G (holds_transport_at b c h) (Arrow (EG.holds_at b) (EG.holds_at c)).
Proof.
  intros Hb Hc Hh; unfold holds_transport_at.
  eapply NB.named_spine_application with (fields:=holds_transport_fields)
    (e:=fun _=>None) (body:=holds_transport_result).
  - eapply NB.named_spine_cons; [reflexivity|exact Hb|].
    eapply NB.named_spine_cons; [reflexivity|exact Hc|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|constructor].
  - exact (NT.evaluate_close (npis holds_transport_fields holds_transport_result) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,holds_transport_typed.
Qed.
Definition transported_not_sort {n} (f base source target depth x y h hx:Term nat n) :=
  app (holds_transport_at (IH.not_head_at x) (IH.not_head_at y)
    (renaming_observation_at true f base source target depth x y h)) hx.
Theorem transported_not_sort_typed {n}(G:Ctx nat n) f base source target depth x y h hx :
  Typed G f (lift_closed f_type) -> Typed G base (lift_closed IC.carrier) ->
  Typed G source (lift_closed IC.carrier) -> Typed G target (lift_closed IC.carrier) ->
  Typed G depth (lift_closed IC.carrier) -> Typed G x (lift_closed IC.carrier) ->
  Typed G y (lift_closed IC.carrier) -> Typed G h (rename_at f base source target depth x y) ->
  Typed G hx (IH.IsNotSort x) ->
  Typed G (transported_not_sort f base source target depth x y h hx) (IH.IsNotSort y).
Proof.
  intros Hf Hb Hs Ht Hd Hx Hy Hh Hp; unfold transported_not_sort.
  eapply arrow_application; [|exact Hp].
  apply holds_transport_application; [apply IH.not_head_application,Hx|apply IH.not_head_application,Hy|].
  apply renaming_observation_application; assumption.
Qed.
Definition standard_shift_observation {n} complement (t:Term nat n) :=
  shift_observation_at complement (LR.NatQuote n) (LR.NatQuote (S n))
    (IC.quote (encode_term t)) (IC.quote (encode_term (shift t))) (RR.shift_witness t).
Theorem standard_shift_observation_typed {n} complement (t:Term nat n) :
  Typed ε (standard_shift_observation complement t)
    (EG.same_at (observe_at complement (IC.quote (encode_term t)))
      (observe_at complement (IC.quote (encode_term (shift t))))).
Proof.
  unfold standard_shift_observation; apply shift_observation_application;
    try (rewrite lift_closed_zero;apply IC.quote_typed).
  change (Typed ε (RR.shift_witness t)
    (RR.RenameTerm (LR.shift_environment n) (LR.NatQuote (S n)) (LR.NatQuote n)
      (LR.NatQuote (S n)) (LR.NatQuote 0)
      (IC.quote (encode_term t)) (IC.quote (encode_term (shift t))))).
  apply RR.shift_witness_typed.
Qed.
Definition standard_scope_view {n}(t:Term nat n) :=
  scope_view_at (IC.quote (encode_nat n)) (IC.quote (encode_term t)) (SR.scope_witness t).
Theorem standard_scope_view_typed {n}(t:Term nat n) :
  Typed ε (standard_scope_view t) (IH.view_at (IC.quote (encode_term t))).
Proof.
  unfold standard_scope_view; apply scope_view_application;
    try (rewrite lift_closed_zero;apply IC.quote_typed).
  exact (SR.scope_witness_typed t).
Qed.

(** Forward unfolding retains the actual operation witness. *)
Definition rename_environment {n}(f base source target depth x y h:Term nat n) :=
  NT.update (NT.update (NT.update (NT.update (NT.update (NT.update (NT.update
    (NT.update (fun _=>None) 0 f) 1 base) 2 source) 3 target) 4 depth) 5 x) 6 y) 7 h.
Definition renaming_fold_at {n} complement (f base source target depth x y h:Term nat n) :=
  RC.open_term (observation_body complement) (rename_environment f base source target depth x y h)
    (ltac:(destruct complement;reflexivity)).
Theorem renaming_observation_beta {n} complement (f base source target depth x y h:Term nat n) :
  reduces_to nat n (renaming_observation_at complement f base source target depth x y h)
    (renaming_fold_at complement f base source target depth x y h).
Proof.
  unfold renaming_observation_at,renaming_observation,renaming_fold_at.
  eapply RC.closed_spine_reduce; [repeat constructor|apply RC.open_term_evaluates].
Qed.
Definition scope_environment {n}(bound x h:Term nat n) :=
  NT.update (NT.update (NT.update (fun _=>None) 0 bound) 1 x) 2 h.
Definition scope_fold_at {n}(bound x h:Term nat n) :=
  RC.open_term scope_view_body (scope_environment bound x h) eq_refl.
Theorem scope_view_beta {n}(bound x h:Term nat n) :
  reduces_to nat n (scope_view_at bound x h) (scope_fold_at bound x h).
Proof.
  unfold scope_view_at,scope_view,scope_fold_at.
  eapply RC.closed_spine_reduce; [repeat constructor|apply RC.open_term_evaluates].
Qed.

End RenamingHeadObservation.
