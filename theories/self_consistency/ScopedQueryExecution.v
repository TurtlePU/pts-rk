(** Execute finite descent/expansion traversals and construct their original
    root reduction traces. The trace length bound follows from the root
    profile; it is not supplied independently to the traversal. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  PositiveNormalizationCertificates PositiveNormalizationReductionProfile
  CertificateParallelTraces ScopedTermZipper ScopedQueryMoves.

Module ScopedQueryExecution.
Import NativeProofCodes.NativeProofCodes PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  ScopedTermZipper.ScopedTermZipper ScopedQueryMoves.ScopedQueryMoves.

Inductive action : Type := Down : bool->action | Expand : WCert->action.
Fixpoint execute {k} (actions : list action) (x : configuration k) :
  option (configuration k*list (StepCode k))*nat :=
  match actions with
  | Datatypes.nil=>(Some (x,Datatypes.nil),1)
  | Datatypes.cons a rest=>match a with
    | Down side=>match descend side x with
      | None=>(None,1)
      | Some y=>let r:=execute rest y in (fst r,1+snd r) end
    | Expand w=>let q:=expand w x in match fst q with
      | None=>(None,1+snd q)
      | Some (p,y)=>let r:=execute rest y in
        (option_map (fun z=>let '(y,ps):=z in (y,Datatypes.cons p ps)) (fst r),2+snd q+snd r)
      end end
  end.

Fixpoint connected {k} (ps : list (StepCode k)) (t u : Term nat k) : Prop :=
  match ps with
  | Datatypes.nil=>t=u
  | Datatypes.cons p ps=>step_source p=t /\ connected ps (step_target p) u
  end.
Theorem connected_steps k (ps : list (StepCode k)) : forall t u,
  connected ps t u -> Steps (length ps) t u.
Proof.
  induction ps as [|p ps IH];intros t u H;cbn [connected length] in *.
  - subst;constructor.
  - destruct H as [<- H];econstructor;[apply step_code_sound|apply IH,H].
Qed.
Theorem connected_parallel k (ps : list (StepCode k)) : forall t u,
  connected ps t u -> CertificateParallelTraces.run (map parallel_of_step ps) t=Some u.
Proof.
  induction ps as [|p ps IH];intros t u H;cbn [connected] in H;cbn [map CertificateParallelTraces.run].
  - subst;reflexivity.
  - destruct H as [<- H];rewrite (proj1 (parallel_endpoints _ p)),(proj2 (parallel_endpoints _ p)).
    assert (E : term_eqb (step_source p) (step_source p)=true) by (apply term_eqb_correct;reflexivity).
    rewrite E;apply IH,H.
Qed.

Theorem execute_connected actions : forall k (x y : configuration k) ps,
  fst (execute actions x)=Some (y,ps) -> connected ps (root x) (root y) /\ length ps<=length actions.
Proof.
  induction actions as [|a actions IH];intros k x y ps;cbn [execute fst length].
  - intro E;injection E as <- <-;split;reflexivity.
  - destruct a as [side|w].
    + destruct (descend side x) as [z|] eqn:E;cbn [fst];[|discriminate].
      intro H;destruct (IH _ _ _ _ H) as [HC HL].
      rewrite (descend_root side _ _ _ E) in HC;split;[exact HC|lia].
    + destruct (expand w x) as [[[p z]|] c] eqn:E;cbn [fst];[|discriminate].
      destruct (fst (execute actions z)) as [[v qs]|] eqn:F;cbn [option_map];[|discriminate].
      intro H;injection H as <- <-;destruct (IH _ _ _ _ F) as [HC HL].
      destruct (expand_endpoints _ w x z p ltac:(rewrite E;reflexivity)) as [ES ET].
      cbn [connected length];split;[split;[exact ES|rewrite ET;exact HC]|lia].
Qed.

Lemma profile_after k (t u : Term nat k) H M : Profile t H M -> step nat k t u -> Profile u H M.
Proof.
  intros HP HS j v HV;destruct (HP (S j) v (steps_step j t u v HS HV));split;lia.
Qed.

Theorem execute_depth actions : forall k (x y : configuration k) ps,
  fst (execute actions x)=Some (y,ps) ->
  length actions+length (position x)=length ps+length (position y).
Proof.
  induction actions as [|a actions IH];intros k x y ps;cbn [execute fst length].
  - intro E;injection E as <- <-;reflexivity.
  - destruct a as [side|w].
    + destruct (descend side x) as [z|] eqn:E;cbn [fst];[|discriminate].
      intro H;pose proof (IH _ _ _ _ H);pose proof (descend_position side _ _ _ E);lia.
    + destruct (expand w x) as [[[p z]|] c] eqn:E;cbn [fst];[|discriminate].
      destruct (fst (execute actions z)) as [[v qs]|] eqn:F;cbn [option_map];[|discriminate].
      intro H;injection H as <- <-;pose proof (IH _ _ _ _ F).
      rewrite (expand_position _ w x z p ltac:(rewrite E;reflexivity)) in H.
      cbn [length];lia.
Qed.

Theorem executed_action_bound actions k (x y : configuration k) ps H M :
  Profile (root x) H M -> fst (execute actions x)=Some (y,ps) -> length actions<=H+M.
Proof.
  intros HP E;destruct (execute_connected _ _ _ _ _ E) as [HC HL].
  destruct (HP _ _ (connected_steps _ _ _ _ HC)) as [HB HN].
  pose proof (execute_depth _ _ _ _ _ E);pose proof (position_nodes _ y);lia.
Qed.
Theorem execute_work actions : forall k (x : configuration k) H M,
  Profile (root x) H M -> snd (execute actions x)<=(length actions+1)*(expansion_charge M+2).
Proof.
  induction actions as [|a actions IH];intros k x H M HP;cbn [execute length snd].
  - nia.
  - destruct a as [side|w].
    + destruct (descend side x) as [y|] eqn:E;cbn [snd];[|nia].
      assert (PY : Profile (root y) H M) by (rewrite (descend_root side _ _ _ E);exact HP).
      pose proof (IH _ y H M PY);nia.
    + pose proof (expand_work _ w x M (profile_nodes _ _ _ _ HP)) as HW.
      destruct (expand w x) as [[[p y]|] c] eqn:E;cbn [fst snd] in HW|-*;[|nia].
      destruct (expand_endpoints _ w x y p ltac:(rewrite E;reflexivity)) as [ES ET].
      assert (PY : Profile (root y) H M).
      { eapply profile_after;[exact HP|rewrite <-ES,<-ET;apply step_code_sound]. }
      pose proof (IH _ y H M PY);nia.
Qed.

Theorem executed_profile actions k (x y : configuration k) ps H M :
  Profile (root x) H M -> fst (execute actions x)=Some (y,ps) ->
  length ps<=H /\ nodes (root y)<=M /\
  CertificateParallelTraces.run (map parallel_of_step ps) (root x)=Some (root y).
Proof.
  intros HP E;destruct (execute_connected _ _ _ _ _ E) as [HC HL].
  destruct (HP _ _ (connected_steps _ _ _ _ HC)) as [HB HN].
  split;[exact HB|split;[exact HN|apply connected_parallel,HC]].
Qed.

End ScopedQueryExecution.
Print Assumptions ScopedQueryExecution.execute_connected.
Print Assumptions ScopedQueryExecution.execute_work.
Print Assumptions ScopedQueryExecution.execute_depth.
Print Assumptions ScopedQueryExecution.executed_action_bound.
Print Assumptions ScopedQueryExecution.executed_profile.
