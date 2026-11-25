(** An actual traversal reaches every substituted occurrence after beta.
    The implementation contracts the real redex, then follows the old syntax
    address. Mapped zippers justify the binder lifting; their construction is
    not an extra runtime operation or an assumed typing transport. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateEndpointCost
  PositiveNormalizationCertificates WeakHeadStepExecution ScopedTermZipper
  ScopedQueryMoves ScopedQueryExecution SubstitutedTermZipper.

Module SubstitutionQueryPaths.
Import NativeProofCodes.NativeProofCodes CertificateEndpointCost.CertificateEndpointCost
  PositiveNormalizationCertificates.PositiveNormalizationCertificates ScopedTermZipper.ScopedTermZipper
  ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution
  SubstitutedTermZipper.SubstitutedTermZipper.

Theorem execute_append actions : forall rest k (x y z : configuration k) ps qs,
  fst (execute actions x)=Some (y,ps) -> fst (execute rest y)=Some (z,qs) ->
  fst (execute (List.app actions rest) x)=Some (z,List.app ps qs).
Proof.
  induction actions as [|a actions IH];intros rest k x y z ps qs E F;cbn [List.app execute fst] in E|-*.
  - injection E as <- <-;exact F.
  - destruct a as [side|w].
    + destruct (descend side x) as [v|] eqn:D;cbn [fst] in E|-*;[|discriminate].
      exact (IH _ _ _ _ _ _ _ E F).
    + destruct (expand w x) as [[[p v]|] c] eqn:D;cbn [fst] in E|-*;[|discriminate].
      destruct (fst (execute actions v)) as [[r rs]|] eqn:R;cbn [option_map] in E;[|discriminate].
      injection E as <- <-;rewrite (IH _ _ _ _ _ _ _ R F);reflexivity.
Qed.

Theorem execute_address n k (inner : zipper n k) : forall j (outer : zipper k j) t,
  fst (execute (map Down (address inner)) (Focus outer (plug inner t)))=
    Some (Focus (compose inner _ outer) t,Datatypes.nil).
Proof.
  induction inner;intros j outer u;cbn [address plug compose];[reflexivity| | | | | |].
  all: rewrite map_app; eapply execute_append with (ps:=Datatypes.nil) (qs:=Datatypes.nil);
    [apply IHinner|reflexivity].
Qed.

Theorem execute_substituted_address n k (inner : zipper n k) : forall j l
  (outer : zipper j l) (s : Fin k->Term nat j) t,
  fst (execute (map Down (address inner)) (Focus outer (replace s (plug inner t))))=
    Some (embed_focus outer (mapped_focus (map_zipper inner j s) t),Datatypes.nil).
Proof.
  intros j l outer s t.
  rewrite map_plug,<-(map_address _ _ inner j s).
  destruct (map_zipper inner j s) as [m z v];cbn [mapped_root mapped_address mapped_focus embed_focus].
  apply execute_address.
Qed.

Definition beta_actions {n k} (inner : zipper n (S k)) da du :=
  Datatypes.cons (Expand (WBeta da du)) (map Down (address inner)).
Theorem execute_beta n k j (outer : zipper k j) (inner : zipper n (S k)) Ann t u da du :
  fst (execute (beta_actions inner da du) (Focus outer (app (lam Ann (plug inner t)) u)))=
    Some (beta_focus outer inner t u,
      Datatypes.cons (lift_step outer (Contract Ann (plug inner t) u)) Datatypes.nil).
Proof.
  unfold beta_actions;cbn [execute expand WeakHeadStepExecution.run fst].
  rewrite step_endpoints_value;cbn [fst snd step_target].
  change (option_map (fun z=>let '(y,ps):=z in
      (y,Datatypes.cons (lift_step outer (Contract Ann (plug inner t) u)) ps))
    (fst (execute (map Down (address inner))
      (Focus outer (replace (@push nat 0 k u) (plug inner t)))))=
    Some (beta_focus outer inner t u,
      Datatypes.cons (lift_step outer (Contract Ann (plug inner t) u)) Datatypes.nil)).
  rewrite execute_substituted_address;reflexivity.
Qed.

End SubstitutionQueryPaths.
Print Assumptions SubstitutionQueryPaths.execute_append.
Print Assumptions SubstitutionQueryPaths.execute_address.
Print Assumptions SubstitutionQueryPaths.execute_substituted_address.
Print Assumptions SubstitutionQueryPaths.execute_beta.
