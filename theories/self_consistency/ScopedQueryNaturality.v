(** Successful raw traversals commute with capture-avoiding replacement and
    embedding in an outer term. These are simulations of the actual worker;
    mapped zippers are proof metadata, not extra runtime computations. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateEndpointCost
  PositiveNormalizationCertificates NormalizationReadbackScripts WeakHeadStepExecution
  ScopedTermZipper ScopedQueryMoves ScopedQueryExecution SubstitutedTermZipper SubstitutionQueryPaths.

Module ScopedQueryNaturality.
Import NativeProofCodes.NativeProofCodes CertificateEndpointCost.CertificateEndpointCost
  PositiveNormalizationCertificates.PositiveNormalizationCertificates NormalizationReadbackScripts.NormalizationReadbackScripts
  ScopedTermZipper.ScopedTermZipper ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution
  SubstitutedTermZipper.SubstitutedTermZipper SubstitutionQueryPaths.SubstitutionQueryPaths.

Definition map_focus {k j} (s : Fin k->Term nat j) (x : configuration k) : configuration j :=
  match x with Focus z t=>mapped_focus (map_zipper z j s) t end.
Theorem descend_map k j s side (x y : configuration k) : descend side x=Some y ->
  @descend side j (map_focus s x)=Some (map_focus s y).
Proof.
  destruct x as [n z t];destruct t;cbn [descend];intro E;try discriminate;
    destruct side;injection E as <-;cbn [map_focus map_zipper];
    destruct (map_zipper z j s);reflexivity.
Qed.
Theorem descend_embed k j (z : zipper k j) side x y : descend side x=Some y ->
  descend side (embed_focus z x)=Some (embed_focus z y).
Proof.
  destruct x as [n q t];destruct t;cbn [descend];intro E;try discriminate;
    destruct side;injection E as <-;reflexivity.
Qed.

Lemma expand_local n k (z : zipper n k) t w p y : fst (expand w (Focus z t))=Some (p,y) ->
  exists v,witness_target t w=Some v /\ y=Focus z v.
Proof.
  unfold expand;destruct (WeakHeadStepExecution.run t w) as [[q|] c] eqn:E;cbn [fst];[|discriminate].
  rewrite step_endpoints_value;cbn [snd];intro F;injection F as <- <-.
  exists (step_target q);split;[|reflexivity].
  rewrite <-(WeakHeadStepExecution.run_target w _ t),E;reflexivity.
Qed.
Theorem expand_map k j s w (x y : configuration k) p : fst (expand w x)=Some (p,y) ->
  exists q,fst (@expand j w (map_focus s x))=Some (q,map_focus s y).
Proof.
  destruct x as [n z t];intro E;destruct (expand_local _ _ _ _ _ _ _ E) as [v [EV ->]].
  cbn [map_focus];destruct (map_zipper z j s) as [m q r];cbn [mapped_focus].
  apply expand_available,witness_target_replace,EV.
Qed.
Theorem expand_embed k j (z : zipper k j) w x y p : fst (expand w x)=Some (p,y) ->
  exists q,fst (expand w (embed_focus z x))=Some (q,embed_focus z y).
Proof.
  destruct x as [n q t];intro E;destruct (expand_local _ _ _ _ _ _ _ E) as [v [EV ->]].
  apply expand_available,EV.
Qed.

Theorem execute_simulation k j (f : configuration k->configuration j)
  (D : forall side x y,descend side x=Some y->descend side (f x)=Some (f y))
  (W : forall w x y p,fst (expand w x)=Some (p,y)->exists q,fst (expand w (f x))=Some (q,f y)) :
  forall actions x y ps,fst (execute actions x)=Some (y,ps) ->
  exists qs,fst (execute actions (f x))=Some (f y,qs).
Proof.
  induction actions as [|a actions IH];intros x y ps E;cbn [execute fst] in E|-*.
  - injection E as <- <-;exists Datatypes.nil;reflexivity.
  - destruct a as [side|w].
    + destruct (descend side x) as [v|] eqn:EV;cbn [fst] in E;[|discriminate].
      rewrite (D _ _ _ EV);cbn [fst];apply IH with (ps:=ps);exact E.
    + destruct (expand w x) as [[[p v]|] c] eqn:EV;cbn [fst] in E;[|discriminate].
      destruct (fst (execute actions v)) as [[z rs]|] eqn:ER;cbn [option_map] in E;[|discriminate].
      injection E as <- <-.
      destruct (W _ _ _ _ ltac:(rewrite EV;reflexivity)) as [q EQ].
      destruct (IH _ _ _ ER) as [qs ES];rewrite EQ;cbn [fst];rewrite ES.
      exists (Datatypes.cons q qs);reflexivity.
Qed.
Corollary execute_map actions k j s (x y : configuration k) ps :
  fst (execute actions x)=Some (y,ps) ->
  exists qs,fst (@execute j actions (map_focus s x))=Some (map_focus s y,qs).
Proof. apply execute_simulation;[apply descend_map|apply expand_map]. Qed.
Corollary execute_embed actions k j (z : zipper k j) x y ps :
  fst (execute actions x)=Some (y,ps) ->
  exists qs,fst (execute actions (embed_focus z x))=Some (embed_focus z y,qs).
Proof. apply execute_simulation;[apply descend_embed|apply expand_embed]. Qed.

Theorem beta_traversal actions n j (outer : zipper n j) Ann body u da du y ps :
  fst (execute actions (Focus Top body))=Some (y,ps) ->
  exists qs,fst (execute (Datatypes.cons (Expand (WBeta da du)) actions)
    (Focus outer (app (lam Ann body) u)))=
    Some (embed_focus outer (map_focus (@push nat 0 n u) y),qs).
Proof.
  intro E;destruct (execute_map actions _ n (@push nat 0 n u) _ _ _ E) as [qs EQ].
  destruct (execute_embed actions _ _ outer _ _ _ EQ) as [rs ER].
  cbn [map_focus map_zipper mapped_focus embed_focus compose] in ER.
  cbn [execute expand WeakHeadStepExecution.run fst];rewrite step_endpoints_value;cbn [fst snd step_target].
  change (exists qs,option_map (fun z=>let '(v,rs):=z in
    (v,Datatypes.cons (lift_step outer (Contract Ann body u)) rs))
    (fst (execute actions (Focus outer (replace (@push nat 0 n u) body))))=
    Some (embed_focus outer (map_focus (@push nat 0 n u) y),qs)).
  exists (Datatypes.cons (lift_step outer (Contract Ann body u)) rs).
  exact (f_equal (fun o=>option_map (fun z=>let '(v,rs):=z in
    (v,Datatypes.cons (lift_step outer (Contract Ann body u)) rs)) o) ER).
Qed.

End ScopedQueryNaturality.
Print Assumptions ScopedQueryNaturality.execute_simulation.
Print Assumptions ScopedQueryNaturality.execute_map.
Print Assumptions ScopedQueryNaturality.execute_embed.
Print Assumptions ScopedQueryNaturality.beta_traversal.
