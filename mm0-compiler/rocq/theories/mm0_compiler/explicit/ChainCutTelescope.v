From Stdlib Require Import List Lia.
From PTSrk Require Import Syntax Context Typing Ranks.
From PTSrk.ExplicitPTS Require Import TheoremFile.
From PTSrk.MM0Compiler.Explicit Require Import Sharing ChainCuts.
From PTSrk.MM0Compiler.Explicit Require Ground Chain ChainInterface.

(** Open the original carrier/Pr/atoms/axioms telescope. Use the erased,
    checked selector at each binder; its argument is this model's realizer. *)
Fixpoint rules {d} (rest : list (Fin d)) {n} (v : Fin d -> Fin n) (p : Fin n)
  (a : Fin d) (z : Term nat n) (qs : list (Term nat 0)) : Term nat n :=
  match rest with nil => z | b::tl =>
    let T := arr (var p $ var (v a)) (var p $ var (v b)) in
    lam T (rules tl (fun x => fsucc (v x)) (fsucc p) b
      (qhead qs $ shift T $ var fzero $ shift z) (List.tl qs)) end.
Fixpoint atoms k {n} (w p a : Fin n) (latest : list (Fin n)) (s : Term nat 0) qs : Term nat n :=
  match k with 0 => let A := var p $ var a in
    lam A (rules (rev latest) fsucc (fsucc p) a (Ground.lift_closed s $ shift A $ var fzero) qs)
  | S j => lam (var w) (atoms j (fsucc w) (fsucc p) (fsucc a)
                            (fzero :: map fsucc latest) s qs) end.
Definition original k s qs : Term nat 0 :=
  lam (𝓤 0) (lam (arr (var fzero) (𝓤 0)) (lam (var (fsucc fzero))
    (atoms k (fsucc (fsucc fzero)) (fsucc fzero) fzero nil s qs))).

Lemma rules_typed {d} (rest : list (Fin d)) {n} (v : Fin d -> Fin n) p a z qs (G : Ctx nat n) :
  (forall j, In j (a::rest) -> G ⊢ var p $ var (v j) ⇐ 𝓤 0) ->
  G ⊢ z ⇐ var p $ var (v a) -> Forall (closed (claim 1 one)) qs -> length qs=length rest ->
  G ⊢ rules rest v p a z qs ⇐ ChainInterface.rule_telescope rest v p a.
Proof.
  revert n v p a z qs G. induction rest as [|b rest IH]; intros n v p a z qs G V Z Q L; [exact Z|].
  destruct qs as [|q qs]; [discriminate|]. inversion Q as [|? ? C H]; subst.
  set (A:=var p $ var (v a) : Term nat n). set (B:=var p $ var (v b) : Term nat n).
  assert (T : G ⊢ arr A B ⇐ 𝓤 1) by (apply arrow_type; apply V; cbn; auto).
  cbn [rules ChainInterface.rule_telescope qhead hd List.tl]; fold A B.
  apply typ_λ with (ℓ:=1); [exact T|]. apply IH.
  - intros j J; exact (weakening RankSorts _ _ (arr A B) (V j (or_intror J))).
  - change (G & arr A B ⊢ Ground.lift_closed q $ shift (arr A B) $ var fzero $ shift z ⇐ shift B).
    eapply Chain.call with (A:=shift A); [rewrite <- shift_arr|exact (weakening RankSorts _ _ (arr A B) Z)].
    eapply Chain.call; [eapply (use_claim _ 1 one); [exact C|exact (weakening RankSorts _ _ (arr A B) T)]|].
    exact (@typ_var nat RankSorts _ _ fzero).
  - exact H.
  - now injection L.
Qed.
Lemma atoms_typed k {n} (w p a : Fin n) latest s qs (G : Ctx nat n) :
  G ⊢ var w ⇐ 𝓤 0 -> G ⊢ var p ⇐ arr (var w) (𝓤 0) ->
  (forall x, In x (a::latest) -> G ⊢ var x ⇐ var w) ->
  closed (claim 0 one) s -> Forall (closed (claim 1 one)) qs -> length qs=k+length latest ->
  G ⊢ atoms k w p a latest s qs ⇐ ChainInterface.atom_telescope k w p a latest.
Proof.
  revert n w p a latest G. induction k as [|k IH]; intros n w p a latest G W P V S Q L.
  - cbn [atoms ChainInterface.atom_telescope]. set (A:=var p $ var a : Term nat n).
    assert (T : G ⊢ A ⇐ 𝓤 0) by (eapply Chain.call; [exact P|apply V; now left]).
    apply typ_λ with (ℓ:=0); [exact T|]. apply rules_typed.
    + intros j J. apply (weakening RankSorts (var p $ var j) (𝓤 0) A).
      eapply Chain.call; [exact P|]. apply V. destruct J as [J|J]; [now left|right; now apply in_rev].
    + eapply Chain.call; [eapply (use_claim _ 0 one); [exact S|exact (weakening RankSorts _ _ A T)]|].
      exact (@typ_var nat RankSorts _ _ fzero).
    + exact Q.
    + now rewrite length_rev.
  - cbn [atoms ChainInterface.atom_telescope]. apply typ_λ with (ℓ:=0); [exact W|]. apply IH.
    + exact (weakening RankSorts _ _ (var w) W).
    + exact (weakening RankSorts _ _ (var w) P).
    + intros x [<-|[<-|H]].
      * exact (weakening RankSorts _ _ (var w) (V _ (or_introl eq_refl))).
      * exact (@typ_var nat RankSorts _ _ fzero).
      * apply in_map_iff in H as [y [<- Y]]. exact (weakening RankSorts _ _ (var w) (V _ (or_intror Y))).
    + exact S.
    + exact Q.
    + cbn. rewrite length_map. lia.
Qed.
Lemma parts k ts : Forall2 closed (statements (straight k)) ts -> exists s qs,
  ts=rev qs ++ s::nil /\ closed (claim 0 one) s /\ Forall (closed (claim 1 one)) qs /\ length qs=k.
Proof.
  revert ts. induction k as [|k IH]; intros ts H; inversion H; subst.
  - inversion H4; subst. exists y,nil; cbn; auto.
  - destruct (IH _ H4) as [s [qs [-> [S [Q L]]]]]. exists s,(qs++y::nil).
    rewrite rev_app_distr,length_app; cbn. repeat split; try assumption; [|lia].
    apply Forall_app; split; [exact Q|constructor; auto].
Qed.
Theorem stock_original_model {g} (F : file g) k : checked_file F -> matches F (statements (straight k)) ->
  exists s qs, subjects (length (statements (straight k))) F=Some (rev qs ++ s::nil) /\
  ε ⊢ original k s qs ⇐ ChainInterface.original_model k.
Proof.
  intros K M. destruct (checked_subjects _ _ M K) as [ts [E C]].
  destruct (parts _ _ C) as [s [qs [-> [S [Q L]]]]]. exists s,qs; split; [exact E|].
  unfold original,ChainInterface.original_model. apply typ_λ with (ℓ:=0); [constructor; reflexivity|].
  apply typ_λ with (ℓ:=1).
  - eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0); [exact (@typ_var nat RankSorts _ _ fzero)|constructor; reflexivity|reflexivity].
  - apply typ_λ with (ℓ:=0); [exact (@typ_var nat RankSorts _ _ (fsucc fzero))|]. apply atoms_typed.
    + exact (@typ_var nat RankSorts _ _ (fsucc (fsucc fzero))).
    + exact (@typ_var nat RankSorts _ _ (fsucc fzero)).
    + intros x [<-|[]]. exact (@typ_var nat RankSorts _ _ fzero).
    + exact S.
    + exact Q.
    + cbn; lia.
Qed.
Print Assumptions stock_original_model.
