(** A rank-correct NEGATIVE bridge from checker-table acceptance to a
    separately supplied Horn refuter.  The refuter is an ordinary argument,
    never a field of source generation or of the independent Horn proof.
    Both checker modes and rejected/malformed inputs are retained.  No native
    canonicity or global Bottom-rejection theorem constructs any branch. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting Congruence DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural
  DirectRCheck DirectREval.
From PTSrk.Combinatory Require Import ChurchFinite FiniteHornChurch FiniteGeneratedCodes
  IndexedHornEncoding IndexedHornTransport FiniteTypeDispatch.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateSerialization
  FiniteCodeFragments CheckerHornGraph FiniteCheckerInterpretation CheckerHornGeneration
  FiniteRawDecoding.
Import ListNotations.

Module CheckerNegativeBridge.
Import CommonCodes DirectRKernel.Core Structural.
Module C := CheckerHornGraph.CheckerHornGraph.
Module J := FiniteCheckerInterpretation.FiniteCheckerInterpretation.
Module N := CheckerHornGeneration.CheckerHornGeneration.
Module B := FiniteCodeFragments.
Module F := FiniteGeneratedCodes.FiniteGeneratedCodes.
Module I := IndexedHornEncoding.IndexedHornEncoding.
Module T := IndexedHornTransport.IndexedHornTransport.
Module CF := ChurchFinite.ChurchFinite.
Module FC := FiniteHornChurch.FiniteHornChurch.
Module D := FiniteTypeDispatch.FiniteTypeDispatch.
Module R := FiniteRawDecoding.FiniteRawDecoding.
Local Notation Typed := (@typ nat RankSorts _).

Lemma arrow_formation {n} (G : Ctx nat n) A B a b :
  Typed G A (𝓤 a) -> Typed G B (𝓤 b) ->
  Typed G (Arrow A B) (𝓤 (Nat.max (S a) b)).
Proof. intros HA HB; apply tPi; [exact HA|exact (weakening RankSorts _ _ A HB)]. Qed.
Lemma bottom_in_context {n} (G : Ctx nat n) : Typed G (lift_closed Bottom) (𝓤 1).
Proof. exact (J.M.truth_type_sorted G false). Qed.

Definition true_root b (bottom : bool) i :=
  if bottom then C.BottomQuery (N.source b i) true else C.RawQuery (N.source b i) true.
Definition true_map {n} b bottom : Term nat n :=
  T.code_map (fun i => J.index b (true_root b bottom i)).
Definition table {n} b bottom : Term nat n := FC.compile_predicate 0 (N.count b) (N.answer b bottom).
Definition bot {n} : Term nat n := lift_closed Bottom.
Definition holds {n} (v : Term nat n) : Term nat n :=
  app (app (app v (𝓤 1)) (lift_closed Top)) bot.
Definition accepted {n} b bottom (q : Term nat n) := holds (app (table b bottom) q).
Definition horn {n} b bottom (q : Term nat n) := J.proof_type b (app (true_map b bottom) q).
Definition generated {n} b (q : Term nat n) := F.generated (N.count b) 2 q.
Definition refuter_at {n} b bottom (q : Term nat n) :=
  Arrow (generated b q) (Arrow (horn b bottom q) bot).
Definition refuter_type {n} b bottom : Term nat n :=
  Π (N.source_type b) (refuter_at b bottom (var fzero)).
Definition negative {n} b bottom (q : Term nat n) := Arrow (accepted b bottom q) bot.
Definition motive {n} b bottom : Term nat n := lam (N.source_type b) (negative b bottom (var fzero)).

Lemma true_map_replace b bottom m n (sigma : Fin m -> Term nat n) :
  replace sigma (@true_map m b bottom) = @true_map n b bottom.
Proof. apply T.code_map_replace. Qed.
Lemma table_replace b bottom m n (sigma : Fin m -> Term nat n) :
  replace sigma (@table m b bottom) = @table n b bottom.
Proof. apply CF.map_replace. Qed.
Lemma holds_replace m n (sigma : Fin m -> Term nat n) v :
  replace sigma (holds v) = holds (replace sigma v).
Proof. unfold holds,bot; cbn [replace]; now rewrite !replace_lift_closed. Qed.
Lemma accepted_replace b bottom m n (sigma : Fin m -> Term nat n) q :
  replace sigma (accepted b bottom q) = accepted b bottom (replace sigma q).
Proof. unfold accepted; rewrite holds_replace; cbn [replace]; now rewrite table_replace. Qed.
Lemma horn_replace b bottom m n (sigma : Fin m -> Term nat n) q :
  replace sigma (horn b bottom q) = horn b bottom (replace sigma q).
Proof. unfold horn,J.proof_type; rewrite I.proof_type_replace; cbn [replace]; now rewrite true_map_replace. Qed.
Lemma negative_replace b bottom m n (sigma : Fin m -> Term nat n) q :
  replace sigma (negative b bottom q) = negative b bottom (replace sigma q).
Proof. unfold negative,bot; now rewrite replace_arrow,accepted_replace,replace_lift_closed. Qed.
Lemma refuter_at_replace b bottom m n (sigma : Fin m -> Term nat n) q :
  replace sigma (refuter_at b bottom q) = refuter_at b bottom (replace sigma q).
Proof. unfold refuter_at,generated,bot; now rewrite !replace_arrow,F.generated_replace,horn_replace,replace_lift_closed. Qed.
Lemma refuter_type_replace b bottom m n (sigma : Fin m -> Term nat n) :
  replace sigma (@refuter_type m b bottom) = @refuter_type n b bottom.
Proof. unfold refuter_type,N.source_type; cbn [replace]; now rewrite I.code_type_replace,refuter_at_replace. Qed.
Lemma motive_replace b bottom m n (sigma : Fin m -> Term nat n) :
  replace sigma (@motive m b bottom) = @motive n b bottom.
Proof. unfold motive,N.source_type; cbn [replace]; now rewrite I.code_type_replace,negative_replace. Qed.

Theorem table_application {n} (G : Ctx nat n) b bottom q :
  Typed G q (N.source_type b) -> Typed G (app (table b bottom) q) (CF.choice_type 0 2).
Proof. apply T.code_map_typed. Qed.
Theorem true_map_application {n} (G : Ctx nat n) b bottom q :
  Typed G q (N.source_type b) -> Typed G (app (true_map b bottom) q) (J.code_type b).
Proof. apply T.code_map_typed. Qed.
Theorem true_map_beta {n} b bottom i : reduces_to nat n
  (app (true_map b bottom) (CF.selector 0 (N.count b) i)) (J.query_code b (true_root b bottom i)).
Proof. apply CF.map_selector_beta. Qed.
Theorem table_beta {n} b bottom i : reduces_to nat n
  (app (table b bottom) (CF.selector 0 (N.count b) i)) (FC.boolean 0 (N.answer b bottom i)).
Proof. apply FC.compile_predicate_beta. Qed.
Lemma top_sorted : Typed ε Top (𝓤 1).
Proof. exact (J.M.truth_type_sorted ε true). Qed.
Theorem holds_sorted {n} (G : Ctx nat n) v :
  Typed G v (CF.choice_type 0 2) -> Typed G (holds v) (𝓤 1).
Proof.
  intro H; unfold holds,bot.
  apply (CF.dispatch_typed G 0 2 v (𝓤 1)
    (fin_match (lift_closed Top) (fin_match (lift_closed Bottom) (fun i : Fin 0 => match i with end)))).
  - exact H.
  - apply tU.
  - intro i; dependent elimination i as [fzero|fsucc i].
    + exact (lift_closed_typed G _ _ top_sorted).
    + dependent elimination i as [fzero|fsucc i]; [apply bottom_in_context|dependent elimination i].
Qed.
Theorem generated_sorted {n} (G : Ctx nat n) b q :
  Typed G q (N.source_type b) -> Typed G (generated b q) (𝓤 3).
Proof. rewrite <- (proj1 (proj2 (F.low_ranks (N.count b)))); apply F.generated_sorted. Qed.
Theorem horn_sorted {n} (G : Ctx nat n) b bottom q :
  Typed G q (N.source_type b) -> Typed G (horn b bottom q) (𝓤 3).
Proof. intro H; apply J.proof_type_sorted,true_map_application,H. Qed.
Theorem negative_sorted {n} (G : Ctx nat n) b bottom q :
  Typed G q (N.source_type b) -> Typed G (negative b bottom q) (𝓤 2).
Proof. intro H; apply (arrow_formation G _ _ 1 1);
  [apply holds_sorted,table_application,H|apply bottom_in_context]. Qed.
Theorem refuter_at_sorted {n} (G : Ctx nat n) b bottom q :
  Typed G q (N.source_type b) -> Typed G (refuter_at b bottom q) (𝓤 4).
Proof. intro H; apply (arrow_formation G _ _ 3 4); [apply generated_sorted,H|].
  apply (arrow_formation G _ _ 3 1); [apply horn_sorted,H|apply bottom_in_context]. Qed.
Theorem refuter_type_sorted {n} (G : Ctx nat n) b bottom :
  Typed G (refuter_type b bottom) (𝓤 4).
Proof. unfold refuter_type; eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=4).
  - apply N.source_type_sorted.
  - apply refuter_at_sorted; unfold N.source_type.
    rewrite <- (@I.code_type_rename (N.count b) n (S n) fsucc).
    change (Typed (G & N.source_type b) (var fzero) ((G & N.source_type b) !! fzero)); constructor.
  - reflexivity.
Qed.
Theorem motive_typed {n} (G : Ctx nat n) b bottom :
  Typed G (motive b bottom) (F.predicate_type (N.count b) 2).
Proof. unfold motive,F.predicate_type,D.table_type; eapply typ_λ; [apply N.source_type_sorted|].
  apply negative_sorted; unfold N.source_type.
  rewrite <- (@I.code_type_rename (N.count b) n (S n) fsucc).
  change (Typed (G & N.source_type b) (var fzero) ((G & N.source_type b) !! fzero)); constructor.
Qed.
Theorem motive_beta {n} b bottom (q : Term nat n) :
  reduces_to nat n (app (motive b bottom) q) (negative b bottom q).
Proof. unfold motive; eapply rtc_step; [apply step_beta|].
  unfold subst; rewrite negative_replace; reflexivity. Qed.
Lemma holds_equiv {n} (x y : Term nat n) : x =ᵝ y -> holds x =ᵝ holds y.
Proof. intro H; unfold holds; apply beta_app; [apply beta_app; [apply beta_app; [exact H|]|]|]; reflexivity. Qed.
Lemma false_holds {n} : @holds n (FC.boolean 0 false) =ᵝ bot.
Proof. apply (RkEval.convert_equal_sound 64); vm_compute; reflexivity. Qed.

Theorem refuter_application {n} (G : Ctx nat n) b bottom k q e h :
  Typed G k (refuter_type b bottom) -> Typed G q (N.source_type b) ->
  Typed G e (generated b q) -> Typed G h (horn b bottom q) ->
  Typed G (app (app (app k q) e) h) bot.
Proof.
  intros HK HQ HE HH; apply arrow_application with (A:=horn b bottom q); [|exact HH].
  apply arrow_application with (A:=generated b q); [|exact HE].
  eapply application_as; [exact HK|exact HQ|].
  unfold subst; rewrite refuter_at_replace; reflexivity.
Qed.
Theorem canonical_horn {n} (G : Ctx nat n) b bottom i : N.answer b bottom i = true ->
  Typed G (N.branch b bottom i) (horn b bottom (CF.selector 0 (N.count b) i)).
Proof.
  intro HA; eapply typ_conv.
  - pose proof (N.branch_typed G b bottom i) as H.
    assert (N.root b bottom i = true_root b bottom i) as E by (unfold N.root,true_root; now rewrite HA).
    rewrite E in H; exact H.
  - apply horn_sorted,CF.selector_typed.
  - symmetry; apply D.reduction_equiv,N.proof_query_reduces,true_map_beta.
Qed.

Definition point {n} b i : Term nat n := lift_closed (@F.point 0 (N.count b) 2 i).
Theorem point_typed {n} (G : Ctx nat n) b i :
  Typed G (point b i) (generated b (CF.selector 0 (N.count b) i)).
Proof.
  pose proof (lift_closed_typed G _ _ (F.point_typed ε (N.count b) 2 i)) as H.
  unfold lift_closed in H; rewrite F.generated_rename,CF.selector_rename in H; exact H.
Qed.
Definition canonical_call {n} b bottom (k : Term nat n) i :=
  app (app (app k (CF.selector 0 (N.count b) i)) (point b i)) (N.branch b bottom i).
Definition branch {n} b bottom (k : Term nat n) i :=
  if N.answer b bottom i then
    lam (holds (FC.boolean 0 true)) (shift (canonical_call b bottom k i))
  else lam bot (var fzero).
Theorem branch_typed {n} (G : Ctx nat n) b bottom k i :
  Typed G k (refuter_type b bottom) ->
  Typed G (branch b bottom k i) (app (motive b bottom) (CF.selector 0 (N.count b) i)).
Proof.
  intro HK; eapply typ_conv with (T:=negative b bottom (CF.selector 0 (N.count b) i)).
  - unfold branch; destruct (N.answer b bottom i) eqn:HA.
    + eapply typ_conv with (T:=Arrow (holds (FC.boolean 0 true)) bot).
      * eapply tLam; [apply holds_sorted,CF.selector_typed|].
        apply weakening; unfold canonical_call; apply (refuter_application G b bottom);
          auto using CF.selector_typed,point_typed,canonical_horn.
      * apply negative_sorted,CF.selector_typed.
      * unfold negative,Arrow; apply beta_pi; [|reflexivity].
        symmetry; apply holds_equiv,D.reduction_equiv; rewrite <- HA; apply table_beta.
    + eapply typ_conv with (T:=Arrow bot bot).
      * eapply tLam; [apply bottom_in_context|].
        change (Typed (G & bot) (var fzero) ((G & bot) !! fzero)); constructor.
      * apply negative_sorted,CF.selector_typed.
      * unfold negative,Arrow; apply beta_pi; [|reflexivity].
        symmetry; transitivity (@holds n (FC.boolean 0 false)); [|apply false_holds].
        apply holds_equiv,D.reduction_equiv; rewrite <- HA; apply table_beta.
  - eapply F.predicate_application; [apply motive_typed|apply CF.selector_typed].
  - symmetry; apply D.reduction_equiv,motive_beta.
Qed.

Definition consumer {n} b bottom (k : Term nat n) :=
  F.uniform_eliminator (N.count b) 2 (motive b bottom) (branch b bottom k).
Definition consumer_type {n} b bottom : Term nat n :=
  F.uniform_type (N.count b) 2 (motive b bottom).
Theorem consumer_typed {n} (G : Ctx nat n) b bottom k :
  Typed G k (refuter_type b bottom) -> Typed G (consumer b bottom k) (consumer_type b bottom).
Proof. intro H; apply F.uniform_eliminator_typed; [apply motive_typed|intro i; apply branch_typed,H]. Qed.
Theorem consumer_type_sorted {n} (G : Ctx nat n) b bottom :
  Typed G (consumer_type b bottom) (𝓤 4).
Proof. rewrite <- (proj2 (proj2 (proj2 (F.low_ranks (N.count b))))).
  apply F.uniform_type_sorted,motive_typed. Qed.
Definition bridge {n} b bottom : Term nat n := lam (refuter_type b bottom) (consumer b bottom (var fzero)).
Definition bridge_type {n} b bottom : Term nat n := Π (refuter_type b bottom) (consumer_type b bottom).
Theorem bridge_typed {n} (G : Ctx nat n) b bottom : Typed G (bridge b bottom) (bridge_type b bottom).
Proof. unfold bridge,bridge_type; eapply tLam; [apply refuter_type_sorted|].
  apply consumer_typed; rewrite <- (@refuter_type_replace b bottom n (S n) (fun i => var (fsucc i))).
  rewrite <- rename_as_replace.
  change (Typed (G & refuter_type b bottom) (var fzero) ((G & refuter_type b bottom) !! fzero)); constructor.
Qed.
Theorem bridge_type_sorted {n} (G : Ctx nat n) b bottom : Typed G (bridge_type b bottom) (𝓤 5).
Proof. unfold bridge_type; exact (tPi (refuter_type_sorted G b bottom)
  (consumer_type_sorted (G & refuter_type b bottom) b bottom)). Qed.
Theorem arbitrary_acceptance_refuted {n} (G : Ctx nat n) b bottom k q e a :
  Typed G k (refuter_type b bottom) -> Typed G q (N.source_type b) ->
  Typed G e (generated b q) -> Typed G a (accepted b bottom q) ->
  Typed G (app (app (app (consumer b bottom k) q) e) a) bot.
Proof.
  intros HK HQ HE HA; eapply arrow_application; [|exact HA].
  eapply typ_conv.
  - apply F.arbitrary_generated_sound; [apply motive_typed|intro i; apply branch_typed,HK|exact HQ|exact HE].
  - apply negative_sorted,HQ.
  - apply D.reduction_equiv,motive_beta.
Qed.

(** The literal negative type, removing the eliminator's motive redexes. *)
Definition exact_consumer_type {n} b bottom : Term nat n :=
  Π (N.source_type b) (Arrow (generated b (var fzero)) (negative b bottom (var fzero))).
Definition exact_bridge_type {n} b bottom : Term nat n :=
  Arrow (refuter_type b bottom) (exact_consumer_type b bottom).
Lemma negative_rename b bottom m n (rho : Fin m -> Fin n) q :
  rename rho (negative b bottom q) = negative b bottom (rename rho q).
Proof. rewrite !rename_as_replace,negative_replace; reflexivity. Qed.
Lemma motive_rename b bottom m n (rho : Fin m -> Fin n) :
  rename rho (@motive m b bottom) = @motive n b bottom.
Proof. rewrite rename_as_replace,motive_replace; reflexivity. Qed.
Theorem consumer_type_beta {n} b bottom :
  reduces_to nat n (consumer_type b bottom) (exact_consumer_type b bottom).
Proof.
  unfold consumer_type,F.uniform_type,F.elimination_at_type,exact_consumer_type,Arrow.
  apply (@Π_cong_r nat (reduces_to nat) _),(@Π_cong_r nat (reduces_to nat) _).
  unfold shift; rewrite !motive_rename,negative_rename; apply motive_beta.
Qed.
Theorem exact_consumer_type_sorted {n} (G : Ctx nat n) b bottom :
  Typed G (exact_consumer_type b bottom) (𝓤 4).
Proof.
  unfold exact_consumer_type; eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=4).
  - apply N.source_type_sorted.
  - apply (arrow_formation _ _ _ 3 2); [apply generated_sorted|apply negative_sorted];
      unfold N.source_type; rewrite <- (@I.code_type_rename (N.count b) n (S n) fsucc);
      change (Typed (G & N.source_type b) (var fzero) ((G & N.source_type b) !! fzero)); constructor.
  - reflexivity.
Qed.
Theorem exact_consumer_typed {n} (G : Ctx nat n) b bottom k :
  Typed G k (refuter_type b bottom) -> Typed G (consumer b bottom k) (exact_consumer_type b bottom).
Proof. intro H; eapply typ_conv; [apply consumer_typed,H|apply exact_consumer_type_sorted|
  apply D.reduction_equiv,consumer_type_beta]. Qed.
Lemma exact_consumer_type_replace b bottom m n (sigma : Fin m -> Term nat n) :
  replace sigma (@exact_consumer_type m b bottom) = @exact_consumer_type n b bottom.
Proof. unfold exact_consumer_type,N.source_type,generated; cbn [replace].
  now rewrite I.code_type_replace,replace_arrow,F.generated_replace,negative_replace. Qed.
Theorem exact_bridge_type_sorted {n} (G : Ctx nat n) b bottom :
  Typed G (exact_bridge_type b bottom) (𝓤 5).
Proof. apply (arrow_formation G _ _ 4 4); [apply refuter_type_sorted|apply exact_consumer_type_sorted]. Qed.
Theorem exact_bridge_typed {n} (G : Ctx nat n) b bottom :
  Typed G (bridge b bottom) (exact_bridge_type b bottom).
Proof.
  unfold bridge,exact_bridge_type,Arrow; eapply typ_λ; [apply refuter_type_sorted|].
  unfold shift; rewrite rename_as_replace,exact_consumer_type_replace.
  apply exact_consumer_typed; rewrite <- (@refuter_type_replace b bottom n (S n) (fun i=>var(fsucc i))).
  rewrite <- rename_as_replace.
  change (Typed (G & refuter_type b bottom) (var fzero) ((G & refuter_type b bottom) !! fzero)); constructor.
Qed.

Lemma canonical_call_replace b bottom i m n (sigma : Fin m -> Term nat n) k :
  replace sigma (canonical_call b bottom k i) = canonical_call b bottom (replace sigma k) i.
Proof. unfold canonical_call,point; cbn [replace].
  now rewrite CF.selector_replace,replace_lift_closed,N.branch_replace. Qed.
Lemma branch_replace b bottom i m n (sigma : Fin m -> Term nat n) k :
  replace sigma (branch b bottom k i) = branch b bottom (replace sigma k) i.
Proof.
  unfold branch; destruct (N.answer b bottom i); cbn [replace].
  - rewrite holds_replace; unfold FC.boolean; rewrite CF.selector_replace,CF.replace_shift,canonical_call_replace; reflexivity.
  - unfold bot; now rewrite replace_lift_closed.
Qed.
Lemma consumer_replace b bottom m n (sigma : Fin m -> Term nat n) k :
  replace sigma (consumer b bottom k) = consumer b bottom (replace sigma k).
Proof.
  unfold consumer,F.uniform_eliminator,F.eliminator_at; cbn [replace].
  rewrite I.code_type_replace,F.generated_replace,N.eliminate_replace; cbn [replace transpose fin_match].
  rewrite !CF.replace_shift,motive_replace.
  unfold F.eliminate; apply f_equal; apply f_equal.
  apply R.supply_ext; intro i; now rewrite !CF.replace_shift,branch_replace.
Qed.
Theorem bridge_beta {n} b bottom (k : Term nat n) :
  reduces_to nat n (app (bridge b bottom) k) (consumer b bottom k).
Proof. unfold bridge; eapply rtc_step; [apply step_beta|].
  unfold subst; rewrite consumer_replace; reflexivity. Qed.
Theorem consumer_beta {n} b bottom (k q e : Term nat n) :
  reduces_to nat n (app (app (consumer b bottom k) q) e)
    (F.eliminate (N.count b) 2 (motive b bottom) (branch b bottom k) q e).
Proof.
  unfold consumer,F.uniform_eliminator,F.eliminator_at.
  eapply rtc_trans; [apply (@app_cong_l nat (reduces_to nat) _),rtc_in,step_beta|].
  unfold subst; cbn [replace]; rewrite F.generated_replace,N.eliminate_replace.
  cbn [replace transpose fin_match].
  eapply rtc_step; [apply step_beta|].
  unfold subst; rewrite N.eliminate_replace; cbn [replace fin_match].
  unfold shift; rewrite !replace_rename,!motive_replace.
  unfold F.eliminate; erewrite R.supply_ext; [reflexivity|].
  intro i; rewrite !replace_rename,!branch_replace.
  rewrite replace_replace; cbn [transpose fin_match replace rename eq_rect shift].
  rewrite replace_var; reflexivity.
Qed.
Theorem canonical_consumer_beta {n} b bottom (k : Term nat n) i :
  reduces_to nat n
    (app (app (consumer b bottom k) (CF.selector 0 (N.count b) i)) (F.point (N.count b) 2 i))
    (branch b bottom k i).
Proof. eapply rtc_trans; [apply consumer_beta|apply R.generated_point_beta]. Qed.
Theorem canonical_true_branch_beta {n} b bottom (k a : Term nat n) i :
  N.answer b bottom i = true -> reduces_to nat n (app (branch b bottom k i) a)
    (canonical_call b bottom k i).
Proof. intro H; unfold branch; rewrite H; eapply rtc_step; [apply step_beta|].
  now rewrite substitute_shift. Qed.
Theorem canonical_false_branch_beta {n} b bottom (k a : Term nat n) i :
  N.answer b bottom i = false -> reduces_to nat n (app (branch b bottom k i) a) a.
Proof. intro H; unfold branch; rewrite H; apply rtc_in,step_beta. Qed.
Theorem canonical_bridge_beta {n} b bottom (k a : Term nat n) i :
  reduces_to nat n
    (app (app (app (app (bridge b bottom) k) (CF.selector 0 (N.count b) i))
      (F.point (N.count b) 2 i)) a)
    (if N.answer b bottom i then canonical_call b bottom k i else a).
Proof.
  eapply rtc_trans.
  - apply (@app_cong_l nat (reduces_to nat) _),(@app_cong_l nat (reduces_to nat) _),
      (@app_cong_l nat (reduces_to nat) _),bridge_beta.
  - eapply rtc_trans; [apply (@app_cong_l nat (reduces_to nat) _),canonical_consumer_beta|].
    destruct (N.answer b bottom i) eqn:H;
      [apply canonical_true_branch_beta|apply canonical_false_branch_beta]; exact H.
Qed.
Theorem bridge_application {n} (G : Ctx nat n) b bottom k q e a :
  Typed G k (refuter_type b bottom) -> Typed G q (N.source_type b) ->
  Typed G e (generated b q) -> Typed G a (accepted b bottom q) ->
  Typed G (app (app (app (app (bridge b bottom) k) q) e) a) bot.
Proof.
  intros HK HQ HE HA; apply arrow_application with (A:=accepted b bottom q); [|exact HA].
  apply arrow_application with (A:=generated b q); [|exact HE].
  eapply application_as; [|exact HQ|].
  - eapply arrow_application; [apply exact_bridge_typed|exact HK].
  - unfold subst; rewrite replace_arrow; unfold generated.
    rewrite F.generated_replace,negative_replace; reflexivity.
Qed.
Theorem all_raw_sources_covered b q : code_size q <= b -> exists i,
  B.fragment_index b q = Some i /\ N.source b i = q /\
  Typed ε (CF.selector 0 (N.count b) i) (N.source_type b) /\
  Typed ε (point b i) (generated b (CF.selector 0 (N.count b) i)).
Proof.
  intro H; destruct (B.fragment_index_complete b q H) as [i HI].
  exists i; split; [exact HI|]; split; [now apply N.source_roundtrip|].
  split; [apply CF.selector_typed|apply point_typed].
Qed.

End CheckerNegativeBridge.
