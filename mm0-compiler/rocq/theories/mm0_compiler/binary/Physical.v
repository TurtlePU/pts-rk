From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk.MM0Compiler.Binary Require Import Raw Unification Arena.
From PTSrk.MM0Compiler.Binary Require Tables RawRules Symbols.
Import ListNotations.
Local Open Scope bool_scope.

Lemma aligned_at {A B} (R:A->B->Prop) xs ys : Forall2 R xs ys ->
  forall i x, nth_error xs i=Some x -> exists y, nth_error ys i=Some y /\ R x y.
Proof. induction 1; intros [|i] a E; cbn in E|-*; try discriminate; [injection E as <-; eauto|eauto]. Qed.

Theorem run s w (C:coherent s w) : forall k code st hp hs sp pp ps,
  Forall2 (at_key w) st sp -> Forall2 (at_key w) hp pp -> Forall2 (at_key w) hs ps ->
  Unification.run Raw.equal Tables.shape k code st hp hs=true ->
  verify k code (pool w) sp pp ps=true.
Proof.
  unfold verify; induction k as [|k IH]; intros code st hp hs sp pp ps S P H;
  cbn [Unification.run]; [discriminate|].
  destruct (fetch code) as [[[|i|save id|] rest]|]; try discriminate.
  - destruct S,H; trivial.
  - destruct S as [|a p st sp A S]; [discriminate|].
    destruct (nth_error hp _) as [b|] eqn:E; [|discriminate].
    intros [Eq V]%Bool.andb_true_iff; apply Raw.equal_sound in Eq; subst b.
    destruct (aligned_at _ _ _ P _ _ E) as [q [Q B]]. rewrite Q.
    rewrite (key_unique _ _ _ _ _ C A B),Nat.eqb_refl. eapply IH; eauto.
  - destruct S as [|a p st sp A S]; [discriminate|].
    destruct (physical _ _ C _ _ A) as [tag [xs [pp' [v [-> [N [L M]]]]]]].
    cbn [Tables.shape]; rewrite N; cbn [option_map symbol children].
    intros [T V]%Bool.andb_true_iff. rewrite T. eapply (IH _ (xs++st)); [now apply Forall2_app| |exact H|exact V].
    destruct save; auto. apply Forall2_app; auto.
  - destruct S,H; try discriminate. eapply IH; eauto; constructor; auto.
Qed.

Lemma instantiated_params env : map (instantiate env) (Tables.params (length env))=env.
Proof. unfold Tables.params; rewrite map_map. apply nth_error_ext.
  intro i. rewrite nth_error_map. destruct (Nat.lt_ge_cases i (length env)) as [L|L].
  - rewrite nth_error_seq,(proj2 (Nat.ltb_lt _ _) L). cbn [option_map Nat.add instantiate]. destruct (nth_error env i) as [t|] eqn:E.
    + now rewrite (nth_error_nth _ _ _ E).
    + apply nth_error_None in E; lia.
  - assert (E:nth_error (seq 0 (length env)) i=None) by (apply nth_error_None; rewrite length_seq; lia).
    rewrite E. symmetry; now apply nth_error_None.
Qed.

Lemma checked def id env result hs w s ps p qs :
  coherent s w -> Tables.accepts def id (length env) result hs=true ->
  Forall2 (at_key w) env ps -> at_key w (instantiate env result) p ->
  Forall2 (at_key w) (map (instantiate env) hs) qs ->
  Unification.check def id (pool w) ps p qs=true.
Proof. intros C A P K H. destruct (Tables.substitution _ _ _ _ _ A env) as [code [T V]].
  unfold Unification.check; rewrite T, (Forall2_length P),Nat.eqb_refl; cbn [andb].
  rewrite instantiated_params, map_rev in V. eapply (run s w C _ _ [instantiate env result] env (rev (map (instantiate env) hs))); [constructor; auto|exact P| |exact V].
  clear -H. induction H; cbn; auto. apply Forall2_app; auto.
Qed.

Lemma combine_lookup (a:list nat) (b:list rule) n x y : nth_error a n=Some x ->
  nth_error b n=Some y -> nth_error (combine a b) n=Some(x,y).
Proof. revert a b; induction n; intros [|k ks] [|v vs] F G; try discriminate;
  cbn in F,G|-*; [congruence|eauto]. Qed.
Lemma each_rule i r : nth_error RawRules.rules i = Some r -> Tables.check_rule i r=true.
Proof. intros E. destruct Tables.literal_tables as [A [L _]].
  eapply (proj1 (forallb_forall _ _) A (i,r)). apply nth_error_In with (n:=i).
  assert (B:i < 55) by (rewrite <- L; apply nth_error_Some; congruence).
  assert (K:nth_error (seq 0 55) i=Some i) by (rewrite nth_error_seq,(proj2 (Nat.ltb_lt _ _) B); reflexivity).
  exact (combine_lookup _ _ _ _ _ K E).
Qed.
Lemma each_definition id t : RawRules.definition id=Some t ->
  Tables.accepts true (N.to_nat id) (length (Symbols.inputs id)) t []=true.
Proof.
  intro E. assert (B:N.to_nat id < 36).
  { unfold RawRules.definition in E; destruct id as [|p]; [discriminate|].
    repeat match type of E with context [match ?p with xI _ => _ | _ => _ end] => destruct p end;
    try discriminate; cbn; lia. }
  destruct Tables.literal_tables as [_ [_ A]]. assert (I:In (N.to_nat id) (seq 0 36)) by (apply in_seq; lia).
  pose proof (proj1 (forallb_forall _ _) A _ I) as T.
  unfold Tables.check_definition in T; now rewrite N2Nat.id,E in T.
Qed.
Print Assumptions checked.
