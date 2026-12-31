From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import Syntax Context.
From PTSrk.ExplicitPTS Require Import Paths Judgment TheoremFile ClosedTarget Projection GlobalNames
  MarkedCursor CompactViews CompactMachine FileCosts.

Definition absolute {n} (i : Fin n) := n - S (number i).
Definition absolute_names {n} (i : Fin n) := symbol (absolute i).
Lemma index_lt {n} (i : Fin n) : number i < n.
Proof. induction i; simpl; lia. Qed.

Fixpoint encode {g n} (c : compact g n) : (Fin n -> tree) -> code :=
  match c with
  | atom _ i => fun f => occurrence (f i) | sort _ r => fun _ => sort_code r
  | pi _ a b => fun f => product_code (encode a f) (encode b (extend_names f))
  | lambda _ a B b => fun f => lambda_code (encode a f) (project B (extend_names f)) (encode b (extend_names f))
  | apply_term _ A B fn a => fun f => application_code (project A f) (project B (extend_names f)) (encode fn f) (encode a f)
  | convert _ t d p => fun f => cast_code (encode t f) (encode d f) (named_path f (fst p)) (named_path f (snd p))
  | use_theorem _ i a => fun f => use_code (absolute i) (encode a f) end.
Fixpoint encode_file {g} (F : file g) := match F with empty_file => empty_lib
  | entry prev c T => next_entry (encode_file prev) (encode c absolute_names) (project T absolute_names) end.

Definition banks_match {n} h (D : table n) (L G : bank) := forall i,
  match binder_name (D i) with
  | local k => k < h /\ declared_at (D i) = k /\ L k = declared_type (D i)
  | rigid j => declared_at (D i) = 0 /\ G j = declared_type (D i) end.
Lemma lookup_exact {n} h (D : table n) L G i : banks_match h D L G ->
  read_occ h L G (names h D i) = Some (displaced (h-declared_at (D i)) (declared_type (D i))).
Proof.
  intro H; specialize (H i); unfold names; destruct (binder_name (D i)) as [k|j]; cbn [read_occ].
  - destruct H as [ltK [-> H]]; destruct (Nat.ltb_spec0 (h-S k) h); [|lia].
    replace (h - S (h-S k)) with k by lia; rewrite H; f_equal; f_equal; lia.
  - destruct H as [-> <-]; rewrite Nat.sub_0_r; auto.
Qed.
Lemma banks_push {n} h (D : table n) L G t : banks_match h D L G ->
  banks_match (S h) (push_local h D t) (store L h t) G.
Proof.
  intros K i; dependent elimination i as [fzero|fsucc i]; cbn [push_local fin_match eq_rect binder_name declared_type declared_at].
  - unfold store; rewrite Nat.eqb_refl; intuition lia.
  - specialize (K i); destruct (binder_name (D i)) as [k|j]; auto; destruct K as [B [E Lk]].
    unfold store; destruct (Nat.eqb_spec k h); intuition lia.
Qed.
Lemma names_push {n} h (D : table n) L G t f : banks_match h D L G -> (forall i, f i = names h D i) ->
  forall i, extend_names f i = names (S h) (push_local h D t) i.
Proof.
  intros K F i; dependent elimination i as [fzero|fsucc i]; cbn [extend_names push_local names fin_match eq_rect binder_name].
  - f_equal; lia.
  - rewrite F; unfold names, push_local; cbn [fin_match eq_rect]; specialize (K i);
      destruct (binder_name (D i)); simpl in *; f_equal; lia.
Qed.
Lemma path_count l r : out (path_compare l r) = fst (check_paths l r).
Proof. unfold path_compare; destruct (check_paths l r); reflexivity. Qed.

Theorem execute_encoded {g n} (c : compact g n) : forall Sg (D : table n) f h L G,
  names_faithful f -> (forall i, f i = names h D i) -> banks_match h D L G ->
  (forall i, names 0 Sg i = absolute_names i /\ G (absolute i) = declared_type (Sg i)) ->
  out (execute (encode c f) h L G) = run c h D Sg.
Proof.
  induction c as [n i|n r|n a IHa b IHb|n a IHa B b IHb|n A B fn IHf a IHa|
    n t IHt d IHd [l r]|n i a IHa]; intros Sg D f h L G F N K SgOK;
    cbn [encode execute run sequence pure out].
  - rewrite N, lookup_exact by auto; reflexivity.
  - reflexivity.
  - rewrite (IHa _ _ _ _ _ _ F N K SgOK).
    rewrite (IHb _ _ _ _ _ _ (extend_faithful _ F) (names_push _ _ _ _ _ _ K N) (banks_push _ _ _ _ _ K) SgOK).
    reflexivity.
  - rewrite (IHa _ _ _ _ _ _ F N K SgOK).
    rewrite (IHb _ _ _ _ _ _ (extend_faithful _ F) (names_push _ _ _ _ _ _ K N) (banks_push _ _ _ _ _ K) SgOK).
    rewrite compare_output; unfold combine_lambda.
    rewrite (project_ext B _ _ (names_push _ _ _ _ (erased (run a h D Sg)) _ K N)); reflexivity.
  - rewrite (IHf _ _ _ _ _ _ F N K SgOK), (IHa _ _ _ _ _ _ F N K SgOK), !compare_output.
    rewrite (project_ext A _ _ N). assert (EB : forall i, extend_names f i = extend_names (names h D) i).
    { intro j; dependent elimination j as [fzero|fsucc j]; cbn [extend_names fin_match eq_rect]; congruence. }
    rewrite (project_ext B _ _ EB); reflexivity.
  - rewrite (IHt _ _ _ _ _ _ F N K SgOK), (IHd _ _ _ _ _ _ F N K SgOK), !compare_output, path_count.
    cbn [fst snd named_path demand_value]; rewrite (named_paths f l r F).
    rewrite !(project_ext _ _ _ N); reflexivity.
  - rewrite (IHa _ _ _ _ _ _ F N K SgOK); destruct (SgOK i) as [E T]; rewrite T,E; unfold absolute_names, combine_use.
    destruct (declared_type (Sg i)) as [r|j|k|o A B]; try destruct o; try reflexivity.
    cbn [sequence pure out]; rewrite compare_output; reflexivity.
Qed.

Lemma absolute_faithful n : names_faithful (@absolute_names n).
Proof.
  split; [intro v; right; exists (absolute v); reflexivity|]; intros i j E; injection E as E; apply number_injective.
  unfold absolute in E; pose proof (index_lt i); pose proof (index_lt j); lia.
Qed.
Definition aligned {g} (D : table g) G := forall i, binder_name (D i) = rigid (absolute i) /\
  declared_at (D i) = 0 /\ G (absolute i) = declared_type (D i).
Lemma aligned_push {g} (D : table g) G T : aligned D G -> aligned (push_global D T) (store G g T).
Proof.
  intros K i; dependent elimination i as [fzero|fsucc i]; cbn [push_global fin_match eq_rect binder_name declared_at declared_type].
  - unfold absolute, store; simpl; rewrite Nat.sub_0_r, Nat.eqb_refl; auto.
  - specialize (K i); destruct K as [E [Z M]]; unfold absolute in *; cbn [number Nat.sub].
    unfold store; match goal with |- context[?a =? ?b] => destruct (Nat.eqb_spec a b) end; [pose proof (index_lt i);lia|auto].
Qed.
Theorem file_refinement {g} (F : file g) :
  let encoded := out (verify (encode_file F)) in let '(D,ok) := scan_file F in
  count encoded = g /\ aligned D (statements encoded) /\ accepted encoded = ok.
Proof.
  induction F as [|g F IH c T]; [cbn; split; [reflexivity|split; [intro i; inversion i|reflexivity]]|].
  cbn [encode_file verify sequence pure out scan_file]; destruct (scan_file F) as [D ok] eqn:prior.
  destruct IH as [num [K valid]].
  assert (N : forall i, absolute_names i = names 0 D i)
    by (intro i; unfold absolute_names,names; rewrite (proj1 (K i)); reflexivity).
  assert (M : banks_match 0 D blank_bank (statements (out (verify (encode_file F))))).
  { intro i; destruct (K i) as [E [Z H]]; rewrite E; auto. }
  assert (SG : forall i, names 0 D i = absolute_names i /\ statements (out (verify (encode_file F))) (absolute i) = declared_type (D i)).
  { intro i; destruct (K i) as [E [Z H]]; split; auto. }
  rewrite (execute_encoded c _ _ _ _ _ _ (absolute_faithful _) N M SG), compare_output, num, valid,
    (project_ext T _ _ N); cbn [count accepted statements]; split; [reflexivity|split; [apply aligned_push; exact K|reflexivity]].
Qed.
Corollary verify_encoded {g} (F : file g) : accepted (out (verify (encode_file F))) = true <-> checked_file F.
Proof. destruct (compact_decision F) as [_ H]; pose proof (file_refinement F) as K;
  destruct (scan_file F) as [D ok]; cbn [snd] in H; destruct K as [_ [_ ->]]; exact H. Qed.

Lemma statement_at_absolute {g} (F : file g) i :
  size (statements (out (verify (encode_file F))) (absolute i)) = tokens (signature F !! i).
Proof.
  pose proof (file_refinement F) as A; destruct (compact_decision F) as [V _].
  destruct (scan_file F) as [D ok]; destruct A as [_ [K _]]; cbn [fst] in V.
  destruct (K i) as [_ [_ ->]]; rewrite (signature_correct _ _ V); apply named_size, signature_faithful with (K:=signature F); assumption.
Qed.
Lemma encoded_charges {g n} (F : file g) (c : compact g n) : forall names,
  citation_work (statements (out (verify (encode_file F)))) (encode c names) = charges (signature F) c.
Proof.
  induction c; cbn [encode citation_work charges]; intro nm; rewrite ?IHc1,?IHc2,?IHc,?statement_at_absolute; reflexivity.
Qed.
Theorem file_charge_identity {g} (F : file g) : all_citations (encode_file F) = file_charges F.
Proof. induction F; cbn [encode_file all_citations file_charges]; rewrite ?IHF,?encoded_charges; reflexivity. Qed.
Lemma longest_encoded {g} (F : file g) : CompactMachine.longest (encode_file F) = FileCosts.longest (signature F).
Proof.
  induction F; cbn [encode_file CompactMachine.longest FileCosts.longest signature]; [reflexivity|].
  rewrite IHF,named_size by apply absolute_faithful; reflexivity.
Qed.
