From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import Syntax Context.
From PTSrk.ExplicitPTS Require Import Paths Judgment TheoremFile Checker ClosedTarget
  Projection GlobalNames Intervals Streaming MarkedCheck Views BorrowedCursor MarkedCursor.

(** The signature uses absolute declaration numbers. Extending a file or
    descending under a local binder leaves every earlier statement in place. *)
Inductive name := local (level : nat) | rigid (label : nat).
Record binding := Bind { binder_name : name; declared_at : nat; declared_type : tree }.
Definition table n := Fin n -> binding.
Definition names {n} depth (D : table n) i :=
  match binder_name (D i) with
  | local level => index (depth - S level) | rigid id => symbol id end.
Definition type_at {n} depth (D : table n) i :=
  lift (depth - declared_at (D i)) 0 (declared_type (D i)).
Definition represents {n} depth (D : table n) (G : Ctx nat n) :=
  names_faithful (names depth D) /\
  (forall i, declared_at (D i) <= depth /\
    match binder_name (D i) with local k => k < depth | _ => True end) /\
  forall i, type_at depth D i = project (G !! i) (names depth D).
Definition push_local {n} depth (D : table n) t : table (S n) :=
  fin_match (Bind (local depth) depth t) D.

Lemma local_names {n} depth D (G : Ctx nat n) t : represents depth D G -> forall i,
  names (S depth) (push_local depth D t) i = extend_names (names depth D) i.
Proof.
  intros [_ [old _]] i; dependent elimination i as [fzero|fsucc i].
  - cbn [names push_local fin_match binder_name extend_names]; f_equal; lia.
  - specialize (old i); unfold names, push_local, extend_names; cbn [fin_match].
    cbn [eq_rect]; destruct (D i) as [[k|j] d T]; simpl in *; f_equal; lia.
Qed.
Lemma local_scope {n} depth D (G : Ctx nat n) A : represents depth D G ->
  represents (S depth) (push_local depth D (project A (names depth D))) (G & A).
Proof.
  intro R; pose proof (local_names _ _ _ (project A (names depth D)) R) as N.
  destruct R as [F [bounds types]]; split.
  - destruct (extend_faithful _ F) as [K J]; split; intros; rewrite ?N in *; auto.
  - split; intros i; dependent elimination i as [fzero|fsucc i].
    + cbn [push_local fin_match declared_at binder_name]; lia.
    + specialize (bounds i); cbn [push_local fin_match eq_rect]; destruct (binder_name (D i)); intuition lia.
    + transitivity (project (shift A) (extend_names (names depth D)));
        [rewrite project_shift; unfold type_at; cbn [push_local fin_match declared_at declared_type];
         replace (S depth - depth) with 1 by lia; reflexivity | apply project_ext; intro i; symmetry; apply N].
    + transitivity (project (shift (G !! i)) (extend_names (names depth D)));
        [|apply project_ext; intro j; symmetry; apply N].
      rewrite project_shift, <- types; unfold type_at; cbn [push_local fin_match eq_rect].
      specialize (bounds i); replace (S depth - declared_at (D i)) with (S (depth - declared_at (D i))) by lia.
      symmetry; exact (lift_insert _ _ 0 0 ltac:(lia)).
Qed.

(** The three views contain only pointers to existing trees, a displacement,
    or the two operands of one substitution. *)
Inductive borrowed := plain (t : tree) | displaced (k : nat) (t : tree) | beta (b v : tree).
Definition meaning (q : borrowed) := match q with
  | plain t => t | displaced k t => lift k 0 t | beta b v => substitute 0 v b end.
Definition is_rank t := match t with rank i => Some i | _ => None end.
Definition head_rank q := match q with
  | plain t | displaced _ t => is_rank t
  | beta b v => match b with rank i => Some i | index 0 => is_rank v | _ => None end end.
Lemma head_rank_exact q : head_rank q = is_rank (meaning q).
Proof.
  destruct q as [t|k t|b v]; [destruct t|destruct t|destruct b]; try reflexivity.
  destruct k; simpl; [rewrite lift_zero|]; reflexivity.
Qed.
Definition source_job q := match q with
  | plain t => unshifted t | displaced k t => shifted k 0 t | beta b v => replacing v 0 b end.
Definition compare_view q target := fst (compare_jobs (source_job q :: nil) target).
Theorem borrowed_comparison q t :
  (compare_view q t = true <-> meaning q = t) /\
  snd (compare_jobs (source_job q :: nil) t) <= size t.
Proof.
  unfold compare_view; destruct (comparison (source_job q :: nil) t) as [E C]; split; auto.
  rewrite E; cbn [contents flat_map]; rewrite app_nil_r.
  replace (interpretation (source_job q)) with (meaning q) by (destruct q; reflexivity).
  split; [apply prefix_inj | congruence].
Qed.
Lemma compare_view_exact q t : compare_view q t = true <-> meaning q = t.
Proof. apply borrowed_comparison. Qed.
Definition demand_value (r : option borrowed) t := match r with Some v => compare_view v t | None => false end.
Definition demand_rank (r : option borrowed) := match r with Some v => head_rank v | None => None end.
Definition erank (r : option tree) := match r with Some t => is_rank t | None => None end.
Definition option_tree_eq (r : option tree) t := match r with Some u => if tree_eq u t then true else false | None => false end.
Lemma demand_value_exact r t : demand_value r t = option_tree_eq (option_map meaning r) t.
Proof. destruct r; simpl; auto; apply Bool.eq_true_iff_eq; rewrite compare_view_exact; destruct (tree_eq _ _); intuition discriminate. Qed.
Lemma demand_rank_exact r : demand_rank r = erank (option_map meaning r).
Proof. destruct r; simpl; auto using head_rank_exact. Qed.

Record result := Result { erased : tree; inferred : option borrowed }.
Definition combine_product a b := match demand_rank (inferred a), demand_rank (inferred b) with
  | Some i,Some j => Some (plain (rank (Nat.max (S i) j))) | _,_ => None end.
Definition combine_lambda a B b := match demand_rank (inferred a) with Some _ =>
  if demand_value (inferred b) B then Some (plain (node prod_tag (erased a) B)) else None | None => None end.
Definition combine_app A B f a := if demand_value (inferred f) (node prod_tag A B) && demand_value (inferred a) A
  then Some (beta B (erased a)) else None.
Definition combine_use (statement : tree) a := match statement with
  | node prod_tag A B => if demand_value (inferred a) A then Some (beta B (erased a)) else None
  | _ => None end.

(** Bottom-up erasure allocates at most two nodes per compact constructor.
    In the use case even a large domain and body are the original children
    of the previously stored product. Neither field is renamed or copied. *)
Fixpoint run {g n} (c : compact g n) : nat -> table n -> table g -> result :=
  match c with
  | atom _ i => fun h D _ => Result (names h D i) (Some (displaced (h-declared_at (D i)) (declared_type (D i))))
  | sort _ i => fun _ _ _ => Result (rank i) (Some (plain (rank 0)))
  | pi _ a b => fun h D Sg => let x := run a h D Sg in
      let y := run b (S h) (push_local h D (erased x)) Sg in
      Result (node prod_tag (erased x) (erased y)) (combine_product x y)
  | lambda _ a B b => fun h D Sg => let x := run a h D Sg in
      let E := push_local h D (erased x) in let y := run b (S h) E Sg in
      Result (node lam_tag (erased x) (erased y)) (combine_lambda x (project B (names (S h) E)) y)
  | apply_term _ A B f a => fun h D Sg => let x := run f h D Sg in let y := run a h D Sg in
      Result (node app_tag (erased x) (erased y)) (combine_app (project A (names h D)) (project B (extend_names (names h D))) x y)
  | convert _ t d p => fun h D Sg => let x := run t h D Sg in let y := run d h D Sg in
      Result (erased x) (match demand_rank (inferred y) with Some _ =>
        if demand_value (inferred x) (project (start (fst p)) (names h D)) &&
           compare_view (plain (erased y)) (project (start (snd p)) (names h D)) &&
           checked_pair p
        then Some (plain (erased y)) else None | None => None end)
  | use_theorem _ i a => fun h D Sg => let x := run a h D Sg in
      Result (node app_tag (names 0 Sg i) (erased x)) (combine_use (declared_type (Sg i)) x)
  end.

Fixpoint compact_erase {g n} (c : compact g n) : (Fin g -> Fin n) -> Term nat n :=
  match c with
  | atom _ i => fun _ => var i | sort _ i => fun _ => 𝓤 i
  | pi _ a b => fun env => Π (compact_erase a env) (compact_erase b (fun i => fsucc (env i)))
  | lambda _ a _ b => fun env => lam (compact_erase a env) (compact_erase b (fun i => fsucc (env i)))
  | apply_term _ _ _ a b => fun env => app (compact_erase a env) (compact_erase b env)
  | convert _ t _ _ => fun env => compact_erase t env
  | use_theorem _ i a => fun env => app (var (env i)) (compact_erase a env) end.

Lemma expand_erase {g n} K (c : compact g n) : forall env e,
  expand K c env = Some e -> erase e = compact_erase c env.
Proof.
  induction c; cbn [expand compact_erase]; intros env e H;
    repeat match type of H with
    | context[expand ?g ?a ?s] => destruct (expand g a s) eqn:?; try discriminate
    | context[?g !! ?i] => destruct (g !! i); try discriminate end;
    injection H as <-; simpl; f_equal; eauto.
Qed.

Definition rigid_table {g} (D : table g) := forall i, exists j, binder_name (D i) = rigid j.
Definition embedding {g n} (D : table n) h (Sg : table g) (env : Fin g -> Fin n) :=
  forall i, names h D (env i) = names 0 Sg i.
Lemma embedding_push {g n} h (D : table n) (G : Ctx nat n) t (Sg : table g) env :
  represents h D G -> rigid_table Sg -> embedding D h Sg env ->
  embedding (push_local h D t) (S h) Sg (fun i => fsucc (env i)).
Proof.
  intros R rigid0 emb i; rewrite (local_names _ _ _ _ R).
  change (lift 1 0 (names h D (env i)) = names 0 Sg i); rewrite emb.
  unfold names; destruct (rigid0 i) as [j ->]; reflexivity.
Qed.
Lemma run_erase {g n} (c : compact g n) : forall h D Sg env (G : Ctx nat n),
  represents h D G -> rigid_table Sg -> embedding D h Sg env ->
  erased (run c h D Sg) = project (compact_erase c env) (names h D).
Proof.
  induction c; intros h D Sg env G R Z E; cbn [run compact_erase erased project]; auto.
  all: try rewrite (IHc1 _ _ _ _ _ R Z E).
  all: try solve [f_equal; eauto].
  all: try solve [rewrite (IHc _ _ _ _ _ R Z E), E; reflexivity].
  all: f_equal; erewrite IHc2 by (eauto using local_scope, embedding_push);
    apply project_ext, local_names with (G:=G); assumption.
Qed.

Lemma agrees_project {n} (r : option (Term nat n)) f T : names_faithful f ->
  option_tree_eq (option_map (fun t => project t f) r) (project T f) = agrees r T.
Proof.
  intro F; destruct r; simpl; auto; apply Bool.eq_true_iff_eq.
  rewrite same_spec; destruct (tree_eq _ _) as [E|N]; [apply projected_injective in E; auto; intuition|intuition congruence].
Qed.
Lemma rank_project {n} (r : option (Term nat n)) f : names_faithful f ->
  erank (option_map (fun t => project t f) r) = as_sort r.
Proof.
  intros [atoms _]; destruct r as [[i|a b|v|a b|a b]|]; try reflexivity.
  destruct (atoms v) as [[j E]|[j E]]; cbn [erank option_map project]; rewrite E; reflexivity.
Qed.
Lemma bool_same_projection {n} (a b : Term nat n) f : names_faithful f ->
  compare_view (plain (project a f)) (project b f) = same a b.
Proof. intro F; apply Bool.eq_true_iff_eq; rewrite compare_view_exact, same_spec; simpl;
  split; [apply projected_injective; auto|congruence]. Qed.
Lemma pair_endpoints {n} (p : certificate n) (t : Term nat n) :
  same t (start (snd p)) && streaming_pair p (start (fst p)) (start (snd p)) =
  check_path_pair p (start (fst p)) t.
Proof.
  rewrite streaming_pair_agrees; destruct (same t (start (snd p))) eqn:E.
  - apply same_spec in E; now subst.
  - simpl; apply Bool.eq_true_iff_eq; rewrite path_pair_spec.
    destruct p as [l r]; cbn in *; split; [discriminate|].
    intros [_ [eq _]]; subst; rewrite (proj2 (same_spec _ _) eq_refl) in E; discriminate.
Qed.

Definition cites {g n} (K : Ctx nat g) (G : Ctx nat n) (env : Fin g -> Fin n) :=
  forall i, G !! env i = rename env (K !! i).
Lemma cites_push {g n} K G env (A : Term nat n) : @cites g n K G env ->
  cites K (G & A) (fun i => fsucc (env i)).
Proof. intros C i; change (shift (G !! env i) = rename (fun i => fsucc (env i)) (K !! i)); rewrite C; unfold shift; apply rename_comp. Qed.
Definition signature_types {g} (K : Ctx nat g) (Sg : table g) :=
  forall i, declared_type (Sg i) = project (K !! i) (names 0 Sg).

Definition typed_answer {n} (x : result) (e : explicit n) G f :=
  option_map meaning (inferred x) = option_map (fun t => project t f) (infer e G).
Lemma answer_rank {n} x (e : explicit n) G f : names_faithful f -> typed_answer x e G f ->
  demand_rank (inferred x) = as_sort (infer e G).
Proof. intros F H; rewrite demand_rank_exact, H, rank_project; auto. Qed.
Lemma answer_literal {n} x (e : explicit n) G f T : names_faithful f -> typed_answer x e G f ->
  demand_value (inferred x) (project T f) = agrees (infer e G) T.
Proof. intros F H; rewrite demand_value_exact, H, agrees_project; auto. Qed.
Lemma faithful_scope {n} h D (G : Ctx nat n) : represents h D G -> names_faithful (names h D).
Proof. apply proj1. Qed.

Theorem run_success {g n} (c : compact g n) : forall K env e h D Sg G,
  expand K c env = Some e -> represents h D G -> rigid_table Sg -> embedding D h Sg env ->
  signature_types K Sg -> cites K G env -> typed_answer (run c h D Sg) e G (names h D).
Proof.
  induction c as [n i|n r|n a IHa b IHb|n a IHa B b IHb|n A B f IHf a IHa|
    n t IHt d IHd p|n i a IHa]; intros K env e h D Sg G V R Z E ST C;
    pose proof (faithful_scope _ _ _ R) as F; cbn [expand] in V.
  - injection V as <-; unfold typed_answer; simpl; f_equal; apply R.
  - injection V as <-; reflexivity.
  - destruct (expand K a env) as [x|] eqn:X; try discriminate.
    destruct (expand K b (fun i => fsucc (env i))) as [y|] eqn:Y; try discriminate.
    injection V as <-; cbn [run]; specialize (IHa _ _ _ _ _ _ _ X R Z E ST C).
    pose proof (run_erase a _ _ _ _ _ R Z E) as U; rewrite <- (expand_erase _ _ _ _ X) in U.
    pose proof (local_scope _ _ _ (erase x) R) as L; rewrite <- U in L.
    specialize (IHb _ _ _ _ _ _ _ Y L Z (embedding_push _ _ _ _ _ _ R Z E) ST (cites_push _ _ _ _ C)).
    unfold typed_answer; cbn [inferred infer combine_product].
    unfold combine_product.
    rewrite (answer_rank _ _ _ _ F IHa), (answer_rank _ _ _ _ (proj1 L) IHb).
    destruct (as_sort (infer x G)), (as_sort (infer y (G & erase x))); reflexivity.
  - destruct (expand K a env) as [x|] eqn:X; try discriminate.
    destruct (expand K b (fun i => fsucc (env i))) as [y|] eqn:Y; try discriminate.
    injection V as <-; cbn [run]; specialize (IHa _ _ _ _ _ _ _ X R Z E ST C).
    pose proof (run_erase a _ _ _ _ _ R Z E) as U; rewrite <- (expand_erase _ _ _ _ X) in U.
    pose proof (local_scope _ _ _ (erase x) R) as L; rewrite <- U in L.
    specialize (IHb _ _ _ _ _ _ _ Y L Z (embedding_push _ _ _ _ _ _ R Z E) ST (cites_push _ _ _ _ C)).
    unfold typed_answer; cbn [inferred infer]; unfold combine_lambda.
    rewrite (answer_rank _ _ _ _ F IHa), (answer_literal _ _ _ _ B (proj1 L) IHb).
    destruct (as_sort (infer x G)), (agrees (infer y (G & erase x)) B); try reflexivity.
    simpl; rewrite U; f_equal; f_equal; apply project_ext, local_names with (G:=G); auto.
  - destruct (expand K f env) as [x|] eqn:X; try discriminate.
    destruct (expand K a env) as [y|] eqn:Y; try discriminate.
    injection V as <-; specialize (IHf _ _ _ _ _ _ _ X R Z E ST C); specialize (IHa _ _ _ _ _ _ _ Y R Z E ST C).
    unfold typed_answer; cbn [run inferred infer]; unfold combine_app.
    pose proof (answer_literal _ _ _ _ (Π A B) F IHf) as PF; cbn [project] in PF; rewrite PF, (answer_literal _ _ _ _ A F IHa).
    destruct (_ && _); [|reflexivity]; simpl; f_equal; rewrite substitution_agreement; f_equal.
    rewrite (run_erase a _ _ _ _ _ R Z E), (expand_erase _ _ _ _ Y); reflexivity.
  - destruct (expand K t env) as [x|] eqn:X; try discriminate.
    destruct (expand K d env) as [y|] eqn:Y; try discriminate.
    injection V as <-; specialize (IHt _ _ _ _ _ _ _ X R Z E ST C); specialize (IHd _ _ _ _ _ _ _ Y R Z E ST C).
    unfold typed_answer; cbn [run inferred infer].
    rewrite (answer_rank _ _ _ _ F IHd), (answer_literal _ _ _ _ _ F IHt).
    rewrite (run_erase d _ _ _ _ _ R Z E), <- (expand_erase _ _ _ _ Y).
    rewrite bool_same_projection by exact F; rewrite checked_pair_exact, <- Bool.andb_assoc, pair_endpoints.
    destruct (as_sort (infer y G)), (agrees (infer x G) (start (fst p)) && check_path_pair p (start (fst p)) (erase y)); reflexivity.
  - destruct (K !! i) as [r|A B|j|a0 b0|a0 b0] eqn:Q; try discriminate.
    destruct (expand K a env) as [x|] eqn:X; try discriminate; injection V as <-.
    specialize (IHa _ _ _ _ _ _ _ X R Z E ST C).
    pose proof (ST i) as P; rewrite Q in P.
    assert (M : forall t, project (rename env t) (names h D) = project t (names 0 Sg))
      by (intro t0; rewrite project_rename; apply project_ext,E).
    assert (MB : project (rename (weak env) B) (extend_names (names h D)) =
                 project B (extend_names (names 0 Sg))).
    { rewrite project_rename; apply project_ext; intro j; dependent elimination j as [fzero|fsucc j];
      cbn [weak extend_names fin_match eq_rect]; [reflexivity|rewrite E; reflexivity]. }
    unfold typed_answer; cbn [run inferred infer]; unfold combine_use; rewrite P; simpl project.
    rewrite <- (M A), (answer_literal _ _ _ _ _ F IHa).
    cbn [agrees]; rewrite C,Q; cbn [rename]; rewrite (proj2 (same_spec _ _) eq_refl).
    simpl; destruct (agrees (infer x G) (rename env A)); [|reflexivity]; simpl; f_equal; rewrite substitution_agreement, MB.
    rewrite (run_erase a _ _ _ _ _ R Z E), (expand_erase _ _ _ _ X); reflexivity.
Qed.

Lemma run_rejects_bad_reference {g n} (c : compact g n) : forall K env h D Sg,
  signature_types K Sg -> rigid_table Sg -> expand K c env = None -> inferred (run c h D Sg) = None.
Proof.
  induction c as [n i|n r|n a IHa b IHb|n a IHa B b IHb|n A B f IHf a IHa|
    n t IHt d IHd p|n i a IHa]; intros K env h D Sg ST Z H; cbn [expand] in H; try discriminate;
    cbn [run inferred]; unfold combine_product, combine_lambda, combine_app, combine_use.
  all: repeat match type of H with
    | context[expand ?g ?a ?s] => destruct (expand g a s) eqn:?; try discriminate
    | context[?g !! ?i] => destruct (g !! i) eqn:?; try discriminate end.
  all: repeat match goal with
    | I : forall _ _ _ _ _, _, X : expand ?g ?a ?env = None |- context[inferred (run ?a ?h ?d ?s)] =>
      rewrite (I g env h d s ST Z X)
    end.
  all: try match goal with Q : ?K !! ?i = _ |- context[declared_type (?sg ?i)] =>
    rewrite (ST i), Q; simpl project end.
  all: try match goal with |- context[names 0 ?sg ?i] => unfold names; destruct (Z i) as [j ->] end.
  all: cbn [demand_value demand_rank]; rewrite ?Bool.andb_false_r, ?Bool.andb_false_l; repeat match goal with
    | |- context[match ?r with Some _ => _ | None => _ end] => destruct r
    | |- context[if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Definition empty_table : table 0 := fun i => match i with end.
Definition push_global {g} (D : table g) T : table (S g) := fin_match (Bind (rigid g) 0 T) D.
Record signature_invariant {g} (D : table g) (K : Ctx nat g) : Prop := {
  signature_faithful : names_faithful (names 0 D);
  signature_range : forall i, exists j, j < g /\ binder_name (D i) = rigid j /\ declared_at (D i) = 0;
  signature_correct : signature_types K D }.

Lemma empty_invariant : signature_invariant empty_table ε.
Proof. constructor; [split| |]; intros i; inversion i. Qed.
Lemma invariant_rigid {g} D (K : Ctx nat g) : signature_invariant D K -> rigid_table D.
Proof. intros [_ H _] i; destruct (H i) as [j [_ [E _]]]; eauto. Qed.
Lemma invariant_scope {g} D (K : Ctx nat g) : signature_invariant D K -> represents 0 D K.
Proof.
  intros [F B T]; split; [exact F|]; split; intro i; destruct (B i) as [j [_ [E H]]].
  - rewrite E,H; auto.
  - unfold type_at; rewrite lift_zero; apply T.
Qed.
Lemma extend_signature {g} D (K : Ctx nat g) T : signature_invariant D K ->
  signature_invariant (push_global D (project T (names 0 D))) (K & T).
Proof.
  intros [F B A]; constructor.
  - split.
    + intro i; dependent elimination i as [fzero|fsucc i]; unfold names, push_global; cbn [fin_match eq_rect binder_name]; eauto.
      destruct (B i) as [j [_ [-> _]]]; eauto.
    + intros i j; dependent elimination i as [fzero|fsucc i]; dependent elimination j as [fzero|fsucc j];
        cbn [names push_global fin_match eq_rect binder_name]; auto.
      * destruct (B j) as [v [ltj [E _]]]; unfold names, push_global; cbn [fin_match eq_rect binder_name]; rewrite E; intro Q; injection Q; lia.
      * destruct (B i) as [v [lti [E _]]]; unfold names, push_global; cbn [fin_match eq_rect binder_name]; rewrite E; intro Q; injection Q; lia.
      * intro H; f_equal; apply (proj2 F); exact H.
  - intro i; dependent elimination i as [fzero|fsucc i]; cbn [push_global fin_match eq_rect].
    + eexists; split; [apply Nat.lt_succ_diag_r|simpl; auto].
    + destruct (B i) as [j [? [? ?]]]; exists j; intuition lia.
  - intro i; dependent elimination i as [fzero|fsucc i];
      cbn [Context.index fin_match ctx_pred ctx_top eq_rect push_global declared_type];
      unfold shift; rewrite project_rename; [|rewrite (A i)]; apply project_ext; reflexivity.
Qed.

Fixpoint scan_file {g} (F : file g) : table g * bool :=
  match F with
  | empty_file => (empty_table,true)
  | entry prev c T => let '(D,ok) := scan_file prev in let statement := project T (names 0 D) in
      (push_global D statement, ok && demand_value (inferred (run c 0 D D)) statement)
  end.

Theorem compact_decision {g} (F : file g) :
  signature_invariant (fst (scan_file F)) (signature F) /\
  (snd (scan_file F) = true <-> checked_file F).
Proof.
  induction F as [|g F IH c T]; [simpl; split; [apply empty_invariant|tauto]|].
  cbn [scan_file signature checked_file]; destruct (scan_file F) as [D ok] eqn:prior; simpl in IH.
  destruct IH as [Sg validprev]; cbn [fst snd]; split; [apply extend_signature; exact Sg|].
  rewrite andb_true_iff, validprev.
  destruct (expand (signature F) c (fun i => i)) as [e|] eqn:Q.
  - assert (C : cites (signature F) (signature F) (fun i => i)) by (intro i; rewrite rename_id; reflexivity).
    pose proof (run_success c _ _ _ 0 D D _ Q (invariant_scope _ _ Sg) (invariant_rigid _ _ Sg)
      (fun i => eq_refl) (signature_correct _ _ Sg) C) as H.
    rewrite (answer_literal _ _ _ _ T (signature_faithful _ _ Sg) H), agrees_spec, infer_spec.
    split; [intros [? ?]; eauto | intros [? [e' [P ?]]]; injection P as <-; auto].
  - rewrite (run_rejects_bad_reference c _ _ 0 D D (signature_correct _ _ Sg) (invariant_rigid _ _ Sg) Q).
    cbn [demand_value]; split; [intros [_ H]; discriminate|intros [_ [? [H _]]]; discriminate].
Qed.
