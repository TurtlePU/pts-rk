From Stdlib Require Import List Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Ranks.
From PTSrk.ExplicitPTS Require Import Judgment TheoremFile.
From PTSrk.MM0Compiler.Explicit Require Import Sharing.
From PTSrk.MM0Compiler.Explicit Require Ground GroundSize Wire.

(** The rank is a rigid atom identifier. [witness i] can prove every marker.
    Only the pinned axiom prefix may introduce such a witness. *)
Definition marker {n} i : Term nat n := Π (𝓤 i) (𝓤 0).
Definition formation {n} i : explicit n := product (universe i) (universe 0).
Definition witness {n} i : explicit n := abstraction (universe i) (𝓤 0) (universe 0).
Definition axiom_code {n} (r : Ground.row) : explicit n := match r with
  | (None,b) => witness b | (Some a,b) => abstraction (formation a) (marker b) (witness b) end.
Lemma axiom_checks {n} (G : Ctx nat n) r : checks (axiom_code r) G (Ground.statement marker r).
Proof. destruct r as [[a|] b]; cbn; eauto 12. Qed.
Lemma distinguish {n} a b : @marker n a = marker b -> a=b.
Proof. intros E. injection E; auto. Qed.

(** The public syntax check distinguishes a fact from a unary rule. It
    does not compare the label of an operand with that of the rule. That
    comparison follows from the stock explicit judgment below. *)
Section Relative.
Context {g n : nat} (D : Fin g -> option Ground.row) (L : Fin n -> option nat).
Inductive recipe :=
  | premise x a : L x=Some a -> recipe
  | citation i b : D i=Some (None,b) -> recipe
  | call i a b : D i=Some (Some a,b) -> recipe -> recipe.
Fixpoint emit (env : Fin g -> Fin n) (p : recipe) : compact g n :=
  match p with premise x _ _ => atom g x | citation i _ _ => atom g (env i)
  | call i _ _ _ q => use_theorem g i (emit env q) end.
Variable G : Ctx nat g.
Hypothesis globals : forall i r, D i=Some r -> G !! i=Ground.statement marker r.
Variable env : Fin g -> Fin n.
Variable C : Ctx nat n.
Hypothesis look : forall i, C !! env i=rename env (G !! i).
Hypothesis locals : forall x a, L x=Some a -> C !! x=marker a.

Theorem reflect_trace p e a : expand G (emit env p) env=Some e -> checks e C (marker a) ->
  exists q : Ground.trace D L a, Ground.lower D env q = emit env p.
Proof.
  revert e a. induction p as [x u X|i u F|i u v S p IH]; intros e a E K.
  - cbn [emit expand] in E; injection E as <-. cbn [checks] in K.
    rewrite (locals _ _ X) in K. apply distinguish in K; subst. exists (@Ground.hyp g D n L x _ X); reflexivity.
  - cbn [emit expand] in E; injection E as <-. cbn [checks] in K.
    rewrite look,(globals _ _ F) in K. apply distinguish in K; subst. exists (@Ground.fact g D n L i _ F); reflexivity.
  - cbn [emit expand] in E. rewrite (globals _ _ S) in E. cbn [Ground.statement arr] in E.
    destruct (expand G (emit env p) env) as [f|] eqn:H; [|discriminate]. injection E as <-.
    destruct K as [_ [A V]]. apply distinguish in V; subst.
    destruct (IH f u eq_refl A) as [q Q]. exists (@Ground.use g D n L i u v S q). cbn [emit Ground.lower]. now rewrite Q.
Qed.

(** Reconstruct the very same call tree in any PTS-rk context realizing
    the public declarations. These parameters give meanings to primitive
    axioms; they include no realization of the theorem being compiled. *)
Theorem arbitrary_model p e a (M : Ctx nat g) (meaning : nat -> Term nat g) (H : Ctx nat n) :
  expand G (emit env p) env=Some e -> checks e C (marker a) ->
  (forall i r, D i=Some r -> M !! i=Ground.statement meaning r) ->
  (forall i, H !! env i=rename env (M !! i)) ->
  (forall x u, L x=Some u -> H !! x=rename env (meaning u)) ->
  exists f, expand M (emit env p) env=Some f /\ checks f H (rename env (meaning a)) /\
    @Typing.typ nat RankSorts n H (erase f) (rename env (meaning a)).
Proof.
  intros E K Mdecl Menv Mloc. destruct (reflect_trace _ _ _ E K) as [q Q].
  destruct (Ground.trace_checked D _ _ Mdecl env q H Menv Mloc) as [f [F A]].
  exists f. rewrite <- Q. auto using erase_typing.
Qed.
End Relative.

(** Positive and negative cases are both genuine stock derivations. The
    shape restriction prevents a fabricated marker from entering the suffix. *)
Theorem bare_marker_inhabited a : checked_file (entry empty_file (inline (witness a)) (marker a)).
Proof. split; [exact I|]. exists (witness a). split; [apply expand_inline|]. cbn; eauto. Qed.

Definition prefix_row (r : Ground.row) :=
  Wire.evidence (@axiom_code 0 r) ++ Wire.tag 8 :: Wire.raw (Ground.statement (@marker 0) r).
Section Bound.
Variable w : nat -> nat.
Hypothesis widths : forall x, 1<=w x<=16.
Hypothesis zero_short : w 0=1.
Lemma prefix_row_bound r : Wire.size w (prefix_row r) <= 105.
Proof.
  destruct r as [[a|] b]; cbv [prefix_row Ground.statement axiom_code Wire.evidence Wire.raw
    marker arr shift rename witness formation Wire.size fold_right List.app];
    pose proof (widths b); try pose proof (widths a); lia.
Qed.

Definition desc i : GroundSize.descriptor 0 :=
  GroundSize.product (GroundSize.sort i) (GroundSize.sort 0).
Definition tagged_line l := (exists b, GroundSize.goal l=desc b) /\
  (GroundSize.domain l=None \/ exists a, GroundSize.domain l=Some (desc a)).
Lemma desc_size i : Wire.size w (GroundSize.raw (desc i)) <=20.
Proof. cbv [GroundSize.raw GroundSize.formation erase desc Wire.raw Wire.size fold_right List.app].
  pose proof (widths i); lia. Qed.
Lemma line_small l : tagged_line l -> GroundSize.small w 20 l.
Proof. intros [[b B] [D|[a D]]]; unfold GroundSize.small; rewrite B,D; auto using desc_size. Qed.
Lemma prefix_bound rs : Wire.size w (flat_map prefix_row rs) <=105*length rs.
Proof. induction rs; [cbn; lia|]. cbn [flat_map length]. rewrite Wire.size_app. pose proof (prefix_row_bound a); lia. Qed.
Theorem file_budget rs ls : Forall tagged_line ls ->
  36 + w (length rs+length ls) + Wire.size w (flat_map prefix_row rs) + Wire.size w (GroundSize.suffix ls)
    <= 52 + 105*length rs + 17*GroundSize.instructions ls + 83*length ls /\
  (forall l, In l ls -> Wire.size w (GroundSize.classifier l) <=41) /\
  (forall r, In r rs -> Wire.size w (Wire.raw (Ground.statement (@marker 0) r)) <=41).
Proof.
  intro V. assert (B : Forall (GroundSize.small w 20) ls) by (eapply Forall_impl; [exact line_small|exact V]).
  split.
  - pose proof (prefix_bound rs). pose proof (GroundSize.suffix_bound w widths _ _ B).
    pose proof (widths (length rs+length ls)); lia.
  - split.
    + intros l InL. exact (proj2 (GroundSize.line_bound w widths 20 l ((proj1 (Forall_forall _ _) B) l InL))).
    + intros [[a|] b] _. all: cbv [Ground.statement marker arr shift rename Wire.raw Wire.size fold_right List.app];
        pose proof (widths b); try pose proof (widths a); lia.
Qed.
End Bound.

Print Assumptions axiom_checks.
Print Assumptions reflect_trace.
Print Assumptions arbitrary_model.
Print Assumptions bare_marker_inhabited.
Print Assumptions file_budget.

(** The checker supplies the open body judgment under the registered prefix,
    and, for a unary row, under its one marker premise. Propagate this evidence
    along the file so that only the public axioms require external realizers. *)
Definition body_ok {g n} (D : Fin g -> option Ground.row) (L : Fin n -> option nat)
    (env : Fin g -> Fin n) (C : Ctx nat n) (G : Ctx nat g) b :=
  exists (p : recipe D L) e, expand G (emit D L env p) env=Some e /\ checks e C (marker b).
Definition registered {g} (D : Fin g -> option Ground.row) (r : Ground.row) := exists G : Ctx nat g,
  (forall i t, D i=Some t -> G !! i=Ground.statement marker t) /\
  match r with (None,b) => body_ok D Ground.none_at (fun i => i) G G b
  | (Some a,b) => body_ok D (@Ground.one_at g a) fsucc (G & marker a) G b end.
Definition local_trace {g} (D : Fin g -> option Ground.row) (r : Ground.row) :=
  match r with (None,b) => @Ground.trace g D g Ground.none_at b
  | (Some a,b) => Ground.trace D (@Ground.one_at g a) b end.
Lemma decode_row {g} D r : @registered g D r -> inhabited (local_trace D r).
Proof.
  destruct r as [[a|] b]; intros [G [S [p [e [E K]]]]].
  - eapply reflect_trace in E as [q _]; [exact (inhabits q)|exact S| | |exact K].
    + reflexivity.
    + intros x u; dependent elimination x; cbn [Ground.one_at Ground.none_at fin_match];
        [intros [= <-]; reflexivity|discriminate].
  - eapply reflect_trace in E as [q _]; [exact (inhabits q)|exact S| | |exact K].
    + intro i; now rewrite rename_id.
    + discriminate.
Qed.
Inductive relative_file {j} (public : Fin j -> option Ground.row) :
  forall g, (Fin g -> option Ground.row) -> Prop :=
  | public_rows : relative_file public j public
  | append_row {g D} : relative_file public g D -> forall r, registered D r ->
      relative_file public (S g) (fin_match (Some r) D).
Definition realizes {m g} (C : Ctx nat m) (A : nat -> Term nat m) (D : Fin g -> option Ground.row) :=
  forall i r, D i=Some r -> exists t, C ⊢ t ⇐ Ground.statement A r.
Lemma interpret_trace {g n m} D (L : Fin n -> option nat) a (p : @Ground.trace g D n L a)
    (C : Ctx nat m) (A : nat -> Term nat m) : realizes C A D ->
  (forall x u, L x=Some u -> exists t, C ⊢ t ⇐ A u) -> exists t, C ⊢ t ⇐ A a.
Proof.
  intros R H. induction p as [x u X|i u F|i u v S p [t T]].
  - eauto.
  - apply R in F; exact F.
  - destruct (R _ _ S) as [f K]. exists (app f t). rewrite <- (cancel (A v) t).
    eapply typ_app; [exact K|exact T].
Qed.
Lemma weaken_realizers {m g} (C : Ctx nat m) (A : nat -> Term nat m) (D : Fin g -> option Ground.row) B :
  realizes C A D -> realizes (C & B) (fun u => shift (A u)) D.
Proof.
  intros R i [f u] S. destruct (R _ _ S) as [t T]. exists (shift t).
  apply (weakening RankSorts _ _ B) in T. destruct f; cbn [Ground.statement] in *;
    [rewrite shift_arr in T|]; exact T.
Qed.
Theorem file_realizers {j g} (public : Fin j -> option Ground.row) D (F : relative_file public g D)
    {m} (C : Ctx nat m) (A : nat -> Term nat m) :
  (forall i, exists r, C ⊢ A i ⇐ 𝓤 r) -> realizes C A public -> realizes C A D.
Proof.
  intros types inputs. induction F as [|g D prior IH r ok]; [exact inputs|].
  intros i t. dependent elimination i; [cbn; intros [= <-]|apply IH].
  destruct (decode_row _ _ ok) as [p]. destruct r as [[a|] b].
  - destruct (interpret_trace _ _ _ p (C & A a) (fun u => shift (A u)) (weaken_realizers _ _ _ _ IH)) as [t T].
    + intros x u. dependent elimination x; cbn [Ground.one_at Ground.none_at fin_match];
        [intros [= <-]; exists (var fzero); exact (@typ_var nat RankSorts _ (C & A a) fzero)|discriminate].
    + exists (lam (A a) t). destruct (types a) as [s S]. eapply typ_λ; eauto.
  - exact (interpret_trace _ _ _ p C A IH (fun x u E => ltac:(discriminate))).
Qed.
Print Assumptions file_realizers.

Definition agrees {g} (F : file g) (D : Fin g -> option Ground.row) :=
  forall i r, D i=Some r -> signature F !! i=Ground.statement marker r.
Definition fact_entry {g} (F : file g) D b (p : recipe D (@Ground.none_at g)) :=
  entry F (emit D _ (fun i => i) p) (marker b).
Definition rule_entry {g} (F : file g) D a b (p : recipe D (@Ground.one_at g a)) :=
  entry F (lambda g (inline (formation a)) (marker b) (emit D _ fsucc p)) (arr (marker a) (marker b)).
Lemma accepts_fact {g} (F : file g) D b p : agrees F D -> checked_file (fact_entry F D b p) -> registered D (None,b).
Proof. intros A [_ [e [E K]]]. exists (signature F); split; [exact A|]. now exists p,e. Qed.
Lemma accepts_rule {g} (F : file g) D a b p : agrees F D -> checked_file (rule_entry F D a b p) -> registered D (Some a,b).
Proof.
  intros A [_ [e [E K]]]. exists (signature F); split; [exact A|]. cbn [expand] in E; rewrite expand_inline in E.
  destruct (expand (signature F) (emit D _ fsucc p) fsucc) as [f|] eqn:H; [|discriminate].
  injection E as <-. exists p,f. split; [exact H|exact (proj1 (proj2 K))].
Qed.
Lemma extend_agrees {g} (F : file g) D c r : agrees F D ->
  agrees (entry F c (Ground.statement marker r)) (fin_match (Some r) D).
Proof.
  intros A i t. dependent elimination i as [fzero | fsucc z]; cbn [fin_match]; unfold agrees in A.
  - intros [= <-]. destruct r as [[a|] b]; reflexivity.
  - intro E. change (shift (signature F !! z) = Ground.statement marker t). rewrite (A z t E). destruct t as [[a|] b]; reflexivity.
Qed.
Inductive shaped {j} (public : Fin j -> option Ground.row) :
  forall g, file g -> (Fin g -> option Ground.row) -> Prop :=
  | prefix F : agrees F public -> shaped public j F public
  | put_fact {g F D} : shaped public g F D -> forall b p,
      shaped public (S g) (fact_entry F D b p) (fin_match (Some (None,b)) D)
  | put_rule {g F D} : shaped public g F D -> forall a b p,
      shaped public (S g) (rule_entry F D a b p) (fin_match (Some (Some a,b)) D).
Theorem stock_file {j g} (public : Fin j -> option Ground.row) F D (S : shaped public g F D) :
  checked_file F -> relative_file public g D /\ agrees F D.
Proof.
  induction S as [F A|g F D S IH b p|g F D S IH a b p]; intro K; [split; [constructor|exact A]| |].
  - destruct (IH (proj1 K)) as [R A]. split.
    + eapply append_row; [exact R|exact (accepts_fact F D b p A K)].
    + exact (extend_agrees F D _ (None,b) A).
  - destruct (IH (proj1 K)) as [R A]. split.
    + eapply append_row; [exact R|exact (accepts_rule F D a b p A K)].
    + exact (extend_agrees F D _ (Some a,b) A).
Qed.
Theorem stock_all_models {j g} (public : Fin j -> option Ground.row) F D (S : shaped public g F D)
    {m} (C : Ctx nat m) (A : nat -> Term nat m) : checked_file F ->
  (forall i, exists r, C ⊢ A i ⇐ 𝓤 r) -> realizes C A public -> realizes C A D.
Proof. intro K; exact (file_realizers _ _ (proj1 (stock_file _ _ _ S K)) C A). Qed.
Print Assumptions stock_all_models.

(** The complete emitted field stream for a seed and k successive source
    edges. The independent extractor prepends the XPR7 title and encodes Nats. *)
Definition chain_payload k := let edges := seq 0 k in
  Wire.number (S (S k)) :: (prefix_row (None,0) ++
  flat_map (fun i => prefix_row (Some i,S i)) edges ++
  Wire.tag 5 :: Wire.number 0 :: (flat_map (fun i => Wire.tag 7 :: Wire.number (S i) :: nil) edges ++
  Wire.tag 8 :: Wire.raw (@marker 0 k))).
