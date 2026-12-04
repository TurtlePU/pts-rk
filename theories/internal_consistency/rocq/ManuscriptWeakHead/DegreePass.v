(** The bottom-up pass P_d contracts a processed lambda head exactly when its
    retained introduction has degree d. The new body is visited next pass. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation HereditaryEvaluation ActiveLabels.

Definition finish {n} d (f u : marked n) :=
  match f with
  | mlam a b _ s => if rank a b =? d then plug s u else mapp f u
  | _ => mapp f u
  end.
Fixpoint pass {n} d (t : marked n) :=
  match t with
  | mlam a b A s => mlam a b A (pass d s)
  | mapp f u => finish d (pass d f) (pass d u)
  | _ => t
  end.
Fixpoint rounds {n} r (t : marked n) :=
  match r with 0 => t | S k => rounds k (pass (S k) t) end.

Definition finish_path n d (f u : marked n) :
  path (application (subject f) (subject u)) (subject (finish d f u)).
Proof.
  destruct f; try apply stay. cbn [finish]; destruct (rank n0 n1 =? d); [|apply stay].
  rewrite subject_plug; exact (more (stay _) (at_beta _ _ _)).
Defined.

Fixpoint pass_path n d (t : marked n) : path (subject t) (subject (pass d t)) :=
  match t with
  | mlam a b A s => body_path _ A _ _ (pass_path _ d s)
  | mapp f u => append _ _ _ _ (application_path _ _ _ _ _ (pass_path _ d f) (pass_path _ d u))
                                (finish_path _ d (pass d f) (pass d u))
  | mvar _ | msort _ | mpi _ _ _ _ => stay _
  end.

Definition path_equation n (s t : expr n) (p : path s t) : conv s t.
Proof. induction p; [apply identical|eapply compose; [exact IHp|apply erased_step; assumption]]. Defined.

Lemma finish_typed n d (G : telescope n) f u a b A B :
  typed G f (product a b A B) (rank a b) -> typed G u A a ->
  typed G (finish d f u) (single B (subject u)) b.
Proof.
  intros F U. assert (app_type : typed G (mapp f u) (single B (subject u)) b).
  { exists a,A,B; exact ((F,U),identical _). }
  destruct f as [i|c e C E|i|c e C s|v w]; try exact app_type.
  cbn [finish]; destruct (rank c e =? d); [|exact app_type].
  destruct F as [E [[_ body] products]].
  destruct (product_fields _ _ _ _ _ _ _ _ _ products) as [[[<- <-] dom] cod].
  eapply retarget; [eapply marked_instantiate; [exact body|exact (retarget _ _ _ _ _ _ U (reverse dom))]|].
  unfold conv; rewrite !erase_single; apply substituted, cod.
Defined.

Theorem pass_typed n d (t : marked n) : forall G T g, typed G t T g -> typed G (pass d t) T g.
Proof.
  induction t; intros G T g D; cbn [pass]; try exact D.
  - destruct D as [B [[K body] E]]. exists B; exact ((K, IHt _ _ _ body),E).
  - destruct D as [a [A [B [[F U] E]]]].
    eapply retarget; [eapply finish_typed; [apply IHt1, F|apply IHt2, U]|].
    unfold conv in *; eapply compose; [|exact E]; rewrite !erase_single.
    apply family_equation; exact (reverse (path_equation _ _ _ (pass_path _ d t2))).
Defined.

(** The head contributes only at an application. A high-degree latent
    abstraction can survive arbitrarily many passes in a value. *)
Definition head {n} (t : marked n) :=
  match t with mlam a b _ _ => rank a b | _ => 0 end.
Fixpoint peak {n} (t : marked n) :=
  match t with
  | mlam _ _ _ s => peak s
  | mapp f u => Nat.max (head f) (Nat.max (peak f) (peak u))
  | _ => 0
  end.

Lemma head_grade n (t : marked n) G T g : typed G t T g -> head t <= g.
Proof. destruct t; cbn [head typed]; try lia. intros [B [[-> _] _]]; lia. Qed.

Lemma head_ren m n (t : marked m) (f : Fin m -> Fin n) : head (mren f t) = head t.
Proof. destruct t; reflexivity. Qed.
Lemma peak_ren m (t : marked m) : forall n (f : Fin m -> Fin n), peak (mren f t) = peak t.
Proof. induction t; intros; simpl; rewrite ?IHt, ?IHt1, ?IHt2, ?head_ren; reflexivity. Qed.

Definition capped_images {m n} k (f : Fin m -> marked n) :=
  forall i, peak (f i) <= k /\ head (f i) <= k.
Lemma capped_lift m n k (f : Fin m -> marked n) :
  capped_images k f -> capped_images k (mlift f).
Proof.
  intros H i; dependent elimination i; cbn [mlift fin_match peak head]; [lia|].
  rewrite peak_ren, head_ren; apply H.
Qed.

Lemma head_sub m n (t : marked m) k (h : Fin m -> marked n) :
  capped_images k h -> head (msub h t) <= Nat.max (head t) k.
Proof. intro H; destruct t; cbn [msub head]; try lia; specialize (H f); lia. Qed.
Lemma peak_sub m (t : marked m) : forall n k (h : Fin m -> marked n),
  capped_images k h -> peak t <= k -> peak (msub h t) <= k.
Proof.
  induction t; intros j k h H cap; cbn [peak msub] in *; try lia.
  - apply H.
  - apply IHt; auto using capped_lift.
  - pose proof (head_sub _ _ t1 k h H).
    specialize (IHt1 _ _ _ H ltac:(lia)); specialize (IHt2 _ _ _ H ltac:(lia)); lia.
Qed.
Lemma peak_plug n (t : marked (S n)) u k :
  peak t <= k -> peak u <= k -> head u <= k -> peak (plug t u) <= k.
Proof.
  intros B U A; apply peak_sub; [|exact B]; intro i; dependent elimination i;
    cbn [fin_match head peak]; lia.
Qed.

(** A new lambda exposed to a parent has the result grade of the application
    that exposed it. Its bound uses the actual callee judgment. *)
Lemma finish_head n d (G : telescope n) f u a b A B :
  typed G f (product a b A B) (rank a b) -> typed G u A a -> head (finish d f u) <= d.
Proof.
  intros F U; pose proof (head_grade _ _ _ _ _ (finish_typed _ d _ _ _ _ _ _ _ F U)) as bound.
  destruct f; cbn [finish head] in *; try lia. destruct (rank n0 n1 =? d) eqn:E; [|simpl; lia].
  apply Nat.eqb_eq in E; destruct F as [C [[K _] _]]; unfold rank in *; lia.
Qed.
Lemma pass_head n d (t : marked n) G T g :
  typed G t T g -> head (pass d t) <= Nat.max (head t) d.
Proof.
  destruct t; cbn [pass head]; intros D; try lia.
  destruct D as [a [A [B [[F U] E]]]].
  exact (finish_head _ d _ _ _ _ _ _ _ (pass_typed _ d _ _ _ _ F) (pass_typed _ d _ _ _ _ U)).
Qed.

Lemma finish_descends n k (G : telescope n) f u a b A B :
  typed G f (product a b A B) (rank a b) -> typed G u A a ->
  peak f <= k -> peak u <= k -> head f <= S k -> peak (finish (S k) f u) <= k.
Proof.
  intros F U P Q cap. destruct f as [i|c e C E|i|c e C s|v w];
    cbn [finish peak head] in *; try lia.
  destruct (rank c e =? S k) eqn:L.
  - apply Nat.eqb_eq in L; apply peak_plug; [exact P|exact Q|].
    pose proof (head_grade _ _ _ _ _ U); destruct F as [E [[K _] _]]; unfold rank in *; lia.
  - apply Nat.eqb_neq in L; cbn [peak head]; lia.
Qed.

Theorem pass_descends n k (t : marked n) : forall G T g,
  typed G t T g -> peak t <= S k -> peak (pass (S k) t) <= k.
Proof.
  induction t; intros G T g D cap; cbn [pass peak] in *; try lia.
  - destruct D as [B [[_ body] _]]; eapply IHt; eassumption.
  - destruct D as [a [A [B [[F U] E]]]].
    eapply finish_descends; [apply pass_typed, F|apply pass_typed, U| | |].
    + eapply IHt1; [exact F|lia].
    + eapply IHt2; [exact U|lia].
    + pose proof (pass_head _ (S k) _ _ _ _ F); lia.
Qed.

Lemma peak_zero_normal n (t : marked n) : peak t = 0 -> normal (subject t) = true.
Proof.
  induction t; cbn [peak normal subject]; intros P; auto.
  rewrite (IHt1 ltac:(lia)), (IHt2 ltac:(lia)).
  assert (head t1 = 0) as H by lia; destruct t1; try reflexivity; cbn [head] in H; unfold rank in H; lia.
Qed.

Theorem rounds_normal r n (t : marked n) : forall G T g, typed G t T g -> peak t <= r ->
  (typed G (rounds r t) T g * path (subject t) (subject (rounds r t)) *
   (normal (subject (rounds r t)) = true))%type.
Proof.
  revert t; induction r; intros t G T g D P; cbn [rounds].
  - exact ((D,stay _),peak_zero_normal n t ltac:(lia)).
  - destruct (IHr _ _ _ _ (pass_typed _ (S r) _ _ _ _ D) (pass_descends _ r _ _ _ _ D P)) as [[J route] N].
    exact ((J,append _ _ _ _ (pass_path _ _ _) route),N).
Defined.
