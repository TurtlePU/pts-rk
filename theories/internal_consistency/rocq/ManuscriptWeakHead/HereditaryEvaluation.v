(** Qualitative active normalization for the scoped six-rule calculus.
    Hereditary substitution uses the declared grade of an introduced head.
    All reductions recorded in the result act on the fully written syntax. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Arith.Wf_nat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import DefEq AbstractRewriting.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation.

Definition result {n} (s : expr n) := {t & (path s t * (normal t = true))%type}.

Lemma append n (s t u : expr n) : path s t -> path t u -> path s u.
Proof. intros P Q; induction Q; [exact P|eapply more; eassumption]. Defined.

Lemma body_path n (A : expr n) s t : path s t -> path (abstraction A s) (abstraction A t).
Proof. intro P; induction P; [apply stay|eapply more; [exact IHP|apply at_body; assumption]]. Defined.

Lemma function_path n (s t u : expr n) : path s t -> path (application s u) (application t u).
Proof. intro P; induction P; [apply stay|eapply more; [exact IHP|apply at_function; assumption]]. Defined.

Lemma argument_path n (f s t : expr n) : path s t -> path (application f s) (application f t).
Proof. intro P; induction P; [apply stay|eapply more; [exact IHP|apply at_argument; assumption]]. Defined.

Lemma application_path n (f h u v : expr n) :
  path f h -> path u v -> path (application f u) (application h v).
Proof. intros F U; eapply append; [apply function_path; exact F|apply argument_path; exact U]. Defined.

Lemma ren_abs m n (f : Fin m -> Fin n) s : is_abs (ren f s) = is_abs s.
Proof. destruct s; reflexivity. Qed.

Lemma ren_normal m (s : expr m) : forall n (f : Fin m -> Fin n), normal (ren f s) = normal s.
Proof. induction s; intros; simpl; rewrite ?IHs1, ?IHs2, ?ren_abs; reflexivity. Qed.

Definition images {m n} k (G : telescope m) (f : Fin m -> expr n) :=
  forall i, normal (f i) = true /\ (is_abs (f i) = true -> grade G i <= k).

Lemma images_lift m n k (G : telescope m) (f : Fin m -> expr n) A a :
  images k G f -> images k (extend G A a) (lift f).
Proof.
  intros H i; dependent elimination i as [fzero|fsucc i]; simpl.
  - split; [reflexivity|discriminate].
  - rewrite ren_normal, ren_abs; apply H.
Qed.

Definition hereditary k := forall m n (s : expr m) (G : telescope m) T g
  (D : telescope n) (f : Fin m -> expr n),
  judgment G s T g -> normal s = true -> substitution G D f -> images k G f ->
  {v & (path (sub f s) v * (normal v = true) *
        (is_abs s = false -> is_abs v = true -> g <= k))%type}.

Lemma neutral_application n (f u : expr n) :
  normal f = true -> normal u = true -> is_abs f = false ->
  normal (application f u) = true.
Proof. cbn [normal]; intros -> -> ->; reflexivity. Qed.

(** If both children have finished, only a lambda head incurs a recursive
    substitution. The expected and principal product tags are recovered from
    the supplied conversion chain before the operand enters the body. *)
Lemma apply_normal n (G : telescope n) f u A B a b :
  judgment G f (product a b A B) (rank a b) -> judgment G u A a ->
  normal f = true -> normal u = true ->
  (is_abs f = true -> hereditary a) ->
  {v & (path (application f u) v * (normal v = true) *
        (is_abs v = true -> is_abs f = true))%type}.
Proof.
  intros F U NF NU recurse. destruct f as [r|c d C E|i|C s|h w].
  all: try solve [eexists; split;
    [split; [apply stay|apply neutral_application; [exact NF|exact NU|reflexivity]]|discriminate]].
  destruct (invert _ _ _ _ _ F) as [c [d [E [[_ body] products]]]].
  destruct (product_fields _ _ _ _ _ _ _ _ _ products) as [[[<- <-] domain] _].
  pose (sigma := fin_match u (@variable n)).
  assert (R : substitution (extend G C c) G sigma).
  { intro i; dependent elimination i as [fzero|fsucc i]; cbn [lookup grade sigma];
      rewrite sub_ren, sub_vars.
    - apply (convert U); exact (reverse domain).
    - apply ax_var. }
  assert (I : images c (extend G C c) sigma).
  { intro i; dependent elimination i; simpl; [split; auto|split; [reflexivity|discriminate]]. }
  destruct (recurse eq_refl _ _ _ _ _ _ _ _ body NF R I) as [v [[P V] _]].
  exists v; split; [split; [|exact V]|reflexivity].
  eapply append; [apply (more (stay _) (at_beta _ _ _))|exact P].
Defined.

Theorem hereditary_total k : hereditary k.
Proof.
  induction k as [k smaller] using (well_founded_induction_type lt_wf).
  intros m n s; revert n; induction s as [m r|m a b A IHA B IHB|m i|m A IHA s IHs|m f IHf u IHu];
    intros n G T g D h typed N R I.
  - exists (sort r); split; [split; [apply stay|reflexivity]|discriminate].
  - eexists; split; [split; [apply stay|reflexivity]|discriminate].
  - exists (h i); destruct (I i) as [N' K]; split; [split; [apply stay|exact N']|].
    destruct (invert _ _ _ _ _ typed) as [-> _]; auto.
  - destruct (invert _ _ _ _ _ typed) as [a [b [B [[_ body] E]]]].
    destruct (IHs _ _ _ _ _ _ body N (lift_substitution _ _ _ _ _ _ _ R)
                 (images_lift _ _ _ _ _ _ _ I)) as [v [[P V] _]].
    exists (abstraction (sub h A) v); split; [split; [apply body_path, P|exact V]|discriminate].
  - cbn [normal] in N; rewrite !andb_true_iff, negb_true_iff in N.
    destruct N as [[NF NU] neutral].
    destruct (invert _ _ _ _ _ typed) as [a [A [B [[F U] E]]]].
    destruct (IHf _ _ _ _ _ _ F NF R I) as [f' [[FP FN] head]].
    destruct (IHu _ _ _ _ _ _ U NU R I) as [u' [[UP UN] _]].
    pose (F' := replay _ _ _ FP _ _ _ (substitute_judgment _ _ _ _ _ F _ _ _ R)).
    pose (U' := replay _ _ _ UP _ _ _ (substitute_judgment _ _ _ _ _ U _ _ _ R)).
    specialize (head neutral).
    assert (below : is_abs f' = true -> hereditary a).
    { intro L; apply smaller; specialize (head L); unfold rank in head; lia. }
    destruct (apply_normal _ _ _ _ _ _ _ _ F' U' FN UN below) as [v [[P V] exposed]].
    exists v; split; [split; [|exact V]|].
    + eapply append; [apply application_path; eassumption|exact P].
    + intros _ L; specialize (head (exposed L)); unfold rank in head; lia.
Defined.

Theorem normalize n (s : expr n) : forall G T g, judgment G s T g -> result s.
Proof.
  induction s as [n r|n a b A IHA B IHB|n i|n A IHA s IHs|n f IHf u IHu];
    intros G T g D.
  - exists (sort r); split; [apply stay|reflexivity].
  - exists (product a b A B); split; [apply stay|reflexivity].
  - exists (variable i); split; [apply stay|reflexivity].
  - destruct (invert _ _ _ _ _ D) as [a [b [B [[_ body] _]]]].
    destruct (IHs _ _ _ body) as [s' [P N]].
    exists (abstraction A s'); split; [apply body_path; exact P|exact N].
  - destruct (invert _ _ _ _ _ D) as [a [A [B [[F U] _]]]].
    destruct (IHf _ _ _ F) as [f' [FP FN]], (IHu _ _ _ U) as [u' [UP UN]].
    destruct (apply_normal _ _ _ _ _ _ _ _ (replay _ _ _ FP _ _ _ F)
      (replay _ _ _ UP _ _ _ U) FN UN (fun _ => hereditary_total a)) as [v [[P V] _]].
    exists v; split; [eapply append; [apply application_path; eassumption|exact P]|exact V].
Defined.

Theorem fresh_type_empty (s : expr 1) : judgment probe_context s X 0 -> False.
Proof.
  intro D; destruct (normalize _ _ _ _ _ D) as [v [P V]].
  eapply probe_cannot_stop; [exact P|exact D|apply normal_stops, V].
Qed.

Definition bottom : expr 0 := product 0 0 (sort 0) X.

Theorem closed_bottom_empty (s : expr 0) : judgment empty s bottom (rank 0 0) -> False.
Proof.
  intro D; apply (fresh_type_empty (application (ren fsucc s) X)).
  change (judgment probe_context (application (ren fsucc s) X)
    (single (variable fzero) X) 0).
  eapply elim_app; [exact (weaken _ _ _ _ _ (sort 0) 0 D)|exact (ax_var probe_context fzero)].
Qed.

Print Assumptions substitute_judgment.
Print Assumptions preserve.
Print Assumptions terminal.
Print Assumptions hereditary_total.
Print Assumptions normalize.
Print Assumptions closed_bottom_empty.
