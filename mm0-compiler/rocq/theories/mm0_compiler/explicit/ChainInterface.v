From Stdlib Require Import List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Ranks AbstractRewriting Reduction DefEq.
From PTSrk.ExplicitPTS Require Import Paths TheoremFile.
From PTSrk.MM0Compiler.Explicit Require Import Sharing Wire Chain.

(** β-reduction cannot inspect a rank. Thus even a one-word rank of
    arbitrary magnitude cannot encode an iterator's behaviour under β. *)
Fixpoint unrank {n} (t : Term nat n) : Term nat n :=
  match t with 𝓤 _ => 𝓤 0 | var i => var i | Π a b => Π (unrank a) (unrank b)
  | lam a b => lam (unrank a) (unrank b) | app f x => app (unrank f) (unrank x) end.
Lemma unrank_rename {m n} (f : Fin m -> Fin n) t :
  unrank (rename f t) = rename f (unrank t).
Proof. revert n f. induction t; cbn; intros; f_equal; auto. Qed.
Lemma unrank_replace {m n} (f : Fin m -> Term nat n) t :
  unrank (replace f t) = replace (fun i => unrank (f i)) (unrank t).
Proof.
  revert n f. induction t; cbn; intros; try reflexivity; rewrite ?IHt1, ?IHt2; f_equal.
  all: apply replace_ext; intro i; dependent elimination i; [reflexivity|apply unrank_rename].
Qed.
Lemma unrank_subst {n} (b : Term nat (S n)) x : unrank (b ◁ x) = unrank b ◁ unrank x.
Proof. unfold subst. rewrite unrank_replace. apply replace_ext. intro i. dependent elimination i; reflexivity. Qed.
Lemma unrank_step {n} (t u : Term nat n) : t →ᵝ u -> unrank t →ᵝ unrank u.
Proof. induction 1; cbn; try (constructor; assumption). rewrite unrank_subst. constructor. Qed.
Lemma unrank_equiv {n} (t u : Term nat n) : t =ᵝ u -> unrank t =ᵝ unrank u.
Proof. intros H. induction H as [x|x y z S R IH]; [reflexivity|].
  eapply rtc_step with (y:=unrank y); [destruct S; [apply forward|apply backwards]; now apply unrank_step|exact IH]. Qed.

Fixpoint variables n : list (Fin n) := match n with 0 => nil
  | S k => fzero :: map fsucc (variables k) end.
Lemma variables_all {n} (i : Fin n) : In i (variables n).
Proof. induction i; cbn; [auto|right; now apply in_map]. Qed.
Definition pairs {A B C} (f : A -> B -> C) (xs : list A) (ys : list B) :=
  flat_map (fun x => map (f x) ys) xs.
Lemma in_pairs {A B C} (f : A -> B -> C) x y xs ys :
  In x xs -> In y ys -> In (f x y) (pairs f xs ys).
Proof. intros X Y; apply in_flat_map; exists x; split; [exact X|now apply in_map]. Qed.
Fixpoint shapes (budget n : nat) : list (Term nat n) :=
  match budget with 0 => nil | S k =>
    let small := shapes k n in let under := shapes k (S n) in
    𝓤 0 :: (map (@var nat n) (variables n) ++ pairs (@app nat n) small small ++
            pairs (@lam nat n) small under ++ pairs (@Π nat n) small under)
  end.
Lemma shapes_cover {n} (t : Term nat n) budget : tokens t <= budget -> In (unrank t) (shapes budget n).
Proof.
  revert n t. induction budget as [|k IH]; intros n t H; destruct t; cbn [tokens] in H; try lia;
    cbn [unrank shapes]; [now left| | | |]; right; repeat rewrite in_app_iff;
    first [left; apply in_map, variables_all | right; right; right; apply in_pairs; apply IH; lia
          | right; right; left; apply in_pairs; apply IH; lia | right; left; apply in_pairs; apply IH; lia].
Qed.

Definition straight k := enclose (@Π nat) (var (fsucc (fsucc (fsucc (fsucc fzero)))) $ subject_index k).
Lemma reduce_body {n} (A : Term nat n) t u : t ↠ᵝ u -> Π A t ↠ᵝ Π A u.
Proof. intro H. induction H as [x|x y z S R IH]; [reflexivity|].
  eapply rtc_step with (y:=Π A y); [now apply step_pi_right|exact IH]. Qed.
Theorem public_normal_form b : claim b ↠ᵝ straight (match b with None => 0 | Some p => value p end).
Proof. destruct b as [p|]; [|reflexivity]. unfold claim, straight, enclose.
  do 6 apply reduce_body. apply reduce_operand, power_reduces. Qed.
Fixpoint lambda_free {n} (t : Term nat n) : bool :=
  match t with lam _ _ => false | app f x => andb (lambda_free f) (lambda_free x)
  | Π a b => andb (lambda_free a) (lambda_free b) | _ => true end.
Lemma free_stays {n} (t u : Term nat n) : t →ᵝ u -> lambda_free t = false.
Proof. induction 1; cbn; rewrite ?IHstep, ?Bool.andb_false_r; reflexivity. Qed.
Lemma free_normal {n} (t u : Term nat n) : lambda_free t = true -> t ↠ᵝ u -> t = u.
Proof. intros F H; inversion H; [reflexivity|]. apply free_stays in H0; congruence. Qed.
Lemma ordinary_index k : lambda_free (unrank (subject_index k)) = true /\
  tokens (unrank (subject_index k)) = 1+2*k.
Proof. unfold subject_index. induction k as [|k [F T]]; cbn in *; [auto|split; [exact F|lia]]. Qed.
Lemma straight_distinct i j : unrank (straight i) =ᵝ unrank (straight j) -> i=j.
Proof.
  intro H. apply def_equiv_prop in H as [u [L R]].
  apply free_normal in L, R; try (apply (proj1 (ordinary_index _))).
  assert (E : tokens (unrank (straight i)) = tokens (unrank (straight j))) by congruence.
  change (30 + tokens (unrank (subject_index i)) = 30 + tokens (unrank (subject_index j))) in E.
  rewrite !(proj2 (ordinary_index _)) in E. lia.
Qed.

(** This counting argument allows arbitrary ranks, binders and redexes in
    each alternative closed statement. *)
Lemma separated_unbounded (T C : nat -> Term nat 0) :
  (forall i j, unrank (T i) =ᵝ unrank (T j) -> i=j) ->
  (forall k, C k =ᵝ T k) -> forall B, ~(forall k, tokens (C k) <= B).
Proof.
  intros apart represents B bound. set (pool := shapes B 0).
  set (keys := seq 0 (S (length pool))).
  set (terms := map (fun k => unrank (C k)) keys).
  assert (inj : forall i j, unrank (C i) = unrank (C j) -> i = j).
  { intros i j E. apply apart. transitivity (unrank (C i)).
    - symmetry. apply unrank_equiv, represents.
    - rewrite E. apply unrank_equiv, represents. }
  assert (nodup : NoDup terms).
  { unfold terms. assert (L : NoDup keys) by apply seq_NoDup.
    induction L; cbn; constructor; [|assumption]. intro member. apply in_map_iff in member as [j [E J]].
    apply inj in E. subst. contradiction. }
  assert (incl terms pool).
  { intros t H. apply in_map_iff in H as [i [<- _]]. apply shapes_cover, bound. }
  pose proof (NoDup_incl_length nodup H) as K. unfold terms, keys in K.
  rewrite length_map, length_seq in K. lia.
Qed.
Theorem no_uniform_bound (C : nat -> Term nat 0) :
  (forall k, C k =ᵝ straight k) -> forall B, ~(forall k, tokens (C k) <= B).
Proof. apply separated_unbounded, straight_distinct. Qed.
Print Assumptions public_normal_form.
Print Assumptions no_uniform_bound.

(** The original nonbinding export quantifies, in file order, over the
    carrier, its proof family, all atom symbols, the seed and each rule.
    [v] weakens the original atom names under successive rule binders. *)
Fixpoint rule_telescope {d} (rest : list (Fin d)) {n} (v : Fin d -> Fin n)
    (p : Fin n) (a : Fin d) : Term nat n :=
  match rest with
  | nil => var p $ var (v a)
  | b::tl => Π (arr (var p $ var (v a)) (var p $ var (v b)))
               (rule_telescope tl (fun x => fsucc (v x)) (fsucc p) b)
  end.
Fixpoint atom_telescope k {n} (w p a : Fin n) (latest : list (Fin n)) : Term nat n :=
  match k with
  | 0 => Π (var p $ var a) (rule_telescope (rev latest) fsucc (fsucc p) a)
  | S j => Π (var w) (atom_telescope j (fsucc w) (fsucc p) (fsucc a)
                                       (fzero :: map fsucc latest))
  end.
Definition original_model k : Term nat 0 :=
  Π (𝓤 0) (Π (arr (var fzero) (𝓤 0)) (Π (var (fsucc fzero))
    (atom_telescope k (fsucc (fsucc fzero)) (fsucc fzero) fzero nil))).
Definition original_fields k := Wire.raw (original_model k).

(** The literal proof returns the seed at zero and passes the current
    witness to each bound edge exactly once, in declaration order. *)
Fixpoint rule_witness {d} (rest : list (Fin d)) {n} (v : Fin d -> Fin n)
    (p : Fin n) (a : Fin d) (z : Term nat n) : Term nat n :=
  match rest with
  | nil => z
  | b::tl => lam (arr (var p $ var (v a)) (var p $ var (v b)))
    (rule_witness tl (fun x => fsucc (v x)) (fsucc p) b (var fzero $ shift z))
  end.
Fixpoint atom_witness k {n} (w p a : Fin n) (latest : list (Fin n)) : Term nat n :=
  match k with
  | 0 => lam (var p $ var a) (rule_witness (rev latest) fsucc (fsucc p) a (var fzero))
  | S j => lam (var w) (atom_witness j (fsucc w) (fsucc p) (fsucc a)
                                      (fzero :: map fsucc latest))
  end.
Definition original_witness k : Term nat 0 :=
  lam (𝓤 0) (lam (arr (var fzero) (𝓤 0)) (lam (var (fsucc fzero))
    (atom_witness k (fsucc (fsucc fzero)) (fsucc fzero) fzero nil))).
Definition original_subject k := Wire.raw (original_witness k).

Lemma rule_typed {d} rest {n} (v : Fin d -> Fin n) p a z (G : Ctx nat n) :
  (forall j, In j (a::rest) -> G ⊢ var p $ var (v j) ⇐ 𝓤 0) ->
  G ⊢ z ⇐ var p $ var (v a) ->
  G ⊢ rule_witness rest v p a z ⇐ rule_telescope rest v p a.
Proof.
  revert n v p a z G. induction rest as [|b tl IH]; intros n v p a z G types seed; [exact seed|].
  set (A := var p $ var (v a) : Term nat n). set (B := var p $ var (v b) : Term nat n).
  assert (TA : G ⊢ A ⇐ 𝓤 0) by (apply types; now left).
  assert (TB : G ⊢ B ⇐ 𝓤 0) by (apply types; right; now left).
  cbn [rule_witness rule_telescope]. fold A B. apply typ_λ with (ℓ:=1).
  - unfold arr. eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0);
      [exact TA|exact (weakening RankSorts _ _ A TB)|reflexivity].
  - apply IH.
    + intros j H. exact (weakening RankSorts _ _ (arr A B) (types j (or_intror H))).
    + eapply Chain.call with (A:=shift A);
        [exact (@typ_var nat RankSorts _ (G & arr A B) fzero)|exact (weakening RankSorts _ _ (arr A B) seed)].
Qed.
Lemma atom_typed k {n} (w p a : Fin n) latest (G : Ctx nat n) :
  G ⊢ var w ⇐ 𝓤 0 -> G ⊢ var p ⇐ arr (var w) (𝓤 0) ->
  (forall x, In x (a::latest) -> G ⊢ var x ⇐ var w) ->
  G ⊢ atom_witness k w p a latest ⇐ atom_telescope k w p a latest.
Proof.
  revert n w p a latest G. induction k as [|k IH]; intros n w p a latest G W P V.
  - cbn [atom_witness atom_telescope]. set (A := var p $ var a : Term nat n).
    apply typ_λ with (ℓ:=0); [eapply Chain.call; [exact P|apply V; now left]|].
    apply rule_typed.
    + intros j J. apply (weakening RankSorts (var p $ var j) (𝓤 0) A).
      eapply Chain.call; [exact P|]. apply V. destruct J as [J|J]; [now left|right; now apply in_rev].
    + exact (@typ_var nat RankSorts _ (G & A) fzero).
  - cbn [atom_witness atom_telescope]. apply typ_λ with (ℓ:=0); [exact W|]. apply IH.
    + exact (weakening RankSorts _ _ (var w) W).
    + exact (weakening RankSorts _ _ (var w) P).
    + intros x [<-|[<-|H]].
      * exact (weakening RankSorts _ _ (var w) (V _ (or_introl eq_refl))).
      * exact (@typ_var nat RankSorts _ (G & var w) fzero).
      * apply in_map_iff in H as [y [<- Y]]. exact (weakening RankSorts _ _ (var w) (V _ (or_intror Y))).
Qed.
Theorem original_typing k : ε ⊢ original_witness k ⇐ original_model k.
Proof.
  unfold original_witness, original_model. apply typ_λ with (ℓ:=0); [constructor; reflexivity|].
  apply typ_λ with (ℓ:=1).
  - eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0); [exact (@typ_var nat RankSorts _ _ fzero)|constructor; reflexivity|reflexivity].
  - apply typ_λ with (ℓ:=0); [exact (@typ_var nat RankSorts _ _ (fsucc fzero))|].
    apply atom_typed; [exact (@typ_var nat RankSorts _ _ (fsucc (fsucc fzero)))|
      exact (@typ_var nat RankSorts _ _ (fsucc fzero))|].
    intros x [<-|[]]. exact (@typ_var nat RankSorts _ _ fzero).
Qed.
Print Assumptions original_typing.
Corollary original_explicit k : exists c e,
  checked_file (entry empty_file c (original_model k)) /\
  expand ε c (fun i => i) = Some e /\ Judgment.erase e = original_witness k.
Proof. apply one_entry, original_typing. Qed.
Print Assumptions original_explicit.

Lemma rule_shape {d} rest {n} v p a : let t := unrank (@rule_telescope d rest n v p a) in
  lambda_free t = true /\ Wire.products t = length rest.
Proof.
  revert n v p a. induction rest as [|b tl IH]; intros n v p a; cbn zeta; [split; reflexivity|].
  cbn [rule_telescope unrank lambda_free Wire.products length arr shift rename].
  destruct (IH _ (fun x => fsucc (v x)) (fsucc p) b) as [F L]. rewrite F,L. auto.
Qed.
Lemma atom_shape k {n} (w p a : Fin n) latest : let t := unrank (atom_telescope k w p a latest) in
  lambda_free t = true /\ Wire.products t = 2*k + S (length latest).
Proof.
  revert n w p a latest. induction k as [|k IH]; intros n w p a latest; cbn zeta.
  - cbn [atom_telescope unrank lambda_free Wire.products].
    destruct (rule_shape (rev latest) fsucc (fsucc p) a) as [F L]. rewrite F,L,length_rev. auto.
  - cbn [atom_telescope unrank lambda_free Wire.products].
    destruct (IH _ (fsucc w) (fsucc p) (fsucc a) (fzero :: map fsucc latest)) as [F L].
    rewrite F,L. cbn [length]. rewrite length_map. split; [reflexivity|lia].
Qed.
Lemma original_shape k : lambda_free (unrank (original_model k)) = true /\
  Wire.products (unrank (original_model k)) = 2*k+4.
Proof.
  unfold original_model. cbn [unrank lambda_free Wire.products arr shift rename].
  destruct (@atom_shape k 3 (fsucc (fsucc fzero)) (fsucc fzero) fzero nil) as [F L].
  rewrite F,L. cbn [length]. split; [reflexivity|lia].
Qed.
Theorem no_uniform_original (C : nat -> Term nat 0) :
  (forall k, C k =ᵝ original_model k) -> forall B, ~(forall k, tokens (C k) <= B).
Proof.
  apply separated_unbounded. intros i j E. apply def_equiv_prop in E as [u [L R]].
  apply free_normal in L, R; try apply (proj1 (original_shape _)).
  assert (Wire.products (unrank (original_model i)) = Wire.products (unrank (original_model j))) by congruence.
  rewrite !(proj2 (original_shape _)) in H. lia.
Qed.
Print Assumptions no_uniform_original.

(** A source Horn counterinterpretation after removing link j. *)
Theorem every_edge_needed k j : j<k -> exists A : nat -> Prop,
  A 0 /\ (forall i, i<k -> i<>j -> A i -> A (S i)) /\ ~A k.
Proof. intro H. exists (fun i => i<=j). cbn. repeat split; intros; lia. Qed.
Print Assumptions every_edge_needed.
