From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Reduction Congruence AbstractRewriting DefEq Typing Ranks.
From PTSrk.ExplicitPTS Require Import TheoremFile.
From PTSrk.MM0Compiler.Explicit Require Import Sharing Wire.

(** The binary word is stored least significant digit at the outermost node.
    Only [one] is a leading digit. The zero-edge case has no word. *)
Inductive binary := one | digit (odd : bool) (rest : binary).
Fixpoint value b := match b with one => 1 | digit odd r =>
  (if odd then S else fun x => x) (value r + value r) end.
Fixpoint depth b := match b with one => 0 | digit _ r => S (depth r) end.

Local Abbreviation i0 := fzero.
Local Abbreviation i1 := (fsucc i0).
Local Abbreviation i2 := (fsucc i1).
Local Abbreviation i3 := (fsucc i2).
Local Abbreviation i4 := (fsucc i3).
Local Abbreviation i5 := (fsucc i4).

Definition twice {n} (g x : Term nat n) := g $ (g $ x).
Definition raise_power {n} (a s : Fin n) (odd : bool) : Term nat n :=
  let t := twice (var i1) (var i0) in
  lam (arr (var a) (var a)) (lam (var (fsucc a))
      (if odd then var (fsucc (fsucc s)) $ t else t)).
Fixpoint power b {n} (a s : Fin n) : Term nat n :=
  match b with one => var s | digit odd r => raise_power a s odd $ power r a s end.
Fixpoint walk {n} k (s x : Term nat n) :=
  match k with 0 => x | S j => s $ walk j s x end.
Lemma walk_add {n} p q (s x : Term nat n) : walk (p+q) s x = walk p s (walk q s x).
Proof. induction p; cbn; congruence. Qed.
Lemma raise_beta {n} (a s : Fin n) odd (f x : Term nat n) :
  raise_power a s odd $ f $ x ↠ᵝ (if odd then var s $ twice f x else twice f x).
Proof.
  destruct odd; eapply rtc_step; [apply step_app_left, step_beta| |apply step_app_left, step_beta|];
    eapply rtc_step; [apply step_beta| |apply step_beta|].
  - change (var s $ twice (shift f ◁ x) x ↠ᵝ var s $ twice f x). now rewrite cancel.
  - change (twice (shift f ◁ x) x ↠ᵝ twice f x). now rewrite cancel.
Qed.
Lemma reduce_operand {n} f (x y : Term nat n) : x ↠ᵝ y -> f $ x ↠ᵝ f $ y.
Proof. intro H. apply (app_cong_par nat (fun n => RTC (step nat n))); [reflexivity|exact H]. Qed.
Theorem power_reduces b {n} (a s : Fin n) x :
  power b a s $ x ↠ᵝ walk (value b) (var s) x.
Proof.
  revert x; induction b as [|odd r IH]; intro x; [reflexivity|].
  cbn [power value]. eapply rtc_trans; [apply raise_beta|].
  destruct odd; cbn [walk]; rewrite walk_add; [apply reduce_operand|].
  all: unfold twice; eapply rtc_trans; [apply reduce_operand, IH | apply IH].
Qed.

Definition action {n} (a p s : Fin n) : Term nat n :=
  Π (var a) (arr (var (fsucc p) $ var i0) (var (fsucc p) $ (var (fsucc s) $ var i0))).
Definition enclose (bind : forall n, Term nat n -> Term nat (S n) -> Term nat n)
    (body : Term nat 6) : Term nat 0 :=
  bind _ (𝓤 1) (bind _ (arr (var i0) (𝓤 2)) (bind _ (arr (var i1) (var i1))
  (bind _ (action i2 i1 i0) (bind _ (var i3) (bind _ (var i3 $ var i0) body))))).
Definition endpoint (b : option binary) : Term nat 6 :=
  match b with None => var i1 | Some p => power p i5 i3 $ var i1 end.
Definition claim b := enclose (@Π nat) (var i4 $ endpoint b).
Definition input := ε & 𝓤 1 & arr (var i0) (𝓤 2) & arr (var i1) (var i1)
                   & action i2 i1 i0 & var i3 & (var i3 $ var i0).

Lemma call {n} (G : Ctx nat n) A B f x :
  G ⊢ f ⇐ arr A B -> G ⊢ x ⇐ A -> G ⊢ f $ x ⇐ B.
Proof. intros F X. rewrite <- (cancel B x). eapply typ_app; eassumption. Qed.
Ltac lookup := lazymatch goal with |- ?G ⊢ var ?i ⇐ _ => exact (@typ_var nat RankSorts _ G i) end.
Lemma raise_type odd :
  input ⊢ raise_power i5 i3 odd ⇐ arr (arr (var i5) (var i5)) (arr (var i5) (var i5)).
Proof.
  destruct odd; unfold raise_power; apply typ_λ with (ℓ:=2).
  all: try solve [unfold arr; eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=1);
      [lookup | change (input & var i5 ⊢ var (fsucc i5) ⇐ 𝓤 1); lookup | reflexivity]].
  all: apply typ_λ with (ℓ:=1); [lookup|]; unfold twice;
       repeat first [lookup | eapply call with (A:=var (fsucc (fsucc i5)))].
Qed.
Lemma power_type b : input ⊢ power b i5 i3 ⇐ arr (var i5) (var i5).
Proof. induction b; cbn; [lookup|eapply call; [apply raise_type|assumption]]. Qed.
Lemma endpoint_type b : input ⊢ endpoint b ⇐ var i5.
Proof. destruct b; cbn [endpoint]; [eapply call; [apply power_type|]|]; lookup. Qed.
Definition subject_index k : Term nat 6 := walk k (var i3) (var i1).
Fixpoint induction_body k : Term nat 6 :=
  match k with 0 => var i0 | S j => var i2 $ subject_index j $ induction_body j end.
Lemma index_type k : input ⊢ subject_index k ⇐ var i5.
Proof. induction k; [change (input ⊢ var i1 ⇐ var i5); lookup |eapply call with (A:=var i5); [lookup|exact IHk]]. Qed.
Lemma body_type k : input ⊢ induction_body k ⇐ var i4 $ subject_index k.
Proof.
  induction k; [exact (@typ_var nat RankSorts _ input i0)|]. cbn [induction_body]. eapply call; [|exact IHk].
  pose proof (@typ_app nat RankSorts _ input (var i2) _ (subject_index k) _
              (@typ_var nat RankSorts _ input i2) (index_type k)) as H.
  cbn in H. exact H.
Qed.
Lemma in_context b : input ⊢ induction_body (match b with None => 0 | Some p => value p end)
                       ⇐ var i4 $ endpoint b.
Proof.
  destruct b as [p|]; [|apply body_type].
  eapply typ_conv; [apply body_type|eapply call; [lookup|apply endpoint_type]|].
  apply def_equiv_prop. eexists. split; [reflexivity|].
  apply reduce_operand, power_reduces.
Qed.

Lemma close_typing t T : input ⊢ t ⇐ T -> ε ⊢ enclose (@lam nat) t ⇐ enclose (@Π nat) T.
Proof.
  intro H. unfold enclose. apply typ_λ with (ℓ:=0); [constructor; reflexivity|].
  apply typ_λ with (ℓ:=2); [eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=0); [lookup|constructor; reflexivity|reflexivity]|].
  apply typ_λ with (ℓ:=2); [eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=1); [lookup|exact (@typ_var nat RankSorts _ _ i2)|reflexivity]|].
  apply typ_λ with (ℓ:=3).
  - eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=3); [lookup| |reflexivity].
    eapply typ_Π with (ℓₜ:=2) (ℓᵤ:=2); [| |reflexivity].
    + eapply call; [lookup|lookup].
    + cbn. eapply call; [lookup|]. eapply call; lookup.
  - apply typ_λ with (ℓ:=1); [lookup|]. apply typ_λ with (ℓ:=2); [eapply call; lookup|exact H].
Qed.
Theorem public_typing b : ε ⊢ enclose (@lam nat)
  (induction_body (match b with None => 0 | Some p => value p end)) ⇐ claim b.
Proof. apply close_typing, in_context. Qed.
Theorem explicit_inhabitant b : exists c, checked_file (entry empty_file c (claim b)).
Proof. destruct (one_entry _ _ (public_typing b)) as [c [e [C _]]]; now exists c. Qed.

(** Raw classifiers from the public reconstruction. All of these local
    indices and universe ranks fit in one byte at every digit depth. *)
Definition bytes b := Wire.size (fun _ => 1) (Wire.raw (claim b)).
Fixpoint extra b := match b with one => 0 | digit odd r => (if odd then 21 else 18) + extra r end.
Lemma power_bytes b : Wire.size (fun _ => 1) (Wire.raw (power b i5 i3 : Term nat 6)) = 2 + extra b.
Proof. induction b as [|[] r IH]; [reflexivity| |]; cbn [power extra];
  cbn [Wire.raw Wire.size fold_right]; rewrite ?Wire.size_app in *; cbn in *; lia. Qed.
Theorem classifier_bytes b : bytes b = match b with None => 47 | Some p => 50 + extra p end.
Proof.
  destruct b as [p|]; [|reflexivity].
  change (46 + Wire.size (fun _ => 1) (Wire.raw (power p i5 i3 : Term nat 6) ++
    tag 1 :: number 1 :: nil) = 50 + extra p).
  rewrite Wire.size_app, power_bytes. cbn. lia.
Qed.

Print Assumptions power_reduces.
Print Assumptions public_typing.
Print Assumptions explicit_inhabitant.
Print Assumptions classifier_bytes.

Theorem digit_bounds b : 2^(depth b) <= value b < 2^(S (depth b)) /\
  18*depth b <= extra b <= 21*depth b.
Proof. induction b as [|[] b IH]; cbn in *; lia. Qed.
Print Assumptions digit_bounds.

(** Field counts of the binary emitter. A digit writes the previous action
    proof once, the previous power proof once, and two literal copies of the
    old power in its last application annotation. The enclosing six lambda
    annotations, the two final applications and the statement contain nine
    copies of the final power. Only the two fixed helper records are cited. *)
Record lengths := counts { literal : nat; formation : nat; evidence : nat;
                           even_used : bool; odd_used : bool }.
Fixpoint fields b := match b with
  | one => counts 2 2 2 false false
  | digit odd r => let c := fields r in
    counts (literal c + if odd then 21 else 18) (formation c + if odd then 50 else 43)
      (evidence c + formation c + 2*literal c + if odd then 382 else 367)
      (orb (negb odd) (even_used c)) (orb odd (odd_used c)) end.
Definition file_bytes b := 37 + match b with None => 252 | Some p => let c := fields p in
  288 + 9*literal c + evidence c + (if even_used c then 1095 else 0) +
  (if odd_used c then 1202 else 0) end.
Lemma field_bounds b : let c := fields b in let d := depth b in
  literal c <= 2+21*d /\ formation c <= 2+50*d /\ evidence c <= 2+388*d+46*d*d.
Proof. induction b as [|[] b IH]; cbn [fields depth literal formation evidence] in *; intuition nia. Qed.
Lemma quadratic_depth d : d+1 <= 2^d /\ d*d <= 2*2^d.
Proof. induction d; cbn in *; nia. Qed.
Theorem compact_budget b : let d := depth b in
  file_bytes (Some b) <= 2642 + 577*d + 46*d*d /\
  file_bytes (Some b) + 95*d <= 2642 + 764*value b.
Proof.
  pose proof (field_bounds b) as [F [D E]]. pose proof (quadratic_depth (depth b)) as [L Q].
  pose proof (digit_bounds b) as [[V _] _]. unfold file_bytes.
  destruct (even_used (fields b)), (odd_used (fields b)); cbn zeta in *; nia.
Qed.
Definition public_fields b := Wire.raw (claim b).
Definition short (f : field) := match f with tag _ => True | number x => x<128 end.
Lemma short_power b : Forall short (Wire.raw (power b i5 i3 : Term nat 6)).
Proof.
  induction b as [|odd r IH]; [repeat constructor; cbv; lia|]. cbn [power Wire.raw].
  constructor; [exact I|]. apply Forall_app. split; [destruct odd; repeat constructor; cbv; lia|exact IH].
Qed.
Lemma short_claim b : Forall short (public_fields b).
Proof.
  destruct b as [p|]; unfold public_fields, claim, enclose; cbn [endpoint Wire.raw].
  all: repeat first [apply Forall_app; split | apply short_power | constructor | cbv; lia].
Qed.
Theorem canonical_classifier_size b w : (forall i, i<128 -> w i = 1) ->
  Wire.size w (public_fields b) = match b with None => 47 | Some p => 50+extra p end.
Proof.
  intro W. rewrite <- classifier_bytes. change (Wire.size w (public_fields b) = Wire.size (fun _ => 1) (public_fields b)).
  induction (short_claim b) as [|[t|i] rest S IH]; cbn [Wire.size fold_right]; rewrite ?IH; auto.
Qed.
Print Assumptions canonical_classifier_size.
Print Assumptions compact_budget.

(** The finite tuple implementation supplies one continuation per vertex.
    Here a family indexed by I denotes the same tuple. At the final vertex
    the implementation takes [s i = i] and the identity as its next edge. *)
Fixpoint iterate {T : Type} k (f : T -> T) (x : T) : T :=
  match k with 0 => x | S j => f (iterate j f x) end.
Lemma map_iterate {T U : Type} (f : T -> T) (g : U -> U) (map : T -> U) :
  (forall x, g (map x) = map (f x)) -> forall k x, iterate k g (map x) = map (iterate k f x).
Proof. intros H k; induction k; cbn; intros; [reflexivity|now rewrite IHk,H]. Qed.
Section Model.
  Context {I : Type} (s : I -> I) (A : I -> Type) (edge : forall i, A i -> A (s i)).
  Definition selector := (I -> Type) -> Type.
  Definition at_index (i : I) : selector := fun T => T i.
  Definition next (u : selector) : selector := fun T => u (fun i => T (s i)).
  Definition lifted (u : selector) := forall T : I -> Type, (forall i, A i -> T i) -> u T.
  Definition give i (a : A i) : lifted (at_index i) := fun T m => m i a.
  Definition advance u (p : lifted u) : lifted (next u) :=
    fun T m => p (fun i => T (s i)) (fun i a => m (s i) (edge i a)).

  (** Any inhabitant of the iterator theorem yields the original conclusion
      for every interpretation. No source proof is given to the adapter. *)
  Theorem specialize k (i : I) (a : A i)
      (q : forall (X : Type) (P : X -> Type) (f : X -> X),
        (forall x, P x -> P (f x)) -> forall x, P x -> P (iterate k f x)) :
      A (iterate k s i).
  Proof.
    pose proof (q selector lifted next advance (at_index i) (give i a)) as H.
    rewrite (map_iterate s next at_index (fun _ => eq_refl)) in H.
    exact (H A (fun _ x => x)).
  Defined.

  (** The concrete iterator also preserves the proof value at every step. *)
  Definition lift_pair (w : sigT A) : sigT lifted :=
    match w with existT _ i a => existT _ (at_index i) (give i a) end.
  Definition edge_pair (w : sigT A) :=
    match w with existT _ i a => existT A (s i) (edge i a) end.
  Definition advance_pair (w : sigT lifted) :=
    match w with existT _ u p => existT lifted (next u) (advance u p) end.
  Theorem preserves_realizers k w :
    iterate k advance_pair (lift_pair w) = lift_pair (iterate k edge_pair w).
  Proof. apply map_iterate. intros [i a]. reflexivity. Qed.
End Model.
Print Assumptions specialize.
Print Assumptions preserves_realizers.
