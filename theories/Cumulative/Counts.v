From Stdlib Require Import PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk.Cumulative Require Export Observation.
From PTSrk.Cumulative Require Import Canonicity Heads.

(** Polynomials over the naturals in Horner form, with explicit sums. *)
Inductive poly :=
| constant (c : nat)
| plusP (a b : poly)
| scale (a : poly).

Fixpoint eval (p : poly) (k : nat) :=
  match p with
  | constant c => c
  | plusP a b => eval a k + eval b k
  | scale a => k * eval a k
  end.

(** Multivariate Horner syntax. A monomial is a constant scaled once
    for each factor. Repeated indices give arbitrary powers. *)
Inductive polynomial (k : nat) :=
| number (c : nat)
| sum (a b : polynomial k)
| factor (v : Fin k) (a : polynomial k).
Arguments number {_} _.
Arguments sum {_} _ _.
Arguments factor {_} _ _.

Fixpoint evaluate {k} (p : polynomial k) (m : Fin k -> nat) :=
  match p with
  | number c => c
  | sum a b => evaluate a m + evaluate b m
  | factor v a => m v * evaluate a m
  end.

(** On the diagonal this reduces to the original unary syntax. *)
Fixpoint diagonal {k} (p : polynomial k) :=
  match p with
  | number c => constant c
  | sum a b => plusP (diagonal a) (diagonal b)
  | factor _ a => scale (diagonal a)
  end.

Lemma eval_diagonal {k} (p : polynomial k) m :
  evaluate p (fun _ => m) = eval (diagonal p) m.
Proof. induction p; cbn; congruence. Qed.

(** At most one local source can contribute, and it contributes once.
    k counts numerical inputs and n counts variables in the local context. *)
Record offset k n := offset_of { base : option (Fin n); amount : polynomial k }.
Arguments offset_of {_ _} _ _.
Arguments base {_ _} _.
Arguments amount {_ _} _.
Definition zero {k n} : offset k n := offset_of None (number 0).
Definition project {k n} (x : Fin n) : offset k n := offset_of (Some x) (number 0).
Definition readout {k n} (a : offset k n) m (d : Fin n -> nat) :=
  match base a with None => 0 | Some x => d x end + evaluate (amount a) m.

Definition fixed {k n} (a : offset k n) : offset k (S n) :=
  offset_of (option_map fsucc (base a)) (amount a).
Definition ignore_arg {k n} (f : offset k (S n)) : offset k n :=
  offset_of
    (match base f with
     | None => None
     | Some x => fin_match None (@Some (Fin n)) x end)
    (amount f).
Definition apply_to {k n} (f : offset k (S n)) (a : offset k n) : offset k n :=
  match base f with
  | None => offset_of None (amount f)
  | Some x => fin_match (offset_of (base a) (sum (amount a) (amount f)))
                          (fun i => offset_of (Some i) (amount f)) x
  end.

(** A zero iteration keeps the seed even when a positive iteration
    would discard it. Only the zero pattern is needed to choose the base. *)
Definition repeat_effect {k n} (v : Fin k) (live : bool)
    (f : offset k (S n)) : offset k (S n) :=
  if live then
    match base f with
    | None => f
    | Some x => fin_match (offset_of (Some fzero) (factor v (amount f))) (fun _ => f) x
    end
  else project fzero.

Lemma read_fixed {k n} (a : offset k n) m d x :
  readout (fixed a) m (fin_match x d) = readout a m d.
Proof. unfold fixed, readout. destruct (base a); reflexivity. Qed.

Lemma read_ignore {k n} (f : offset k (S n)) m d :
  readout (ignore_arg f) m d = readout f m (fin_match 0 d).
Proof.
  unfold readout, ignore_arg. destruct (base f) as [x |]; [|reflexivity].
  dependent elimination x; reflexivity.
Qed.

Lemma read_apply {k n} (f : offset k (S n)) (a : offset k n) m d :
  readout (apply_to f a) m d = readout f m (fin_match (readout a m d) d).
Proof.
  unfold readout, apply_to. destruct (base f) as [x |]; [|reflexivity].
  dependent elimination x; [cbn; lia | reflexivity].
Qed.

Definition positive (x : nat) := negb (Nat.eqb x 0).

Lemma read_repeat {k n} (v : Fin k) (f : offset k (S n)) (d : Fin n -> nat) m x :
  readout (repeat_effect v (positive (m v)) f) m (fin_match x d) =
    Nat.iter (m v) (fun y => readout f m (fin_match y d)) x.
Proof.
  destruct f as [src p]. unfold readout, repeat_effect. cbn [base amount].
  destruct (Nat.eq_dec (m v) 0) as [e | ne].
  - rewrite e. cbn. lia.
  - assert (pos : positive (m v) = true).
    { unfold positive. rewrite (proj2 (Nat.eqb_neq _ _) ne). reflexivity. }
    rewrite pos. destruct src as [y |].
    + dependent elimination y as [fzero | fsucc y].
      * change (x + m v * evaluate p m =
          Nat.iter (m v) (fun y => y + evaluate p m) x).
        clear ne pos. generalize (evaluate p m), (m v). intros a r.
        induction r as [|r ih]; [cbn; lia |].
        change (x + S r * a = Nat.iter r (fun y => y + a) x + a). lia.
      * destruct (m v); [lia | reflexivity].
    + destruct (m v); [lia | reflexivity].
Qed.

(** Iteration on a carrier of rank < j is invisible. Its coordinate
    is set to zero before choosing the pattern or reading a polynomial. *)
Definition clock i j m := if Nat.eqb i j then m else 0.
Definition visible {k} (i : Fin k -> nat) j (m : Fin k -> nat) (v : Fin k) :=
  clock (i v) j (m v).
Definition pattern {k} (mask : Fin k -> bool) (m : Fin k -> nat) :=
  forall v, mask v = positive (m v).

Module BySort (Law : SortLaw).
Module Obs := Observation.BySort Law.
Import Obs Obs.View Obs.View.Spec.
Local Existing Instance cumulative.
Local Existing Instance cumulative_total.

Definition acts j (A f : obj) (effect : nat -> nat) :=
  forall u x, extended (probe j) u A -> tracks j A u x ->
    tracks j A (f $ u) (effect x).

Lemma act_iter j A g effect a x m :
  extended (probe j) g (endo A) -> acts j A g effect ->
  extended (probe j) a A -> tracks j A a x ->
  extended (probe j) (times m g a) A /\
  tracks j A (times m g a) (Nat.iter m effect x).
Proof.
  intros tg hg ta ha. induction m as [|m [tm hm]]; [auto |].
  split; [eapply (@times_typed cumulative); eassumption | apply hg; assumption].
Qed.

Lemma numeral_step {k n} (v : Fin k) i j m mask A g (f : offset k (S n)) d :
  i v <= j -> pattern mask (visible i j m) -> extended (probe j) A (𝓤 (i v)) ->
  extended (probe j) g (endo A) ->
  acts j A g (fun x => readout f (visible i j m) (fin_match x d)) ->
  acts j A (literal (i v) (m v) $ A $ g)
    (fun x => readout (repeat_effect v (mask v) f) (visible i j m) (fin_match x d)).
Proof.
  intros ij pos hA tg ag a x ta ha. destruct (Nat.eq_dec (i v) j) as [e | ne].
  - rewrite (pos v), read_repeat.
    assert (eq : visible i j m v = m v).
    { unfold visible, clock. rewrite (proj2 (Nat.eqb_eq _ _) e). reflexivity. }
    rewrite eq.
    destruct (act_iter _ _ _ _ _ _ (m v) tg ag ta ha) as [_ h].
    eapply tracks_conv; [exact h | reflexivity |].
    symmetry. apply def_equiv_prop. exists (times (m v) g a).
    split; [apply literal_iterates | constructor].
  - eapply invisible with (r:=i v); [lia | exists A; split; [reflexivity | assumption]].
Qed.

Lemma tracks_app j T t d A B u :
  tracks j T t d -> T =ᵝ Π A B -> extended (probe j) u A ->
  tracks j (B ◁ u) (t $ u) d.
Proof. intros h a b w test. apply h. eapply more; eassumption. Qed.

Lemma fixed_act j T t d A :
  tracks j T t d -> T =ᵝ endo A -> acts j A t (fun _ => d).
Proof.
  intros h e u x hu _. pose proof (tracks_app _ _ _ _ _ _ _ h e hu) as result.
  rewrite shift_plug in result. exact result.
Qed.

Lemma act_retype j A f B g effect :
  acts j A f effect -> A =ᵝ B -> f =ᵝ g ->
  (exists r, extended (probe j) A (𝓤 r)) -> acts j B g effect.
Proof.
  intros h e q [r hA] u x hu hx. symmetry in e.
  eapply tracks_conv with (T:=A) (t:=f $ u).
  - apply h; [eapply typ_conv; eassumption | eapply tracks_conv; [exact hx | exact e | reflexivity]].
  - symmetry; assumption.
  - apply app_congr; assumption.
Qed.

Lemma ignored_endo j A : small j (endo A) ->
  forall t d, tracks j (endo A) t d.
Proof.
  intros [r [rj rv]] t d w h.
  destruct (proj1 (product_ranks j A (shift A) r rv)) as [a [lt av]].
  inversion h; subst.
  - exfalso. eapply variable_not_product. symmetry. eassumption.
  - destruct (equiv_Π_inversion _ _ _ _ H) as [_ e].
    apply (replace_equiv (fin_match u (fun i => var i))) in e.
    change (shift A ◁ u =ᵝ B ◁ u) in e. rewrite shift_plug in e.
    exact (tracks_conv _ _ _ _ _ _ (invisible j A a ltac:(lia) av (t $ u) d)
              e (rtc_refl _ _) w H1).
Qed.
End BySort.

Include BySort GroundOnly.
