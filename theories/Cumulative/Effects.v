From Stdlib Require Import PeanoNat Lia.
From PTSrk.Cumulative Require Export Counts.
From PTSrk.Cumulative Require Import Canonicity Heads.

Module BySort (Law : SortLaw).
Module Count := Counts.BySort Law.
Import Count Count.Obs Count.Obs.View.Spec.
Local Existing Instance cumulative.
Local Existing Instance cumulative_total.

Lemma known_small j T r : r <= j -> extended (probe j) T (𝓤 r) -> small j T.
Proof. intros a b. exists r; split; [assumption | exists T; split; [reflexivity | assumption]]. Qed.

Lemma test_lambda j A B t d r :
  extended (probe j) A (𝓤 r) ->
  (forall u, extended (probe j) u A -> tracks j (B ◁ u) (t $ u) d) ->
  tracks j (Π A B) t d.
Proof.
  intros a check w test. inversion test; subst.
  - exfalso. eapply variable_not_product; symmetry; eassumption.
  - destruct (equiv_Π_inversion _ _ _ _ H) as [dom cod].
    assert (hu : extended (probe j) u A) by
      (eapply typ_conv; [exact H0 | exact a | symmetry; exact dom]).
    exact (tracks_conv _ _ _ _ _ _ (check u hu) (replace_equiv _ _ _ cod)
      (rtc_refl _ _) w H1).
Qed.

Lemma family_open (A : obj) : church_family (var fzero) ◁ A = endo (endo A).
Proof.
  unfold church_family, endo, arrow, shift, subst. cbn.
  rewrite rename_comp, rename_comp. reflexivity.
Qed.

Lemma ignored_numeral j i : small j (numeral_type i) ->
  forall t d, tracks j (numeral_type i) t d.
Proof.
  intros [r [rj h]] t d. eapply test_lambda with (r:=0); [apply typ_𝓤; apply Law.ground |].
  intros A ha. destruct (proj2 (product_ranks j _ _ r h) A ha) as [b [br hb]].
  rewrite family_open in hb |- *. apply ignored_endo. exists b. split; [lia | exact hb].
Qed.

Definition result ar n := (offset ar n * offset ar (S n))%type.
(** Use the first component as a value and the second as a step.
    A term can be observed at either interface by different callers. *)
Definition predicts {ar n} j (k : Fin ar -> nat) (d : Fin n -> nat) (t T : obj) (p : result ar n) :=
  (small j T -> tracks j T t (readout (fst p) k d)) /\
  (forall A r, T =ᵝ endo A -> r <= j -> extended (probe j) A (𝓤 r) ->
     acts j A t (fun x => readout (snd p) k (fin_match x d))).

Lemma predicts_conv {ar n} j (k : Fin ar -> nat) (d : Fin n -> nat) t T p u U :
  predicts j k d t T p -> t =ᵝ u -> T =ᵝ U -> predicts j k d u U p.
Proof.
  intros [v a] e q. split.
  - intro h. eapply tracks_conv; [apply v | exact q | exact e].
    eapply small_conv; [exact h | symmetry; exact q].
  - intros A r eq le h. eapply act_retype; [apply a with (r:=r) (A:=A) | reflexivity | exact e | eauto].
    + etransitivity; eassumption.
    + assumption.
    + assumption.
Qed.

(** The four possible stages of a neutral spine. After the third
    argument of the numeral the result is an ordinary value, even if
    its carrier is itself a product. *)
Inductive plan ar n :=
| value (a : offset ar n)
| input (v : Fin ar)
| carrier (v : Fin ar)
| mapping (f : offset ar (S n)).
Arguments value {_ _} _.
Arguments input {_ _} _.
Arguments carrier {_ _} _.
Arguments mapping {_ _} _.

Definition explains {ar n} i j m (d : Fin n -> nat) (t T : obj) (p : plan ar n) :=
  let k := visible i j m in
  match p with
  | value a => tracks j T t (readout a k d)
  | input v => T =ᵝ numeral_type (i v) /\ t =ᵝ literal (i v) (m v)
  | carrier v => exists A, extended (probe j) A (𝓤 (i v)) /\
      T =ᵝ endo (endo A) /\ t =ᵝ literal (i v) (m v) $ A
  | mapping f => exists A r, r <= j /\ extended (probe j) A (𝓤 r) /\
      T =ᵝ endo A /\ acts j A t (fun x => readout f k (fin_match x d))
  end.

Definition predict {ar n} (p : plan ar n) : result ar n :=
  match p with
  | value a => (a, fixed a)
  | mapping f => (zero, f)
  | _ => (zero, zero)
  end.

Lemma chain {n} {a b c : Term nat n} : a =ᵝ b -> b =ᵝ c -> a =ᵝ c.
Proof. intros. etransitivity; eassumption. Qed.

Lemma explains_predicts {ar n} (i : Fin ar -> nat) j m (d : Fin n -> nat) t T p :
  explains i j m d t T p -> predicts j (visible i j m) d t T (predict p).
Proof.
  destruct p as [a |v |v |f]; cbn [explains predict].
  - intro h. split; [intros; exact h |].
    intros A r e _ _ u x hu hx. cbn [snd]. rewrite read_fixed.
    exact (fixed_act _ _ _ _ _ h e u x hu hx).
  - intros [e _]. split.
    + intro h. eapply tracks_conv; [apply ignored_numeral | symmetry; exact e | reflexivity].
      exact (small_conv _ _ _ h e).
    + intros A r q. exfalso. symmetry in e.
      destruct (equiv_Π_inversion _ _ _ _ (chain e q)) as [dom cod].
      change (𝓤 (i v) =ᵝ A) in dom.
      assert (church_family seed =ᵝ A) as bad.
      { pose proof (replace_equiv (fin_match seed (fun i => var i)) _ _ cod) as h.
        change (church_family seed =ᵝ shift A ◁ seed) in h.
        rewrite shift_plug in h. assumption. }
      eapply sort_not_product. etransitivity; [exact dom | symmetry; exact bad].
  - intros [A [ha [e _]]]. split.
    + intro h. eapply tracks_conv; [apply ignored_endo | symmetry; exact e | reflexivity].
      exact (small_conv _ _ _ h e).
    + intros B r q rj hb u x _ _. symmetry in e.
      destruct (equiv_Π_inversion _ _ _ _ (chain e q)) as [dom _].
      eapply tracks_conv; [apply (ignored_endo j A) | exact dom | reflexivity].
      eapply small_conv; [eapply known_small; eassumption | symmetry; exact dom].
  - intros [A [r [rj [ha [e a]]]]]. split.
    + intro h. eapply tracks_conv; [apply ignored_endo | symmetry; exact e | reflexivity].
      exact (small_conv _ _ _ h e).
    + intros B b q _ _. symmetry in e.
      destruct (equiv_Π_inversion _ _ _ _ (chain e q)) as [dom _].
      eapply act_retype; [exact a | exact dom | reflexivity | eauto].
Qed.

Definition advance {ar n} (mask : Fin ar -> bool) (p : plan ar n) (a : result ar n) : plan ar n :=
  match p with
  | value v => value v
  | input v => carrier v
  | carrier v => mapping (repeat_effect v (mask v) (snd a))
  | mapping f => value (apply_to f (fst a))
  end.

Lemma explains_apply {ar n} (i : Fin ar -> nat) j m mask (d : Fin n -> nat) t A B u T p a :
  (forall v, i v <= j) -> pattern mask (visible i j m) -> extended (probe j) u A -> T =ᵝ B ◁ u ->
  explains i j m d t (Π A B) p ->
  predicts j (visible i j m) d u A a ->
  explains i j m d (t $ u) T (advance mask p a).
Proof.
  intros ij pos hu eq h [v act]. destruct p as [b |w |w |f]; cbn [advance explains] in *.
  - eapply tracks_conv; [exact (tracks_app _ _ _ _ A B u h (rtc_refl _ _) hu)
      | symmetry; exact eq | reflexivity].
  - destruct h as [e ht]. destruct (equiv_Π_inversion _ _ _ _ e) as [dom cod].
    exists u. split; [eapply typ_conv; [exact hu | apply typ_𝓤; apply Law.ground | exact dom] |].
    split; [|apply app_congr; assumption].
    rewrite <- family_open. eapply chain; [exact eq | apply replace_equiv; assumption].
  - destruct h as [C [hc [e ht]]].
    destruct (equiv_Π_inversion _ _ _ _ e) as [dom cod].
    exists C, (i w). split; [apply ij |]. split; [exact hc |]. split.
    + transitivity (shift (endo C) ◁ u); [eapply chain; [exact eq | apply replace_equiv; exact cod] |].
      rewrite shift_plug. reflexivity.
    + assert (gu : extended (probe j) u (endo C)).
      { eapply typ_conv; [exact hu | | exact dom].
        eapply typ_Π with (ℓₜ:=i w) (ℓᵤ:=i w) (ℓ:=S (i w)); [exact hc | |].
        - apply (@weakening nat _ _ cumulative _ (𝓤 (i w)) _ hc).
        - change (Nat.max (S (i w)) (i w) <= S (i w)). lia. }
      eapply act_retype; [apply (numeral_step w i j m mask C u (snd a) d (ij w) pos hc gu)
        | reflexivity | apply app_congr; symmetry; exact ht | eauto].
      exact (act C (i w) dom (ij w) hc).
  - destruct h as [C [r [rj [hc [e step]]]]].
    destruct (equiv_Π_inversion _ _ _ _ e) as [dom cod].
    assert (uC : extended (probe j) u C) by (eapply typ_conv; [exact hu | exact hc | exact dom]).
    rewrite read_apply. eapply tracks_conv with (T:=C) (t:=t $ u).
    + apply step; [exact uC |].
      eapply tracks_conv; [apply v | exact dom | reflexivity].
      eapply small_conv; [exact (known_small _ _ _ rj hc) | symmetry; exact dom].
    + symmetry. transitivity (shift C ◁ u); [eapply chain; [exact eq | apply replace_equiv; exact cod] |].
      rewrite shift_plug. reflexivity.
    + reflexivity.
Qed.

(** A lambda used as an iterator step receives its argument's count.
    When its own product has small rank, every argument type is strictly
    below j, so any argument can be assigned count zero. *)
Definition abstract_result {ar n} (p : result ar (S n)) : result ar n :=
  (ignore_arg (fst p), fst p).

Lemma predicts_lambda {ar n} j (k : Fin ar -> nat) (d : Fin n -> nat) A b B r p :
  extended (probe j) A (𝓤 r) ->
  (forall u x, extended (probe j) u A -> tracks j A u x ->
    predicts j k (fin_match x d) (b ◁ u) (B ◁ u) p) ->
  predicts j k d (lam A b) (Π A B) (abstract_result p).
Proof.
  intros a body. split; cbn [abstract_result fst snd].
  - intros [l [lj rv]]. rewrite read_ignore. apply test_lambda with (r:=r); [exact a |].
    intros u hu. destruct (product_ranks j A B l rv) as [[q [ql v]] cod].
    destruct (cod u hu) as [c [cl cv]].
    eapply tracks_conv; [apply (proj1 (body u 0 hu (invisible j A q ltac:(lia) v u 0)))
                        | reflexivity | symmetry; apply eq_in, step_beta].
    exists c; split; [lia | assumption].
  - intros C c e cj hc u x hu hx.
    destruct (equiv_Π_inversion _ _ _ _ e) as [dom cod].
    assert (ua : extended (probe j) u A).
    { eapply typ_conv; [exact hu | exact a | symmetry; exact dom]. }
    assert (xu : tracks j A u x).
    { eapply tracks_conv; [exact hx | symmetry; exact dom | reflexivity]. }
    assert (result_eq : B ◁ u =ᵝ C).
    { transitivity (shift C ◁ u); [apply replace_equiv; exact cod |].
      rewrite shift_plug. reflexivity. }
    eapply tracks_conv; [apply (proj1 (body u x ua xu)) | exact result_eq
                        | symmetry; apply eq_in, step_beta].
    eapply small_conv; [exact (known_small _ _ _ cj hc) | symmetry; assumption].
Qed.
End BySort.

Include BySort GroundOnly.
