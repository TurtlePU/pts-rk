(** The monomorphic arithmetic operations used inside the Good case tree.
    Each conclusion specifies the raw term obtained by applying the law. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRFiniteTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRProofs
 DirectRFunctionalBounded DirectRFunctionalAddition DirectRFunctionalMultiplication.
Import ListNotations Codes DirectRKernel.Core Structural NegativeLogic FiniteTables
 FunctionalBounded FunctionalAddition FunctionalMultiplication.
Unset Implicit Arguments.

Lemma successor_observed {k}(Γ:Ctx nat k) d g :
 Typed Γ d (lift_closed Domain) ->
 Typed Γ g (GAt d) ->
 Typed Γ(table_apply(lift_closed g_succ_proof)[d;g]) (GAt (successor_at d)).
Proof.
  intros Hd Hg. pose proof (lift_closed_typed Γ _ _ Foundations.observed_successor_typed) as H.
  change (Typed Γ (lift_closed g_succ_proof)
    (Π (lift_closed Domain) (Arrow (GAt V0) (GAt (successor_at V0))))) in H.
  unfold successor_at in H. Foundations.feed_object H Hd. Foundations.feed_arrow H Hg.
  exact H.
Qed.
Lemma successor_congruence {k}(Γ:Ctx nat k) x y gx gy p :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gy (GAt y) ->
 Typed Γ p (EqAt x y) ->
 Typed Γ(table_apply(lift_closed Law_succ_congr)[x;gx;y;gy;p]) (EqAt (successor_at x) (successor_at y)).
Proof.
  intros Hx Hy Hgx Hgy Hp.
  pose proof (lift_closed_typed Γ _ _ Foundations.Law_succ_congr_typed) as H.
  change (Typed Γ (lift_closed Law_succ_congr)
    (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain)
      (Arrow (GAt V0) (Arrow (EqAt (shift V0) V0)
        (EqAt (successor_at (shift V0)) (successor_at V0)))))))) in H.
  unfold successor_at in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx.
  Foundations.feed_object H Hy. Foundations.feed_arrow H Hgy. Foundations.feed_arrow H Hp.
  exact H.
Qed.
Lemma order_successor {k}(Γ:Ctx nat k) d g :
 Typed Γ d (lift_closed Domain) ->
 Typed Γ g (GAt d) ->
 Typed Γ(table_apply(lift_closed Law_le_succ)[d;g]) (LeAt d (successor_at d)).
Proof.
  intros Hd Hg. pose proof (lift_closed_typed Γ _ _ Foundations.Law_le_succ_typed) as H.
  change (Typed Γ (lift_closed Law_le_succ)
    (Π (lift_closed Domain) (Arrow (GAt V0) (LeAt V0 (successor_at V0))))) in H.
  unfold successor_at in H. Foundations.feed_object H Hd. Foundations.feed_arrow H Hg.
  exact H.
Qed.
Lemma order_transitivity {k}(Γ:Ctx nat k) x y z gx gy gz p q :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ z (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gy (GAt y) ->
 Typed Γ gz (GAt z) ->
 Typed Γ p (LeAt x y) ->
 Typed Γ q (LeAt y z) ->
 Typed Γ(table_apply(lift_closed Law_order_trans)[x;gx;y;gy;z;gz;p;q]) (LeAt x z).
Proof.
  intros Hx Hy Hz Hgx Hgy Hgz Hp Hq.
  pose proof (lift_closed_typed Γ _ _ Foundations.Law_order_trans_typed) as H.
  change (Typed Γ (lift_closed Law_order_trans)
    (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain)
      (Arrow (GAt V0) (Π (lift_closed Domain) (Arrow (GAt V0)
        (Arrow (LeAt (var (fsucc (fsucc fzero))) (var (fsucc fzero)))
          (Arrow (LeAt (var (fsucc fzero)) V0)
            (LeAt (var (fsucc (fsucc fzero))) V0)))))))))) in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx.
  Foundations.feed_object H Hy. Foundations.feed_arrow H Hgy.
  Foundations.feed_object H Hz. Foundations.feed_arrow H Hgz.
  Foundations.feed_arrow H Hp. Foundations.feed_arrow H Hq. exact H.
Qed.
Lemma equality_reflexivity {k}(Γ:Ctx nat k) d g :
 Typed Γ d (lift_closed Domain) ->
 Typed Γ g (GAt d) ->
 Typed Γ(table_apply(lift_closed Law_eq_refl)[d;g]) (EqAt d d).
Proof.
  intros Hd Hg. pose proof (lift_closed_typed Γ _ _ Foundations.Law_eq_refl_typed) as H.
  change (Typed Γ (lift_closed Law_eq_refl)
    (Π (lift_closed Domain) (Arrow (GAt V0) (EqAt V0 V0)))) in H.
  Foundations.feed_object H Hd. Foundations.feed_arrow H Hg. exact H.
Qed.
Lemma order_congruence {k}(Γ:Ctx nat k) x x' y y' gx gx' gy gy' p q r :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ x' (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ y' (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gx' (GAt x') ->
 Typed Γ gy (GAt y) ->
 Typed Γ gy' (GAt y') ->
 Typed Γ p (EqAt x x') ->
 Typed Γ q (EqAt y y') ->
 Typed Γ r (LeAt x y) ->
 Typed Γ(table_apply(lift_closed Law_order_congr)[x;gx;x';gx';y;gy;y';gy';p;q;r]) (LeAt x' y').
Proof.
  intros Hx Hx' Hy Hy' Hgx Hgx' Hgy Hgy' Hp Hq Hr.
  pose proof (lift_closed_typed Γ _ _ Foundations.Law_order_congr_typed) as H.
  change (Typed Γ (lift_closed Law_order_congr)
    (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain) (Arrow (GAt V0)
      (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain) (Arrow (GAt V0)
        (Arrow (EqAt (var (fsucc (fsucc (fsucc fzero)))) (var (fsucc (fsucc fzero))))
          (Arrow (EqAt (var (fsucc fzero)) V0)
            (Arrow (LeAt (var (fsucc (fsucc (fsucc fzero)))) (var (fsucc fzero)))
              (LeAt (var (fsucc (fsucc fzero))) V0))))))))))))) in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx.
  Foundations.feed_object H Hx'. Foundations.feed_arrow H Hgx'.
  Foundations.feed_object H Hy. Foundations.feed_arrow H Hgy.
  Foundations.feed_object H Hy'. Foundations.feed_arrow H Hgy'.
  Foundations.feed_arrow H Hp. Foundations.feed_arrow H Hq. Foundations.feed_arrow H Hr.
  exact H.
Qed.
Lemma addition_observed {k}(Γ:Ctx nat k) x y gx gy :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gy (GAt y) ->
 Typed Γ(table_apply(lift_closed g_add_proof)[x;y;gx;gy]) (GAt (addition_at x y)).
Proof.
  intros Hx Hy Hgx Hgy.
  pose proof (lift_closed_typed Γ _ _ Foundations.observed_addition_typed) as H.
  change (Typed Γ (lift_closed g_add_proof)
    (Π (lift_closed Domain) (Π (lift_closed Domain)
      (Arrow (GAt (shift V0)) (Arrow (GAt V0) (GAt (addition_at (shift V0) V0))))))) in H.
  unfold addition_at in H. Foundations.feed_object H Hx. Foundations.feed_object H Hy.
  Foundations.feed_arrow H Hgx. Foundations.feed_arrow H Hgy. exact H.
Qed.
Lemma addition_congruence {k}(Γ:Ctx nat k) x x' y y' gx gx' gy gy' p q :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ x' (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ y' (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gx' (GAt x') ->
 Typed Γ gy (GAt y) ->
 Typed Γ gy' (GAt y') ->
 Typed Γ p (EqAt x x') ->
 Typed Γ q (EqAt y y') ->
 Typed Γ(table_apply(lift_closed Law_add_congr)[x;gx;x';gx';y;gy;y';gy';p;q]) (EqAt (addition_at x y) (addition_at x' y')).
Proof.
  intros Hx Hx' Hy Hy' Hgx Hgx' Hgy Hgy' Hp Hq.
  pose proof (lift_closed_typed Γ _ _ Foundations.Law_add_congr_typed) as H.
  change (Typed Γ (lift_closed Law_add_congr)
    (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain) (Arrow (GAt V0)
      (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain) (Arrow (GAt V0)
        (Arrow (EqAt (var (fsucc (fsucc (fsucc fzero)))) (var (fsucc (fsucc fzero))))
          (Arrow (EqAt (var (fsucc fzero)) V0)
            (EqAt (addition_at (var (fsucc (fsucc (fsucc fzero)))) (var (fsucc fzero)))
              (addition_at (var (fsucc (fsucc fzero))) V0))))))))))))) in H.
  unfold addition_at in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx.
  Foundations.feed_object H Hx'. Foundations.feed_arrow H Hgx'.
  Foundations.feed_object H Hy. Foundations.feed_arrow H Hgy.
  Foundations.feed_object H Hy'. Foundations.feed_arrow H Hgy'.
  Foundations.feed_arrow H Hp. Foundations.feed_arrow H Hq. exact H.
Qed.
Lemma addition_order_left {k}(Γ:Ctx nat k) x y gx gy :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gy (GAt y) ->
 Typed Γ(table_apply(lift_closed Law_le_add_left)[x;gx;y;gy]) (LeAt x (addition_at x y)).
Proof.
  intros Hx Hy Hgx Hgy.
  pose proof (lift_closed_typed Γ _ _ Foundations.Law_le_add_left_typed) as H.
  change (Typed Γ (lift_closed Law_le_add_left)
    (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain)
      (Arrow (GAt V0) (LeAt (shift V0) (addition_at (shift V0) V0))))))) in H.
  unfold addition_at in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx.
  Foundations.feed_object H Hy. Foundations.feed_arrow H Hgy. exact H.
Qed.
Lemma addition_order_right {k}(Γ:Ctx nat k) x y gx gy :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gy (GAt y) ->
 Typed Γ(table_apply(lift_closed Law_le_add_right)[x;gx;y;gy]) (LeAt y (addition_at x y)).
Proof.
  intros Hx Hy Hgx Hgy.
  pose proof (lift_closed_typed Γ _ _ Foundations.Law_le_add_right_typed) as H.
  change (Typed Γ (lift_closed Law_le_add_right)
    (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain)
      (Arrow (GAt V0) (LeAt V0 (addition_at (shift V0) V0))))))) in H.
  unfold addition_at in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx.
  Foundations.feed_object H Hy. Foundations.feed_arrow H Hgy. exact H.
Qed.
Lemma equality_transitivity {k}(Γ:Ctx nat k) x y z gx gy gz p q :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ z (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gy (GAt y) ->
 Typed Γ gz (GAt z) ->
 Typed Γ p (EqAt x y) ->
 Typed Γ q (EqAt y z) ->
 Typed Γ(table_apply(lift_closed Law_eq_trans)[x;gx;y;gy;z;gz;p;q]) (EqAt x z).
Proof.
  intros Hx Hy Hz Hgx Hgy Hgz Hp Hq.
  pose proof (lift_closed_typed Γ _ _ Foundations.Law_eq_trans_typed) as H.
  change (Typed Γ (lift_closed Law_eq_trans)
    (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain)
      (Arrow (GAt V0) (Π (lift_closed Domain) (Arrow (GAt V0)
        (Arrow (EqAt (var (fsucc (fsucc fzero))) (var (fsucc fzero)))
          (Arrow (EqAt (var (fsucc fzero)) V0)
            (EqAt (var (fsucc (fsucc fzero))) V0)))))))))) in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx.
  Foundations.feed_object H Hy. Foundations.feed_arrow H Hgy.
  Foundations.feed_object H Hz. Foundations.feed_arrow H Hgz.
  Foundations.feed_arrow H Hp. Foundations.feed_arrow H Hq. exact H.
Qed.
Lemma multiplication_observed {k}(Γ:Ctx nat k) x y gx gy :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gy (GAt y) ->
 Typed Γ(table_apply(lift_closed g_mul_proof)[x;y;gx;gy]) (GAt (multiplication_at x y)).
Proof.
  intros Hx Hy Hgx Hgy.
  pose proof (lift_closed_typed Γ _ _ Foundations.observed_multiplication_typed) as H.
  change (Typed Γ (lift_closed g_mul_proof)
    (Π (lift_closed Domain) (Π (lift_closed Domain)
      (Arrow (GAt (shift V0)) (Arrow (GAt V0) (GAt (multiplication_at (shift V0) V0))))))) in H.
  unfold multiplication_at in H. Foundations.feed_object H Hx. Foundations.feed_object H Hy.
  Foundations.feed_arrow H Hgx. Foundations.feed_arrow H Hgy. exact H.
Qed.
Lemma multiplication_congruence {k}(Γ:Ctx nat k) x x' y y' gx gx' gy gy' p q :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ x' (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ y' (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gx' (GAt x') ->
 Typed Γ gy (GAt y) ->
 Typed Γ gy' (GAt y') ->
 Typed Γ p (EqAt x x') ->
 Typed Γ q (EqAt y y') ->
 Typed Γ(table_apply(lift_closed Law_mul_congr)[x;gx;x';gx';y;gy;y';gy';p;q]) (EqAt (multiplication_at x y) (multiplication_at x' y')).
Proof.
  intros Hx Hx' Hy Hy' Hgx Hgx' Hgy Hgy' Hp Hq.
  pose proof (lift_closed_typed Γ _ _ Foundations.Law_mul_congr_typed) as H.
  change (Typed Γ (lift_closed Law_mul_congr)
    (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain) (Arrow (GAt V0)
      (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain) (Arrow (GAt V0)
        (Arrow (EqAt (var (fsucc (fsucc (fsucc fzero)))) (var (fsucc (fsucc fzero))))
          (Arrow (EqAt (var (fsucc fzero)) V0)
            (EqAt (multiplication_at (var (fsucc (fsucc (fsucc fzero)))) (var (fsucc fzero)))
              (multiplication_at (var (fsucc (fsucc fzero))) V0))))))))))))) in H.
  unfold multiplication_at in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx.
  Foundations.feed_object H Hx'. Foundations.feed_arrow H Hgx'.
  Foundations.feed_object H Hy. Foundations.feed_arrow H Hgy.
  Foundations.feed_object H Hy'. Foundations.feed_arrow H Hgy'.
  Foundations.feed_arrow H Hp. Foundations.feed_arrow H Hq. exact H.
Qed.
Lemma multiplication_order_left {k}(Γ:Ctx nat k) x y gx gy p :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gy (GAt y) ->
 Typed Γ p (LeAt (lift_closed (numeral 1)) y) ->
 Typed Γ(table_apply(lift_closed Law_le_mul_left)[x;gx;y;gy;p]) (LeAt x (multiplication_at x y)).
Proof.
  intros Hx Hy Hgx Hgy Hp.
  pose proof (lift_closed_typed Γ _ _ Foundations.Law_le_mul_left_typed) as H.
  change (Typed Γ (lift_closed Law_le_mul_left)
    (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain)
      (Arrow (GAt V0) (Arrow (LeAt (lift_closed (numeral 1)) V0)
        (LeAt (shift V0) (multiplication_at (shift V0) V0)))))))) in H.
  unfold multiplication_at in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx.
  Foundations.feed_object H Hy. Foundations.feed_arrow H Hgy.
  Foundations.feed_arrow H Hp. exact H.
Qed.
Lemma multiplication_order_right {k}(Γ:Ctx nat k) x y gx gy p :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ y (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ gy (GAt y) ->
 Typed Γ p (LeAt (lift_closed (numeral 1)) x) ->
 Typed Γ(table_apply(lift_closed Law_le_mul_right)[x;gx;y;gy;p]) (LeAt y (multiplication_at x y)).
Proof.
  intros Hx Hy Hgx Hgy Hp.
  pose proof (lift_closed_typed Γ _ _ Foundations.Law_le_mul_right_typed) as H.
  change (Typed Γ (lift_closed Law_le_mul_right)
    (Π (lift_closed Domain) (Arrow (GAt V0) (Π (lift_closed Domain)
      (Arrow (GAt V0) (Arrow (LeAt (lift_closed (numeral 1)) (shift V0))
        (LeAt V0 (multiplication_at (shift V0) V0)))))))) in H.
  unfold multiplication_at in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx.
  Foundations.feed_object H Hy. Foundations.feed_arrow H Hgy.
  Foundations.feed_arrow H Hp. exact H.
Qed.
Lemma multiplication_zero_left {k}(Γ:Ctx nat k) x gx :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ(table_apply(lift_closed Law_mul_zero)[x;gx]) (EqAt (multiplication_at (lift_closed zero) x) (lift_closed zero)).
Proof.
  intros Hx Hgx. pose proof (lift_closed_typed Γ _ _ Foundations.Law_mul_zero_typed) as H.
  change (Typed Γ (lift_closed Law_mul_zero)
    (Π (lift_closed Domain) (Arrow (GAt V0)
      (EqAt (multiplication_at (lift_closed zero) V0) (lift_closed zero))))) in H.
  unfold multiplication_at in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx. exact H.
Qed.
Lemma multiplication_zero_right {k}(Γ:Ctx nat k) x gx :
 Typed Γ x (lift_closed Domain) ->
 Typed Γ gx (GAt x) ->
 Typed Γ(table_apply(lift_closed Law_mul_zero_right)[x;gx]) (EqAt (multiplication_at x (lift_closed zero)) (lift_closed zero)).
Proof.
  intros Hx Hgx. pose proof (lift_closed_typed Γ _ _ Foundations.Law_mul_zero_right_typed) as H.
  change (Typed Γ (lift_closed Law_mul_zero_right)
    (Π (lift_closed Domain) (Arrow (GAt V0)
      (EqAt (multiplication_at V0 (lift_closed zero)) (lift_closed zero))))) in H.
  unfold multiplication_at in H.
  Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx. exact H.
Qed.

Lemma symmetric {k}(Γ:Ctx nat k)x y gx gy h :
 Typed Γ x(lift_closed Domain)->Typed Γ y(lift_closed Domain)->
 Typed Γ gx(GAt x)->Typed Γ gy(GAt y)->Typed Γ h(EqAt x y)->
 Typed Γ(table_apply(lift_closed Law_eq_sym)[x;gx;y;gy;h])(EqAt y x).
Proof.
 intros Hx Hy Hgx Hgy Hh. pose proof(lift_closed_typed Γ _ _ Foundations.Law_eq_sym_typed)as H.
 change(Typed Γ(lift_closed Law_eq_sym)(Π(lift_closed Domain)(Arrow(GAt V0)
    (Π(lift_closed Domain)(Arrow(GAt V0)(Arrow(EqAt(shift V0)V0)(EqAt V0(shift V0))))))))in H.
 Foundations.feed_object H Hx. Foundations.feed_arrow H Hgx.
 Foundations.feed_object H Hy. Foundations.feed_arrow H Hgy. Foundations.feed_arrow H Hh. exact H.
Qed.
Print Assumptions multiplication_congruence.
Print Assumptions order_congruence.
