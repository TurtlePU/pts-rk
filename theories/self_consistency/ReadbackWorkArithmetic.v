(** Polynomial certificate-size accounting in independently measured form
    work. These numerical lemmas do not assume a generated certificate bound. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import PositiveNormalizationSubstitutionOutput.
Module ReadbackWorkArithmetic.
Import PositiveNormalizationSubstitutionOutput.PositiveNormalizationSubstitutionOutput.

Definition base s b:=4*(s+b+1).
Definition degree w:=8^w.
Definition bound w s b:=(base s b)^(degree w).

Lemma base_floor s b : 4<=base s b.
Proof. unfold base;lia. Qed.
Lemma base_monotone s t b c : s<=t -> b<=c -> base s b<=base t c.
Proof. unfold base;lia. Qed.
Lemma degree_positive w : 1<=degree w.
Proof. apply power_positive;lia. Qed.
Lemma degree_binary a b : 3+degree a+degree b<=degree (S(a+b)).
Proof.
 unfold degree;rewrite Nat.pow_succ_r',Nat.pow_add_r.
 pose proof (degree_positive a);pose proof (degree_positive b);unfold degree in *;nia.
Qed.
Lemma degree_application a b c :
 (3+degree a+degree b)*degree c<=degree (S(a+b+c)).
Proof.
 unfold degree;rewrite Nat.pow_succ_r',!Nat.pow_add_r.
 pose proof (degree_positive a);pose proof (degree_positive b);pose proof (degree_positive c);
 unfold degree in *;nia.
Qed.
Lemma degree_beta w : 4+degree w<=degree (S w).
Proof.
 unfold degree;rewrite Nat.pow_succ_r'.
 pose proof (degree_positive w);unfold degree in *;lia.
Qed.
Lemma bound_monotone w s t b c : s<=t -> b<=c -> bound w s b<=bound w t c.
Proof. intros;apply Nat.pow_le_mono_l,base_monotone;assumption. Qed.
Lemma bound_work_monotone w v s b : w<=v -> bound w s b<=bound v s b.
Proof.
 intro H;apply Nat.pow_le_mono_r;[pose proof (base_floor s b);lia|].
 apply Nat.pow_le_mono_r;lia.
Qed.
Lemma power_gap x h p : 1<=x -> 1<=p -> x^p+h<=(x+h)^p.
Proof.
 intro HX;induction p as [|p IH];intro HP;[lia|].
 destruct p as [|p];[cbn;lia|].
 specialize (IH ltac:(lia)).
 change (x*x^(S p)+h<=(x+h)*(x+h)^(S p)).
 pose proof (power_positive x (S p) HX);nia.
Qed.
Lemma bound_gap w s b h delta :
 h<=4*delta -> bound w s b+h<=bound w (delta+s) b.
Proof.
 intro HH;unfold bound.
 eapply Nat.le_trans with (m:=(base s b)^(degree w)+4*delta);[lia|].
 eapply Nat.le_trans;[apply power_gap;[pose proof (base_floor s b);lia|apply degree_positive]|].
 apply Nat.pow_le_mono_l;unfold base;lia.
Qed.
Lemma callback_base B a b x y : 4<=B -> x<=B^a -> y<=B^b ->
 base x y<=B^(3+a+b).
Proof.
 intros HB HX HY.
 pose proof (power_positive B a ltac:(lia)).
 pose proof (power_positive B b ltac:(lia)).
 unfold base;eapply Nat.le_trans with (m:=12*B^a*B^b);[nia|].
 rewrite !Nat.pow_add_r;apply Nat.mul_le_mono_r;apply Nat.mul_le_mono_r;
 cbn [Nat.pow];nia.
Qed.
Lemma node_bound a b s z x y :
 x<=(base s z)^(degree a) -> y<=(base s z)^(degree b) ->
 3+x+y<=bound (S(a+b)) s z.
Proof.
 intros HX HY;eapply Nat.le_trans;[eapply power_binary;[apply base_floor|exact HX|exact HY]|].
 apply Nat.pow_le_mono_r;[pose proof (base_floor s z);lia|apply degree_binary].
Qed.
Lemma application_bound a b c s z x y out :
 x<=(base s z)^(degree a) -> y<=(base s z)^(degree b) ->
 out<=bound c x y -> out<=bound (S(a+b+c)) s z.
Proof.
 intros HX HY HO;eapply Nat.le_trans;[exact HO|].
 unfold bound;eapply Nat.le_trans.
 - apply Nat.pow_le_mono_l;apply callback_base;[apply base_floor|exact HX|exact HY].
 - rewrite <-Nat.pow_mul_r;apply Nat.pow_le_mono_r;
   [pose proof (base_floor s z);lia|apply degree_application].
Qed.
Lemma product_bound a b s z x y :
 x<=(base s z)^(degree a) -> y<=(base s z)^(degree b) ->
 5+x+y<=bound (S(a+b)) s z.
Proof.
 intros HX HY.
 assert (HD:5+degree a+degree b<=degree (S(a+b))).
 { unfold degree;rewrite Nat.pow_succ_r',Nat.pow_add_r.
   pose proof (degree_positive a);pose proof (degree_positive b);unfold degree in *;nia. }
 eapply Nat.le_trans with (m:=(base s z)^(2+(3+degree a+degree b))).
 - replace (5+x+y) with (2+(3+x+y)) by lia.
   apply power_unary;[apply base_floor|].
   apply power_binary;[apply base_floor|exact HX|exact HY].
 - apply Nat.pow_le_mono_r;[pose proof (base_floor s z);lia|lia].
Qed.
Lemma beta_bound w s z extra out :
 extra<=base s z -> out<=bound w s z -> extra+out<=bound (S w) s z.
Proof.
 intros HE HO;eapply Nat.le_trans with (m:=3+base s z+out);[lia|].
 eapply Nat.le_trans;[eapply (power_binary (base s z) 1 (degree w));[apply base_floor|cbn;lia|exact HO]|].
 apply Nat.pow_le_mono_r;[pose proof (base_floor s z);lia|apply degree_beta].
Qed.
Lemma leaf_bound w s z x : x<=base s z -> x<=bound w s z.
Proof.
 intro HX;eapply Nat.le_trans;[exact HX|].
 rewrite <-(Nat.pow_1_r (base s z)) at 1.
 apply Nat.pow_le_mono_r;[pose proof (base_floor s z);lia|apply degree_positive].
Qed.
End ReadbackWorkArithmetic.
