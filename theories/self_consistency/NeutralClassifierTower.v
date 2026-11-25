(** A neutral family of types may have small normal syntax before substitution
    and an arbitrarily high tower of constructors afterwards. The payloads
    are Church numerals at their genuine, successively higher simple types. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import AbstractRewriting Syntax Context Typing Ranks Reduction.
From PTSrk.NormalizationComplexity Require Import Bounds Greedy.
Module NeutralClassifierTower.
Fixpoint level k {n} : Term nat n :=
 match k with 0=>𝓤 0 | S i=>Π (@level i n) (@level i (S n)) end.
Lemma level_ren k m n (f:Fin m->Fin n):rename f (level k)=level k.
Proof. revert m n f;induction k;intros;cbn;[reflexivity|rewrite !IHk;reflexivity]. Qed.
Lemma level_rep k m n (f:Fin m->Term nat n):replace f (level k)=level k.
Proof. revert m n f;induction k;intros;cbn;[reflexivity|rewrite !IHk;reflexivity]. Qed.
Lemma level_sort k n (G:Ctx nat n):@typ nat RankSorts n G (level k) (𝓤 k).
Proof. revert n G;induction k;intros;[constructor;reflexivity|].
 eapply typ_Π with (ℓₜ:=k) (ℓᵤ:=k);[apply IHk|apply IHk|change (S k=Nat.max (S k) k);symmetry;apply Nat.max_l;lia]. Qed.
Lemma level_app k n (G:Ctx nat n) f u:typ G f (level (S k))->typ G u (level k)->typ G (app f u) (level k).
Proof. intros F U;replace (@level k n) with (subst (@level k (S n)) u) by (unfold subst;apply level_rep).
 eapply typ_app;[exact F|exact U]. Qed.
Fixpoint iter {X:Type} (m:nat) (f:X->X) (x:X):X:=match m with 0=>x|S i=>f (iter i f x) end.
Lemma iter_add {X} i j (f:X->X) x:iter (i+j) f x=iter i f (iter j f x).
Proof. induction i;cbn;congruence. Qed.
Definition two k {n}:Term nat n:=
 lam (level (S k)) (lam (level k) (app (var (fsucc fzero)) (app (var (fsucc fzero)) (var fzero)))).
Lemma two_rep k m n (f:Fin m->Term nat n): replace f (two k)=two k.
Proof. unfold two;cbn [replace];rewrite !level_rep;reflexivity. Qed.
Lemma two_typed k n (G:Ctx nat n):typ G (two k) (level (S (S k))).
Proof.
 unfold two;apply typ_λ with (ℓ:=S k);[apply level_sort|].
 apply typ_λ with (ℓ:=k);[apply level_sort|].
 assert (F:typ ((G&level (S k))&level k) (var (fsucc fzero)) (level (S k))).
 {pose proof (typ_var (Γ:=(G&level (S k))&level k) (fsucc fzero)) as H;change (typ ((G&level (S k))&level k) (var (fsucc fzero)) (shift (shift (@level (S k) n)))) in H;unfold shift in H;rewrite !level_ren in H;exact H. }
 apply (level_app k);[exact F|apply (level_app k);[exact F|]].
 pose proof (typ_var (Γ:=(G&level (S k))&level k) fzero) as H;change (typ ((G&level (S k))&level k) (var fzero) (shift (@level k (S n)))) in H;unfold shift in H;rewrite level_ren in H;exact H.
Qed.
Fixpoint lower k {n} (t:Term nat n):Term nat n:=
 match k with 0=>t|S i=>lower i (app t (two i)) end.
Lemma lower_typed k n (G:Ctx nat n) t:typ G t (level (S (S k)))->typ G (lower k t) (level 2).
Proof. revert t;induction k;intros t H;cbn [lower];[exact H|apply IHk;apply level_app;[exact H|apply two_typed]]. Qed.
Definition family k {n} (t w z:Term nat n):=app (app (lower k t) w) z.
Lemma family_sorted k n (G:Ctx nat n) t w z:typ G t (level (S (S k)))->typ G w (level 1)->typ G z (level 0)->typ G (family k t w z) (𝓤 0).
Proof. intros T W Z;apply (level_app 0);[apply (level_app 1);[apply lower_typed;exact T|exact W]|exact Z]. Qed.
Lemma lower_rep k m n (f:Fin m->Term nat n) t:replace f (lower k t)=lower k (replace f t).
Proof. revert t;induction k;intros;cbn [lower];[reflexivity|rewrite IHk;cbn [replace];rewrite two_rep;reflexivity]. Qed.
Lemma family_sub k n (w z:Fin n):subst (family k (var fzero) (var (fsucc w)) (var (fsucc z))) (two k)=family k (two k) (var w) (var z).
Proof. unfold subst,family;cbn [replace];rewrite lower_rep;reflexivity. Qed.
Definition left n (t t' u:Term nat n) (R:reduces_to nat n t t'):reduces_to nat n (app t u) (app t' u).
Proof. induction R;[constructor|eapply rtc_step;[apply step_app_left;eassumption|assumption]]. Qed.
Definition right n (t u u':Term nat n) (R:reduces_to nat n u u'):reduces_to nat n (app t u) (app t u').
Proof. induction R;[constructor|eapply rtc_step;[apply step_app_right;eassumption|assumption]]. Qed.
Lemma cancel n (t u:Term nat n):subst (shift t) u=t.
Proof. unfold subst,shift;rewrite replace_rename;apply replace_var. Qed.
Lemma twice k n (f x:Term nat n):reduces_to nat n (app (app (two k) f) x) (app f (app f x)).
Proof.
 eapply rtc_step;[apply step_app_left,step_beta|].
 eapply rtc_step;[apply step_beta|].
 change (reduces_to nat n (app (subst (shift f) x) (app (subst (shift f) x) x)) (app f (app f x)));rewrite cancel;constructor.
Qed.
Fixpoint value n k : Type:=match k with 0=>Term nat n|S j=>value n j->value n j end.
Fixpoint represents n k (t:Term nat n): value n k->Prop:=
 match k as j return value n j->Prop with
 |0=>fun x=>reduces_to nat n t x
 |S j=>fun f=>forall u x, represents n j u x->represents n j (app t u) (f x)
 end.
Lemma backwards n k (t u:Term nat n) (v:value n k) :reduces_to nat n t u->represents n k u v->represents n k t v.
Proof. revert t u v;induction k;intros t u v H R;[eapply rtc_trans;[exact H|exact R]|].
 intros a x Ra;eapply IHk;[apply left;exact H|apply R;exact Ra]. Qed.
Definition church n k m:value n (S (S k)):=fun f x=>iter m f x.
Lemma two_sem k n:represents n (S (S k)) (two k) (church n k 2).
Proof. intros f F RF x X RX;eapply backwards;[apply twice|apply RF,RF,RX]. Qed.
Lemma square_iter {X:Type} m (f:X->X) x:
 iter m (fun g:X->X=>fun a=>g (g a)) f x=iter (2^m) f x.
Proof. revert x;induction m;intros x;[reflexivity|].
 cbn [iter];rewrite !IHm,Nat.pow_succ_r' by lia;replace (2*2^m) with (2^m+2^m) by lia;rewrite iter_add;reflexivity. Qed.
Fixpoint rises k m:=match k with 0=>m|S i=>rises i (2^m) end.
Lemma lower_sem k n (t:Term nat n) m:represents n (S (S k)) t (church n k m)->represents n 2 (lower k t) (church n 0 (rises k m)).
Proof.
 revert t m;induction k;intros t m H;[exact H|cbn [lower rises];apply IHk].
 intros u U RU x X RX.
 specialize (H (two k) (church n k 2) (two_sem k n) u U RU x X RX).
 unfold church in *;change (represents n k (app (app (app t (two k)) u) x) (iter m (fun g:value n k->value n k=>fun a=>g (g a)) U X)) in H.
 rewrite square_iter in H;exact H.
Qed.
Theorem computes k n (w z:Fin n):reduces_to nat n (family k (two k) (var w) (var z)) (iter (rises k 2) (app (var w)) (var z)).
Proof.
 pose proof (lower_sem k n (two k) 2 (two_sem k n)) as H.
 apply (H (var w) (app (var w)));[intros u x R;apply right;exact R|constructor].
Qed.
End NeutralClassifierTower.
Print Assumptions NeutralClassifierTower.computes.
Print Assumptions NeutralClassifierTower.family_sorted.
