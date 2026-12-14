(** Both declarations and the neutral subject are normal.  The classifier of
    the argument prefix nevertheless contains the full Church computation. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import AbstractRewriting Syntax Context Typing Ranks Reduction Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds Greedy.
From PTSrk.SelfConsistency Require Import NeutralClassifierTower.
Module NeutralClassifierTowerSource.
Import NeutralClassifierTower.NeutralClassifierTower.
Definition classifier k {n} (w z:Fin n):Term nat (S n):=
 family k (var fzero) (var (fsucc w)) (var (fsucc z)).
Definition argument_type k {n} (w z:Fin n):Term nat n:=Π (level (S (S k))) (classifier k w z).
Definition head_type k {n} (w z:Fin n):Term nat n:=Π (level (S (S k))) (Π (classifier k w z) (𝓤 0)).
Definition source_type {n} k (w z:Fin n):=family k (two k) (var w) (var z).
Definition result_type {n} k (w z:Fin n):Term nat n:=iter (rises k 2) (app (var w)) (var z).
Definition subject k {n} (f g:Fin n):=app (app (var f) (two k)) (app (var g) (two k)).
Lemma lower_ren k m n (f:Fin m->Fin n) t:rename f (lower k t)=lower k (rename f t).
Proof. revert t;induction k;intro t;cbn [lower];[reflexivity|rewrite IHk;cbn [rename];unfold two;cbn [rename];rewrite !level_ren;reflexivity]. Qed.
Lemma classifier_ren k m n (f:Fin m->Fin n) w z:rename (weak f) (classifier k w z)=classifier k (f w) (f z).
Proof. unfold classifier,family;cbn [rename];rewrite lower_ren;reflexivity. Qed.
Lemma decl_ren k m n (f:Fin m->Fin n) w z:
 rename f (head_type k w z)=head_type k (f w) (f z) /\ rename f (argument_type k w z)=argument_type k (f w) (f z).
Proof. unfold head_type,argument_type;cbn [rename];rewrite !level_ren,!classifier_ren;auto. Qed.
Lemma family_in_context k n (G:Ctx nat n) w z:typ G (var w) (level 1)->typ G (var z) (level 0)->
 typ (G&level (S (S k))) (classifier k w z) (𝓤 0).
Proof.
 intros W Z;apply family_sorted.
 - pose proof (typ_var (Γ:=G&level (S (S k))) fzero) as H;change (typ (G&level (S (S k))) (var fzero) (shift (@level (S (S k)) n))) in H;unfold shift in H;rewrite level_ren in H;exact H.
 - pose proof (weakening RankSorts _ _ (level (S (S k))) W) as H;unfold shift in H;rewrite level_ren in H;exact H.
 - pose proof (weakening RankSorts _ _ (level (S (S k))) Z) as H;unfold shift in H;rewrite level_ren in H;exact H.
Qed.
Lemma declarations k n (G:Ctx nat n) w z (W:typ G (var w) (level 1)) (Z:typ G (var z) (level 0)):
 typ G (argument_type k w z) (𝓤 (S (S (S k)))) /\ typ G (head_type k w z) (𝓤 (S (S (S k)))).
Proof.
 split;unfold argument_type,head_type.
 - eapply typ_Π with (ℓₜ:=S (S k)) (ℓᵤ:=0);[apply level_sort|apply family_in_context;assumption|reflexivity].
 - eapply typ_Π with (ℓₜ:=S (S k)) (ℓᵤ:=1);[apply level_sort| |reflexivity].
   eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0);[apply family_in_context;assumption|constructor;reflexivity|reflexivity].
Qed.
Definition base:Ctx nat 2:=(ε & level 0)&level 1.
Definition sigma k:Ctx nat 4:=(base&argument_type k fzero (fsucc fzero))&head_type k (fsucc fzero) (fsucc (fsucc fzero)).
Definition op:Fin 4:=fsucc (fsucc fzero).
Definition seed:Fin 4:=fsucc (fsucc (fsucc fzero)).
Lemma base_fields:typ base (var fzero) (level 1)/\typ base (var (fsucc fzero)) (level 0).
Proof. split;constructor. Qed.
Lemma base_wf:wf base.
Proof. unfold base;apply wf_cons with (ℓ:=1);[apply wf_cons with (ℓ:=0);[constructor|apply level_sort]|apply level_sort]. Qed.
Lemma raised_fields k:
 typ (base&argument_type k fzero (fsucc fzero)) (var (fsucc fzero)) (level 1)/\
 typ (base&argument_type k fzero (fsucc fzero)) (var (fsucc (fsucc fzero))) (level 0).
Proof. split;constructor. Qed.
Theorem context_valid k:wf (sigma k).
Proof.
 unfold sigma;apply wf_cons with (ℓ:=S (S (S k))).
 - apply wf_cons with (ℓ:=S (S (S k)));[apply base_wf|exact (proj1 (declarations k _ _ _ _ (proj1 base_fields) (proj2 base_fields)))].
 - exact (proj2 (declarations k _ _ _ _ (proj1 (raised_fields k)) (proj2 (raised_fields k)))).
Qed.
Lemma variables k:typ (sigma k) (var fzero) (head_type k op seed)/\
 typ (sigma k) (var (fsucc fzero)) (argument_type k op seed).
Proof.
 split.
 - pose proof (typ_var (Γ:=sigma k) fzero) as H.
   change (typ (sigma k) (var fzero) (shift (head_type k (fsucc fzero) (fsucc (fsucc fzero))))) in H.
   unfold shift in H;rewrite (proj1 (decl_ren _ _ _ _ _ _)) in H;exact H.
 - pose proof (typ_var (Γ:=sigma k) (fsucc fzero)) as H.
   change (typ (sigma k) (var (fsucc fzero)) (shift (shift (argument_type k fzero (fsucc fzero))))) in H.
   unfold shift in H;repeat rewrite (proj2 (decl_ren _ _ _ _ _ _)) in H;exact H.
Qed.
Lemma head_body k n (w z:Fin n):
 subst (Π (classifier k w z) (𝓤 0)) (two k)=Π (source_type k w z) (𝓤 0).
Proof. unfold subst at 1;cbn [replace];change (Π (subst (classifier k w z) (two k)) (𝓤 0)=Π (source_type k w z) (𝓤 0));unfold classifier,source_type;rewrite family_sub;reflexivity. Qed.
Theorem prefixes k:
 typ (sigma k) (app (var (fsucc fzero)) (two k)) (source_type k op seed)/\
 typ (sigma k) (app (var fzero) (two k)) (Π (source_type k op seed) (𝓤 0)).
Proof.
 destruct (variables k) as [F G];split.
 - unfold source_type;rewrite <-family_sub;eapply typ_app;[exact G|apply two_typed].
 - rewrite <-head_body;eapply typ_app;[exact F|apply two_typed].
Qed.
Theorem sorted k:typ (sigma k) (subject k fzero (fsucc fzero)) (𝓤 0).
Proof.
 destruct (prefixes k) as [G F].
 change (typ (sigma k) (subject k fzero (fsucc fzero)) (subst (𝓤 0) (app (var (fsucc fzero)) (two k)))).
 eapply typ_app;[exact F|exact G].
Qed.
Lemma level_normal k n:normalb (@level k n)=true.
Proof. revert n;induction k;intro n;cbn;[reflexivity|rewrite !IHk;reflexivity]. Qed.
Lemma two_normal k n:normalb (@two k n)=true.
Proof. unfold two;cbn [normalb isLambda];rewrite !level_normal;reflexivity. Qed.
Lemma lower_neutral k n (t:Term nat n):normalb t=true->isLambda t=false->normalb (lower k t)=true/\isLambda (lower k t)=false.
Proof. revert t;induction k;intros t H N;[auto|apply IHk;[cbn [normalb];rewrite H,two_normal,N;reflexivity|reflexivity]]. Qed.
Lemma classifier_normal k n (w z:Fin n):normalb (classifier k w z)=true.
Proof. unfold classifier,family;destruct (lower_neutral k _ (var (@fzero n)) eq_refl eq_refl) as [H N];cbn [normalb isLambda];rewrite H,N;reflexivity. Qed.
Theorem normal_inputs k:normalb (argument_type k fzero (@fsucc 1 fzero))=true/\normalb (head_type k fzero (@fsucc 1 fzero))=true/\ normalb (subject k (@fzero 3) (fsucc fzero))=true.
Proof. unfold argument_type,head_type,subject;cbn [normalb isLambda];rewrite !level_normal,!classifier_normal,!two_normal;reflexivity || auto. Qed.
Lemma iter_normal k n (w z:Fin n):normalb (iter k (app (var w)) (var z))=true.
Proof. induction k;cbn;[reflexivity|rewrite IHk;reflexivity]. Qed.
Lemma iter_size k n (w z:Fin n):nodes (iter k (app (var w)) (var z))=2*k+1.
Proof. induction k;cbn;lia. Qed.
Lemma rises_tower k x:rises k x=tower k x.
Proof. revert x;induction k;intro x;[reflexivity|cbn [rises];rewrite IHk;clear IHk;revert x;induction k;intro x;cbn;[reflexivity|rewrite IHk;reflexivity]]. Qed.
Theorem hidden k:reduces_to nat 4 (source_type k op seed) (result_type k op seed)/\
 normalb (result_type k op seed)=true/\nodes (result_type k op seed)=2*tower k 2+1.
Proof. split;[apply computes|split;[apply iter_normal|unfold result_type;rewrite iter_size,rises_tower;reflexivity]]. Qed.
End NeutralClassifierTowerSource.
Print Assumptions NeutralClassifierTowerSource.context_valid.
Print Assumptions NeutralClassifierTowerSource.sorted.
Print Assumptions NeutralClassifierTowerSource.normal_inputs.
Print Assumptions NeutralClassifierTowerSource.hidden.
