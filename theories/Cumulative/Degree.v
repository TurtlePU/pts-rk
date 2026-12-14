(** Cost bounds use a small classifier of each head. Quantifying over
    every classifier would give no finite bound even for a fixed redex.
    We work in the largest system, which includes both smaller ones. *)
From Stdlib Require Import PeanoNat Lia.
From PTSrk.Cumulative Require Export Rules.
From PTSrk.Cumulative Require Import Spectrum Heads.

Local Existing Instance Full.cumulative.
Local Existing Instance Full.cumulative_total.

Definition degree {n} (G : Ctx nat n) t d :=
  exists T r, r <= d /\ Full.extended G t T /\ Full.extended G T (𝓤 r).

Lemma degree_reduct {n} (G : Ctx nat n) t u d :
  wf G -> degree G t d -> t ↠ᵝ u -> degree G u d.
Proof.
  intros w [T [r [le [ht hT]]]] p. exists T, r. split; [exact le |].
  split; [eapply subject_reduction'; eassumption | exact hT].
Qed.

(** Alternative product classifiers agree at the first domain. Reducing
    just the chosen classifier exposes a usable product at its own rank. *)
Lemma expose {n} (G : Ctx nat n) f A B T :
  wf G -> Full.extended G f (Π A B) -> Full.extended G f T ->
  exists C D, T ↠ᵝ Π C D /\ A =ᵝ C.
Proof.
  intros w hf ht.
  assert (view : exists D, T =ᵝ Π A D).
  { destruct (all_sorts f G T w ht) as [[R [_ exactR]] | [p [m [_ cover]]]].
    - exists B. transitivity R; [exact (exactR _ ht) | symmetry; exact (exactR _ hf)].
    - destruct (cover _ ht) as [k [_ tk]], (cover _ hf) as [l [_ fl]].
      destruct p as [|C p].
      + exfalso. apply (sort_not_product l A B). symmetry; exact fl.
      + exists (fill p k). destruct (equiv_Π_inversion _ _ _ _ fl) as [ac _].
        transitivity (Π C (fill p k)); [exact tk |]. cong_simple. symmetry; exact ac. }
  destruct view as [V e]. apply def_equiv_prop in e as [U [tu pu]].
  destruct (rtc_Π_repr _ _ _ pu) as [C [D ->]]. exists C, D.
  split; [exact tu |]. destruct (rtc_Π_inversion _ _ _ _ pu) as [ac _].
  apply def_equiv_prop. exists C. split; [exact ac | constructor].
Qed.

Lemma expose_sort {n} (G : Ctx nat n) t j T :
  wf G -> Full.extended G t (𝓤 j) -> Full.extended G t T ->
  exists k, T ↠ᵝ 𝓤 k.
Proof.
  intros w hj ht. assert (view : exists k, T =ᵝ 𝓤 k).
  { destruct (all_sorts t G T w ht) as [[R [_ exactR]] | [p [m [_ cover]]]].
    - exists j. transitivity R; [exact (exactR _ ht) | symmetry; exact (exactR _ hj)].
    - destruct (cover _ ht) as [k [_ tk]], (cover _ hj) as [l [_ jl]].
      destruct p as [|C p]; [exists k; exact tk |].
      exfalso. exact (sort_not_product _ _ _ jl). }
  destruct view as [k e]. apply def_equiv_prop in e as [U [tu ku]].
  apply sort_reduct in ku as ->. now exists k.
Qed.

Lemma retarget {n} (G : Ctx nat n) t T U r :
  wf G -> Full.extended G t T -> Full.extended G T (𝓤 r) -> T ↠ᵝ U ->
  Full.extended G t U /\ Full.extended G U (𝓤 r).
Proof.
  intros w ht hT p.
  pose proof (@subject_reduction' nat _ _ Full.cumulative Full.cumulative_total
                _ _ _ hT w p) as hU. split; [|exact hU].
  eapply typ_conv; [exact ht | exact hU |].
  apply def_equiv_prop. exists U. split; [exact p | constructor].
Qed.

Theorem application_degree {n} (G : Ctx nat n) f u T d :
  wf G -> Full.extended G (f $ u) T -> degree G f d ->
  (exists a, a < d /\ degree G u a) /\ degree G (f $ u) d.
Proof.
  intros w h [R [r [le [hf hr]]]].
  destruct (app_inversion Full.cumulative _ _ _ h) as [A [B [tf [hu _]]]].
  destruct (expose G f A B R w tf hf) as [C [D [p same]]].
  destruct (retarget G f R _ r w hf hr p) as [func hp].
  destruct (Π_inversion Full.cumulative _ _ _ hp) as [a [b [k [bd [hc [hd e]]]]]].
  apply equiv_𝓤_inversion in e. change (Nat.max (S a) b <= k) in bd.
  assert (arg : Full.extended G u C) by (eapply typ_conv; eassumption).
  split.
  - exists a. split; [lia |]. exists C, a. auto.
  - exists (D ◁ u), b. split; [lia |]. split; [eapply typ_app; eassumption |].
    eapply substitution_lemma with (U:=C) (T:=𝓤 b); eassumption.
Qed.

Theorem lambda_positive {n} (G : Ctx nat n) A b d :
  wf G -> degree G (lam A b) d -> 0 < d.
Proof.
  intros w [T [r [le [h ht]]]].
  destruct (λ_inversion Full.cumulative _ _ _ h) as [a [B [ha [hb e]]]].
  destruct (expose G (lam A b) A B T w (typ_λ a ha hb) h) as [C [D [p _]]].
  destruct (retarget G _ _ _ r w h ht p) as [_ hp].
  destruct (Π_inversion Full.cumulative _ _ _ hp) as [i [j [k [bd [_ [_ eq]]]]]].
  apply equiv_𝓤_inversion in eq. change (Nat.max (S i) j <= k) in bd. lia.
Qed.

Print Assumptions application_degree.
