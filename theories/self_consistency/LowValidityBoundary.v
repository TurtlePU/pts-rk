(** The low Bottom used by Valid does not provide arbitrary higher-rank
    elimination. This is a metatheorem about every term of the ORIGINAL PTS,
    proved by normalization and typing inversion, not a failed test program.
    It is a boundary of this interface, not an impossibility theorem for
    different source invariants or internal consistency. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Inversions
  Reduction AbstractRewriting DefEq.
From PTSrk.NormalizationComplexity Require Import Greedy.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRStructural.
From PTSrk.SelfConsistency Require Import LowValidityNormalForms.

Module LowValidityBoundary.
Import CommonCodes Core Structural.

Definition bottom {n} : Term nat n := Π (𝓤 0) (var fzero).
Lemma bottom_is_existing {n} : @bottom n = lift_closed Bottom.
Proof. reflexivity. Qed.
Lemma bottom_sorted {n} (G:Ctx nat n) : Typed G bottom (𝓤 1).
Proof. apply (tPi (a:=0) (b:=0)); [apply tU|exact(tV (G & 𝓤 0) fzero)]. Qed.

Definition boundary_context p : Ctx nat 2 := (ε & 𝓤 p) & bottom.
Definition target : Term nat 2 := var (fsucc fzero).
Lemma boundary_context_wf p : @wf nat RankSorts 2 (boundary_context p).
Proof.
 unfold boundary_context; apply(wf_cons 1); [apply(wf_cons 0); [constructor|apply tU]|apply bottom_sorted].
Qed.
Lemma target_sorted p : Typed (boundary_context p) target (𝓤 p).
Proof. exact(tV (boundary_context p) (fsucc fzero)). Qed.

Lemma normal_reduct_equal {n} (t u:Term nat n) :
 normalb t=true -> t ↠ᵝ u -> t=u.
Proof.
 intros N H; destruct H; [reflexivity|].
 exfalso; eapply normalb_sound; eassumption.
Qed.
Lemma normal_equiv_equal {n} (t u:Term nat n) :
 normalb t=true -> normalb u=true -> t =ᵝ u -> t=u.
Proof.
 intros Nt Nu E; apply def_equiv_prop in E; destruct E as[w[Ht Hu]].
 transitivity w; [eapply normal_reduct_equal|symmetry;eapply normal_reduct_equal]; eassumption.
Qed.
Lemma product_not_sort {n} (A:Term nat n) B r : ~ (Π A B =ᵝ 𝓤 r).
Proof.
 intro E; apply def_equiv_prop in E; destruct E as[w[Hp Hs]].
 assert(𝓤 r=w)by(eapply normal_reduct_equal;[reflexivity|exact Hs]); subst w.
 apply rtc_Π_repr in Hp; destruct Hp as[A'[B' H]]; discriminate.
Qed.
Lemma product_not_variable {n} (A:Term nat n) B (i:Fin n) :
 ~ (Π A B =ᵝ var i).
Proof.
 intro E; apply def_equiv_prop in E; destruct E as[w[Hp Hv]].
 assert(var i=w)by(eapply normal_reduct_equal;[reflexivity|exact Hv]); subst w.
 apply rtc_Π_repr in Hp; destruct Hp as[A'[B' H]]; discriminate.
Qed.
Lemma zero_not_product {n} (G:Ctx nat n) V A B :
 @wf nat RankSorts n G -> Typed G V (𝓤 0) -> ~ (V =ᵝ Π A B).
Proof.
 intros W HV E; apply def_equiv_prop in E; destruct E as[w[Hv Hp]].
 apply rtc_Π_repr in Hp; destruct Hp as[A'[B' ->]].
 pose proof(subject_reduction' _ _ _ HV W Hv)as H.
 apply Π_inversion in H; destruct H as[a[b[r[R[HA[HB Hr]]]]]].
 apply equiv_𝓤_inversion in Hr; subst r; change(0=Nat.max(S a)b)in R; lia.
Qed.

(** In the explicit context X:U_p,h:Bottom, a normal non-lambda can only
    have a sort type, the type of h itself, or a type of rank zero. In the
    application case h may be used once; its result cannot be a product. *)
Lemma normal_nonlambda_type p : forall (t T:Term nat 2),
 normalb t=true -> isLambda t=false -> Typed (boundary_context p) t T ->
 (exists r,T =ᵝ 𝓤 r) \/ T =ᵝ bottom \/
 (exists V,Typed (boundary_context p) V (𝓤 0) /\ T =ᵝ V).
Proof.
 fix IH 1; intros t T N L H; dependent elimination t.
 - apply 𝓤_inversion in H; destruct H as[r[Hr E]]; left; now exists r.
 - apply Π_inversion in H; destruct H as[a[b[r[Hr[HA[HB E]]]]]]; left; now exists r.
 - apply var_inversion in H; dependent elimination f as[fzero|fsucc f].
   + right; left; exact H.
   + dependent elimination f as[fzero|fsucc f]; [left;exists p;exact H|dependent elimination f].
 - discriminate L.
 - cbn[normalb]in N; apply andb_true_iff in N; destruct N as[Nf Nl].
   apply andb_true_iff in Nf; destruct Nf as[Nf Nu].
   apply negb_true_iff in Nl.
   apply app_inversion in H; destruct H as[U[B[Hf[Hu E]]]].
   match type of Hf with @typ _ _ _ _ ?f _ => rename f into function_term end.
   match type of Hu with @typ _ _ _ _ ?u _ => rename u into argument_term end.
   destruct(IH function_term (Π U B) Nf Nl Hf)as[[r Hr]|[Hb|[V[HV HE]]]].
   + exfalso; now apply(product_not_sort U B r).
   + apply equiv_Π_inversion in Hb; destruct Hb as[HU HB].
     right;right;exists argument_term;split.
     * eapply tConv;[exact Hu|apply tU|exact HU].
     * transitivity(subst B argument_term);[exact E|].
       change(replace(fin_match argument_term(@var nat 2))B =ᵝ
         replace(fin_match argument_term(@var nat 2))(var fzero)).
       apply replace_equiv; exact HB.
   + exfalso; eapply zero_not_product;[apply boundary_context_wf|exact HV|symmetry;exact HE].
Qed.

Lemma variable_target_nonlambda {n} (G:Ctx nat n) t (i:Fin n) :
 Typed G t(var i) -> isLambda t=false.
Proof.
 intro H; destruct t; try reflexivity.
 exfalso; apply λ_inversion in H; destruct H as[r[B[HA[Ht E]]]].
 eapply product_not_variable; symmetry;exact E.
Qed.
Theorem normal_high_target_absent p t :
 p>0 -> normalb t=true -> ~ Typed(boundary_context p)t target.
Proof.
 intros Hp N H.
 destruct(normal_nonlambda_type p t target N (variable_target_nonlambda _ _ _ H) H)
 as[[r Hr]|[Hb|[V[HV HE]]]].
 - apply(normal_equiv_equal target (𝓤 r) eq_refl eq_refl)in Hr; discriminate.
 - apply(normal_equiv_equal target bottom eq_refl eq_refl)in Hb; discriminate.
 - pose proof(type_stability _ _ _ _ _ (target_sorted p) HV (boundary_context_wf p) HE)as E.
   apply equiv_𝓤_inversion in E; lia.
Qed.
Theorem high_target_absent p t : p>0 -> ~ Typed(boundary_context p)t target.
Proof.
 intros Hp H.
 destruct(LowValidityNormalForms.LowValidityNormalForms.typed_normal_form
   (boundary_context p)t target(boundary_context_wf p)H)as[u[Nu Hu]].
 exact(normal_high_target_absent p u Hp Nu Hu).
Qed.

Definition explosion_type p : Term nat 0 :=
 Π (𝓤 p) (Π bottom (var(fsucc fzero))).
Theorem no_high_explosion p t : p>0 -> ~ Typed ε t(explosion_type p).
Proof.
 intros Hp H.
 pose proof(lift_closed_typed(boundary_context p)t(explosion_type p)H)as Hf.
 pose proof(tApp Hf(target_sorted p))as HX.
 change(Typed(boundary_context p)(app(lift_closed t)target)
   (Π bottom(var(fsucc(fsucc fzero)))))in HX.
 pose proof(tApp HX(tV(boundary_context p)fzero))as HH.
 change(Typed(boundary_context p)(app(app(lift_closed t)target)(var fzero))target)in HH.
 exact(high_target_absent p _ Hp HH).
Qed.
End LowValidityBoundary.
Print Assumptions LowValidityBoundary.high_target_absent.
Print Assumptions LowValidityBoundary.no_high_explosion.
