(** At a fixed original PTS type, ordinary substitution into a normal
    classifier can expose a product after arbitrarily many sequential
    head steps, all of which fit in one bottom-up sweep. *)
From Stdlib Require Import Lia.
From PTSrk Require Import -(notations) Syntax Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Greedy.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StandardReduction.
Module WorkerTypedHeadClock.
Import StandardReduction.StandardReduction.
Definition product {n}:Term nat n:=Π (𝓤 0) (𝓤 0).
Definition domain {n}:Term nat n:=Π (𝓤 1) (𝓤 1).
Definition identity {n}:Term nat n:=lam (𝓤 1) (var fzero).
Fixpoint family k:Term nat 1:=match k with 0=>product|S j=>app (var fzero)(family j) end.
Fixpoint wrapped k:Term nat 0:=match k with 0=>product|S j=>app identity (wrapped j) end.
Lemma product_typed n (G:Ctx nat n):@typ nat RankSorts n G product (𝓤 1).
Proof. eapply typ_Π with (ℓₜ:=0)(ℓᵤ:=0);[constructor|constructor|];reflexivity. Qed.
Lemma domain_typed:@typ nat RankSorts 0 ε domain (𝓤 1).
Proof. eapply typ_Π with (ℓₜ:=0)(ℓᵤ:=0);[constructor|constructor|];reflexivity. Qed.
Lemma identity_typed:@typ nat RankSorts 0 ε identity domain.
Proof. eapply typ_λ with (ℓ:=0);[constructor;reflexivity|exact (typ_var fzero)]. Qed.
Lemma family_typed k:@typ nat RankSorts 1 (cons ε domain) (family k) (𝓤 1).
Proof. induction k as [|k IH];[apply product_typed|].
 change (@typ nat RankSorts 1 (cons ε domain)(app(var fzero)(family k))(subst (𝓤 1)(family k))).
 eapply typ_app;[exact (typ_var fzero)|exact IH].
Qed.
Lemma wrapped_typed k:@typ nat RankSorts 0 ε (wrapped k) (𝓤 1).
Proof. induction k as [|k IH];[apply product_typed|].
 change (@typ nat RankSorts 0 ε (app identity (wrapped k))(subst (𝓤 1)(wrapped k))).
 eapply typ_app;[exact identity_typed|exact IH]. Qed.
Lemma family_normal k:Greedy.normalb(family k)=true.
Proof. induction k;[reflexivity|cbn [family Greedy.normalb Greedy.isLambda];rewrite IHk;reflexivity]. Qed.
Lemma substituted k:subst (family k) identity=wrapped k.
Proof. induction k;[reflexivity|cbn [family wrapped];change (app identity (subst (family k) identity)=app identity (wrapped k));rewrite IHk;reflexivity]. Qed.
Lemma one_round k:Greedy.greedy (wrapped k)=product.
Proof. induction k as [|k IH];[reflexivity|cbn [wrapped Greedy.greedy];rewrite IH;reflexivity]. Qed.
Definition route:forall k,Head (wrapped k) product.
Proof. induction k as [|k rest];[apply head_refl|apply (head_cons _ (wrapped k) _);[reflexivity|exact rest]]. Defined.
Lemma exact_length k t v (path:@Head 0 t v):t=wrapped k -> v=product -> head_count path=k.
Proof.
 revert k;induction path as [t|t u v first tail IH];intros [|k] same end0.
 - reflexivity.
 - rewrite end0 in same;discriminate.
 - subst t;discriminate.
 - subst t;cbn [head_count];change (Some(wrapped k)=Some u) in first;injection first as e;f_equal;apply IH;[symmetry;exact e|exact end0].
Qed.
Theorem separation k:
 @typ nat RankSorts 0 ε domain (𝓤 1) /\ @typ nat RankSorts 0 ε identity domain /\
 @typ nat RankSorts 1 (cons ε domain)(family k)(𝓤 1) /\ Greedy.normalb (family k)=true /\ Greedy.normalb (@identity 0)=true /\
 @typ nat RankSorts 0 ε (subst (family k) identity)(𝓤 1) /\ Greedy.greedy (subst (family k) identity)=product /\
 (forall p:Head (subst (family k)identity) product,head_count p=k) /\ inhabited (Head (subst (family k)identity) product).
Proof. rewrite substituted;repeat split;auto using domain_typed,identity_typed,family_typed,family_normal,wrapped_typed,one_round.
 - intro p;exact (exact_length _ _ _ p eq_refl eq_refl).
 - exact (route k).
Qed.
End WorkerTypedHeadClock.
Print Assumptions WorkerTypedHeadClock.separation.
