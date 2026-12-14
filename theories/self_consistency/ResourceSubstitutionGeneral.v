(** General EXTERNAL resource substitution over the original annotated syntax.
    Each context occurrence has its own replacement derivation, even when
    labels coincide. No target derivation, parser, or native program is assumed. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Logic.Eqdep_dec Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ResourceTyping ResourceAnalysisShift
  ResourceSubstitutionRegularity.
Import ListNotations.

Module ResourceSubstitutionGeneral.
Import ResourceTyping.ResourceTyping ResourceAnalysisShift.ResourceAnalysisShift
  ResourceSubstitutionRegularity.ResourceSubstitutionRegularity.

Definition substitute {n m} (sigma:nat->Term nat m) (M:Term nat n) :=
  replace (fun i=>sigma(StructuralCodes.fin_number i)) M.
Definition lifted {m} (sigma:nat->Term nat m) (i:nat) : Term nat(S m) :=
  match i with 0=>var fzero | S j=>shift(sigma j) end.
Definition Assignments selected {m} (sigma:nat->Term nat m)
  (G:context) (Ds:list context) :=
  Forall2 (fun p D=>Derives selected m D (sigma(fst p)) (snd p)) G Ds.

Lemma substitute_lambda n m sigma (ann:Term nat n) body :
  @substitute n m sigma (lam ann body)=
  lam (substitute sigma ann) (substitute(lifted sigma)body).
Proof.
  unfold substitute;cbn[replace];f_equal;apply replace_ext.
  intro i;dependent elimination i;reflexivity.
Qed.
Lemma bound_prefix_shift G D : bound(shifted G++D)=bound D.
Proof. induction G as[|[i A]G IH];cbn[shifted map fst snd bound];auto. Qed.
Lemma outer_app G D : outer(G++D)=outer G++outer D.
Proof. induction G as[|[i A]G IH];[reflexivity|];destruct i;cbn[List.app outer];now rewrite IH. Qed.
Lemma outer_shift G : outer(shifted G)=G.
Proof. exact(shift_context_zero_outer G). Qed.

Lemma derives_shift selected n G (M:Term nat n) A :
  Derives selected n G M A -> Derives selected(S n)(shifted G)(shift M)A.
Proof.
  intro H;destruct(proj1(infer_complete selected) _ _ _ _ H)as[d Hd].
  apply infer_sound with(d:=d).
  pose proof(infer_shift selected 0 n M d)as E.
  rewrite shift_term_zero in E;cbn[Nat.add]in E;rewrite Hd in E;exact E.
Qed.

Lemma assignments_app selected m sigma G D Ds :
  @Assignments selected m sigma(G++D)Ds ->
  exists Gs Es,Ds=Gs++Es /\ Assignments selected sigma G Gs /\ Assignments selected sigma D Es.
Proof.
  unfold Assignments;revert Ds;induction G as[|p G IH];intros Ds H.
  - exists [],Ds;repeat split;auto;constructor.
  - inversion H;subst;match goal with Htail:Forall2 _ (G++D) _ |- _=>
      destruct(IH _ Htail)as[Gs[Es[-> [HG HE]]]] end.
    exists(y::Gs),Es;split;[reflexivity|];split;[constructor;assumption|exact HE].
Qed.

(** The binder uses fresh variable witnesses at its own occurrences. Old
    replacements are shifted, so they add no resource at the fresh index. *)
Lemma lift_assignments selected m sigma G Ds :
  ContextForm G -> @Assignments selected m sigma(outer G)Ds ->
  exists Es,Assignments selected(lifted sigma)G Es /\
    bound(concat Es)=bound G /\ outer(concat Es)=concat Ds.
Proof.
  revert Ds;induction G as[|[i A]G IH];intros Ds Hforms Hassign.
  - inversion Hassign;subst;exists [];repeat split;constructor.
  - inversion Hforms as[|p G' HA HG];subst;destruct i.
    + cbn[outer]in Hassign.
      destruct(IH _ HG Hassign)as[Es[HE[Hb Ho]]].
      exists ([(0,A)]::Es);split.
      * constructor;[exact(resource_variable selected (S m) fzero A HA)|exact HE].
      * cbn[concat List.app bound outer];now rewrite Hb,Ho.
    + cbn[outer]in Hassign;inversion Hassign as[|p D xs rest Hp Htail];subst.
      destruct(IH rest HG Htail)as[Es[HE[Hb Ho]]].
      exists((shifted D)::Es);split.
      * constructor;[exact(derives_shift selected m D (sigma i) A Hp)|exact HE].
      * cbn[concat bound];rewrite bound_prefix_shift,outer_app,outer_shift,Hb,Ho;auto.
Qed.

Theorem resource_substitution selected :
  (forall n G M A,Derives selected n G M A ->
    forall m sigma Ds,@Assignments selected m sigma G Ds ->
    Derives selected m(concat Ds)(substitute sigma M)A) /\
  (forall n G u As,Arguments selected n G u As ->
    forall m sigma Ds,@Assignments selected m sigma G Ds ->
    Arguments selected m(concat Ds)(substitute sigma u)As).
Proof.
  apply resource_ind.
  - intros n m sigma Ds H;inversion H;subst;constructor.
  - intros n i A HA m sigma Ds H;inversion H;subst.
    match goal with Hnil:Forall2 _ [] _ |- _=>inversion Hnil;subst end.
    cbn[concat substitute replace fst snd];now rewrite app_nil_r.
  - intros n G ann body B Hbody IH m sigma Ds HA.
    destruct(lift_assignments selected m sigma G Ds
      (proj1(proj1(resource_forms selected) _ _ _ _ Hbody)) HA)as[Es[HE[Hb Ho]]].
    specialize(IH _ _ _ HE).
    pose proof(resource_lambda selected m(concat Es)(substitute sigma ann)
      (substitute(lifted sigma)body)B IH)as Hlam.
    rewrite Hb,Ho in Hlam;rewrite substitute_lambda;exact Hlam.
  - intros n G D f u As B Hf IHf Hu IHu m sigma Ds HA.
    destruct(assignments_app selected m sigma G D Ds HA)as[Gs[Es[-> [HG HE]]]].
    rewrite concat_app;cbn[substitute replace].
    eapply resource_application;[exact(IHf _ _ _ HG)|exact(IHu _ _ _ HE)].
  - intros n u m sigma Ds H;inversion H;subst;constructor.
  - intros n G D u A As Hu IHu Hargs IHargs m sigma Ds HA.
    destruct(assignments_app selected m sigma G D Ds HA)as[Gs[Es[-> [HG HE]]]].
    rewrite concat_app;constructor;[exact(IHu _ _ _ HG)|exact(IHargs _ _ _ HE)].
Qed.

(** Scoped indices are derived from the source proof, not imposed as an
    additional hypothesis on accepted beta redexes. *)
Definition ContextScoped n (G:context) := Forall(fun p=>fst p<n)G.
Lemma fin_number_bound n(i:Fin n) : StructuralCodes.fin_number i<n.
Proof. induction i;cbn[StructuralCodes.fin_number];lia. Qed.
Lemma outer_scoped n G : ContextScoped(S n)G -> ContextScoped n(outer G).
Proof.
  intro H;induction H as[|[i A]G Hi HG IH];[constructor|].
  destruct i;cbn[outer];[exact IH|constructor;[cbn[fst]in *;lia|exact IH]].
Qed.
Theorem resource_scopes selected :
  (forall n G M A,Derives selected n G M A -> ContextScoped n G) /\
  (forall n G u As,Arguments selected n G u As -> ContextScoped n G).
Proof.
  apply resource_ind.
  - intro n;constructor.
  - intros n i A HA;constructor;[apply fin_number_bound|constructor].
  - intros n G ann body B H IH;apply outer_scoped;exact IH.
  - intros n G D f u As B Hf HG Hu HD;apply Forall_app;auto.
  - intros n u;constructor.
  - intros n G D u A As Hu HG Hargs HD;apply Forall_app;auto.
Qed.
(** A total numerical adapter. The fallback is unreachable at every occurrence
    used by beta_assignments, by the independently proved resource_scopes. *)
Definition variable_at n i : Term nat n :=
  match StructuralCodes.decode_fin n i with Some j=>var j |None=>𝓤 0 end.
Lemma variable_at_fin n(i:Fin n) : variable_at n(StructuralCodes.fin_number i)=var i.
Proof. unfold variable_at;now rewrite StructuralCodes.fin_roundtrip. Qed.
Lemma decode_fin_exists n i : i<n -> exists j,StructuralCodes.decode_fin n i=Some j.
Proof.
  revert i;induction n as[|n IH];intros i Hi;[lia|].
  destruct i;[exists fzero;reflexivity|].
  destruct(IH i ltac:(lia))as[j Hj];exists(fsucc j);cbn[StructuralCodes.decode_fin];now rewrite Hj.
Qed.
Lemma variable_at_typed selected n i A : i<n -> TypeForm A ->
  Derives selected n [(i,A)](variable_at n i)A.
Proof.
  intros Hi HA;destruct(decode_fin_exists n i Hi)as[j Hj].
  unfold variable_at;rewrite Hj.
  replace i with(StructuralCodes.fin_number j)by(now apply StructuralCodes.fin_decode_number).
  exact(resource_variable selected n j A HA).
Qed.
Definition beta_assignment {n}(u:Term nat n)i :=
  match i with 0=>u |S j=>variable_at n j end.
Lemma substitute_beta n (body:Term nat(S n)) u :
  substitute(beta_assignment u)body=subst body u.
Proof.
  unfold substitute,subst;apply replace_ext.
  intro i;dependent elimination i;cbn[beta_assignment StructuralCodes.fin_number fin_match];
    [reflexivity|apply variable_at_fin].
Qed.

(** Replacement contexts are spliced at their original occurrence positions.
    Only a permutation relates this order to the beta-redex's concatenation. *)
Lemma beta_assignments selected n (u:Term nat n) G D :
  ContextForm G -> ContextScoped(S n)G ->
  Arguments selected n D u(bound G) ->
  exists Ds,Assignments selected(beta_assignment u)G Ds /\
    Permutation(concat Ds)(outer G++D).
Proof.
  revert D;induction G as[|[i A]G IH];intros D Hforms Hscope Hargs.
  - cbn[bound]in Hargs;inversion Hargs;subst.
    exists [];split;constructor.
  - inversion Hforms as[|p tail HA HG];subst.
    inversion Hscope as[|p tail Hi Hs];subst.
    destruct i.
    + cbn[bound]in Hargs.
      inversion Hargs as[|n' E F u' A' As' Hu Htail];subst.
      apply (Eqdep_dec.inj_pair2_eq_dec nat Nat.eq_dec) in H1;subst u'.
      destruct(IH _ HG Hs Htail)as[Ds[HD HP]].
      exists(E::Ds);split.
      * constructor;[exact Hu|exact HD].
      * cbn[concat outer].
        eapply Permutation_trans;[apply Permutation_app_head;exact HP|].
        rewrite !app_assoc.
        apply Permutation_app_tail;apply Permutation_app_comm.
    + cbn[bound]in Hargs.
      destruct(IH _ HG Hs Hargs)as[Ds[HD HP]].
      exists([(i,A)]::Ds);split.
      * constructor;[apply variable_at_typed;[cbn[fst]in Hi;lia|exact HA]|exact HD].
      * cbn[concat List.app outer];constructor;exact HP.
Qed.

Theorem beta_substitution selected n G D (body:Term nat(S n)) u B :
  Derives selected(S n)G body B -> Arguments selected n D u(bound G) ->
  exists H,Derives selected n H(subst body u)B /\ Permutation H(outer G++D).
Proof.
  intros Hb Hu.
  destruct(beta_assignments selected n u G D
    (proj1(proj1(resource_forms selected) _ _ _ _ Hb))
    (proj1(resource_scopes selected) _ _ _ _ Hb) Hu)as[Ds[HA HP]].
  exists(concat Ds);split;[|exact HP].
  rewrite <-substitute_beta.
  exact(proj1(resource_substitution selected) _ _ _ _ Hb _ _ _ HA).
Qed.
Theorem beta_certificate selected n G D (body:Term nat(S n)) u B :
  Derives selected(S n)G body B -> Arguments selected n D u(bound G) ->
  exists H d,infer selected(subst body u)d=Some(H,B) /\ Permutation H(outer G++D).
Proof.
  intros Hb Hu;destruct(beta_substitution _ _ _ _ _ _ _ Hb Hu)as[H[Ht HP]].
  destruct(proj1(infer_complete selected) _ _ _ _ Ht)as[d Hd].
  exists H,d;auto.
Qed.

Theorem accepted_beta_certificate selected n (ann:Term nat n) body u db ds K B :
  infer selected(app(lam ann body)u)(rapp(rabs db)ds)=Some(K,B) ->
  exists H d,infer selected(subst body u)d=Some(H,B) /\ Permutation H K.
Proof.
  intro H;cbn[infer rapp rabs]in H.
  destruct(infer selected body db)as[[G T]|]eqn:Hb;[|discriminate].
  change(match infer_args selected u(bound G)ds with
    Some D=>Some(outer G++D,T)|None=>None end=Some(K,B))in H.
  destruct(infer_args selected u(bound G)ds)as[D|]eqn:Hu;[|discriminate].
  inversion H;subst;apply beta_certificate.
  - eapply infer_sound;exact Hb.
  - eapply infer_args_sound;[intros;eapply infer_sound;eassumption|exact Hu].
Qed.

(** The source proof shape is reconstructed from acceptance, so the public
    corollary also covers arbitrary raw source certificates. *)
Theorem accepted_beta selected n (ann:Term nat n) body u input K B :
  infer selected(app(lam ann body)u)input=Some(K,B) ->
  exists H output,infer selected(subst body u)output=Some(H,B) /\ Permutation H K.
Proof.
  destruct input as[t|h fields];[discriminate|].
  destruct h as[t|h a];[destruct t;try discriminate|discriminate].
  destruct fields as[t|df ds];[discriminate|].
  destruct df as[t|h db];[discriminate|].
  destruct h as[t|h a];[destruct t;try discriminate|discriminate].
  exact(accepted_beta_certificate selected n ann body u db ds K B).
Qed.

Print Assumptions resource_substitution.
Print Assumptions resource_scopes.
Print Assumptions beta_substitution.
Print Assumptions beta_certificate.
Print Assumptions accepted_beta_certificate.
Print Assumptions accepted_beta.
End ResourceSubstitutionGeneral.
