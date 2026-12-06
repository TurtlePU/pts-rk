(** Local natural deduction in the original H Hilbert calculus. All witness
    terms used by these rules are object variables. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Export Syntax Theories Hilbert HilbertContext HilbertSubstitution
 LogicalCertificates MM0PrimitiveLogic PropositionalSeeds HOrdinalGraphs.
Import ListNotations.
Set Implicit Arguments.

Lemma pair G p q (hp:h_context_derives G p) (hq:h_context_derives G q) :
 h_context_derives G (And p q).
Proof.
 apply mmc_not_intro.
 - cbn [formula_wf]. now rewrite (h_context_language hp),(h_context_language hq).
 - eapply mmc_contradiction;[apply mmc_context_cons,hq| |reflexivity].
   eapply HC_mp;[apply HC_assumption;[now left|cbn [formula_wf];
     now rewrite (h_context_language hp),(h_context_language hq)]|apply mmc_context_cons,hp].
Qed.

Lemma witness G p t (wt:term_wf TH t=true) (wp:formula_wf TH p=true)
 (row:h_context_derives G (subst0 t p)) : h_context_derives G (Ex p).
Proof.
 apply mmc_not_intro;[exact wp|].
 eapply mmc_contradiction;[apply mmc_context_cons,row| |reflexivity].
 exact (h_context_all_elim (p:=Not p) (Gamma:=All (Not p)::G) t
   (@HC_assumption (All (Not p)::G) (All (Not p)) (or_introl eq_refl) wp) wt).
Qed.

Lemma open_witness G p q (found:h_context_derives G (Ex p))
 (next:h_context_derives (p::map (ren S) G) (ren S q))
 (wq:formula_wf TH q=true) : h_context_derives G q.
Proof.
 pose proof (h_context_language found) as wp. change (formula_wf TH p=true) in wp.
 apply mmc_reductio;[exact wq|].
 eapply mmc_contradiction;[|apply mmc_context_cons,found|reflexivity].
 apply HC_generalize,mmc_not_intro;[exact wp|].
 eapply mmc_contradiction;[|apply HC_assumption;[now right;left|change (formula_wf TH (ren S q)=true);now rewrite formula_wf_ren]|reflexivity].
 eapply mmc_context_monotone;[exact next|].
 intros u [<-|hu];cbn;auto.
Qed.

Lemma cases G p q r (alt:h_context_derives G (Or p q))
 (l:h_context_derives (p::G) r) (rr:h_context_derives (q::G) r) :
 h_context_derives G r.
Proof.
 pose proof (h_context_language alt) as wf. cbn [Or formula_wf] in wf.
 apply andb_true_iff in wf as [wp wq].
 pose proof (h_context_language l) as wr.
 apply mmc_reductio;[exact wr|].
 eapply mmc_contradiction;[|apply HC_assumption;[now left|exact wr]|reflexivity].
 eapply HC_mp;[apply mmc_context_cons,h_context_deduction;[exact wq|exact rr]|].
 eapply HC_mp;[apply mmc_context_cons,alt|].
 apply mmc_not_intro;[exact wp|].
 eapply mmc_contradiction;[|apply HC_assumption;[now right;left|exact wr]|reflexivity].
 eapply mmc_context_monotone;[exact l|]. intros u [<-|hu];cbn;auto.
Qed.

(** [h_instance] keeps substitution local to the argument list, even for
    the five-lift formula defining addition. *)
Ltac language :=
 cbn [formula_wf term_wf And Iff Ex Or subset mem empty successor];
 repeat rewrite andb_true_iff; repeat split;
 first [assumption | reflexivity | apply h_instance_language;[assumption|repeat constructor]].
Ltac normalize_h :=
 repeat first [progress cbn [map ren ren_term subst subst_term up_ren up_subst single
                           And Iff Ex Or mem subset empty successor h_false]
              | rewrite h_instance_ren by (assumption || reflexivity)
              | rewrite h_instance_subst by (assumption || reflexivity)].
Ltac normalize_h_in H :=
 repeat first [progress cbn [map ren ren_term subst subst_term up_ren up_subst single
                           And Iff Ex Or mem subset empty successor h_false] in H
              | rewrite h_instance_ren in H by (assumption || reflexivity)
              | rewrite h_instance_subst in H by (assumption || reflexivity)].
Ltac use_at H i K :=
 pose proof (h_context_all_elim (Var i) H eq_refl) as K;
 unfold subst0 in K;normalize_h_in K.

Ltac push_all G p :=
 repeat match goal with H:h_context_derives ?D _ |- _ =>
   constr_eq G D;let K:=fresh in pose proof (mmc_context_cons p H) as K;
   clear H;rename K into H
 end.
Ltac move_all G :=
 repeat match goal with H:h_context_derives ?D _ |- _ =>
   constr_eq G D;let K:=fresh in pose proof (mmc_context_renaming H S) as K;
   clear H;rename K into H
 end.
Ltac tidy :=
 repeat match goal with H:h_context_derives _ _ |- _ => progress normalize_h_in H end;
 normalize_h.
Ltac name_head nm := match goal with |- h_context_derives (?p::?G) _ =>
 assert (nm:h_context_derives (p::G) p) by (apply HC_assumption;[now left|language]) end.
Ltac intro_h nm := match goal with |- h_context_derives ?G (Imp ?p _) =>
 apply h_context_deduction;[language|];push_all G p;name_head nm end.
Ltac all_h := match goal with |- h_context_derives ?G (All _) =>
 apply HC_generalize;move_all G;tidy end.
Ltac open_h H nm := match goal with |- h_context_derives ?G ?q =>
 eapply open_witness;[exact H| |language];clear H;
 match goal with |- h_context_derives (?p::?D) _ =>
 move_all G;push_all D p;tidy;name_head nm end end.
Ltac raa_h nm := match goal with |- h_context_derives ?G ?p =>
 apply mmc_reductio;[language|];push_all G (Not p);name_head nm end.
Ltac at_var i := eapply witness with (t:=Var i);[reflexivity|language|unfold subst0;normalize_h].
Ltac bring pr nm := match goal with |- h_context_derives ?G _ =>
  pose proof (@HC_theorem G _ pr) as nm end.
Ltac claim nm f := match goal with |- h_context_derives ?G _ =>
  assert (nm : h_context_derives G f) end.
Lemma choose_left G p q (hp:h_context_derives G p) (wq:formula_wf TH q=true) :
 h_context_derives G (Or p q).
Proof.
 apply h_context_deduction;[exact (h_context_language hp)|].
 eapply mmc_contradiction;[apply mmc_context_cons,hp|apply HC_assumption;[now left|exact (h_context_language hp)]|exact wq].
Qed.
Ltac case_h H nm := match goal with |- h_context_derives ?G _ =>
 eapply cases;[exact H| |];clear H;
 match goal with |- h_context_derives (?p::?D) _ => push_all G p;name_head nm end end.
