(** Cardinal successor and the literal bounded matrix of Hw, evaluated
    with one arbitrary answer throughout. *)
From Hw Require Import Theories Syntax HSetoidSemantics HSetoidCardinalRelations
 HSetoidCardinalOperations HCardinalEAModel.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets
 RelativeCardOrdinals RelativeCardCore RelativeCardTerms RelativeCardZero RelativeCardAdjoin RelativeCardFresh RelativeCardFiniteCore.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation finite := (RelativeCardAdjoin.finite B M).
Local Abbreviation empty := (RelativeCardOrdinals.empty_set B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation ext := (hs_extend M).
Definition successor x y := J(exists s,RelativeCardOrdinals.successor B M x s /\ RelativeCardZero.equivalent B M s y).
Lemma successor_read v : reads v hcs_successor_template <-> successor (v 0)(v 1).
Proof.
 unfold hcs_successor_template,successor. rewrite RelativeHLogic.existential.
 apply RelativeR.congr. split;intros[s h];exists s.
 - now rewrite RelativeHLogic.conjunction,RelativeCardTerms.adjoin_read,RelativeCardZero.equiv_read in h.
 - now rewrite RelativeHLogic.conjunction,RelativeCardTerms.adjoin_read,RelativeCardZero.equiv_read.
Qed.
Theorem on_finite p v (wf:formula_wf TH p=true) a (ca:core a)(fa:finite a)
 (base:forall e,core e -> empty e -> reads(ext e v)p)
 (step:forall x y,core x -> core y -> successor x y -> reads(ext x v)p -> reads(ext y v)p):
 reads(ext a v)p.
Proof.
 apply(RelativeCardAdjoin.eliminate B M hm a ca fa (fun x=>reads(ext x v)p)).
 - exists p,v;split;[exact wf|reflexivity].
 - intros e he. apply base;[|exact he]. apply(RelativeCardCore.subset_core B M hm e a);[|exact ca].
   intros z ze no;exact(he z ze).
 - intros x u y xa ua join px.
   pose proof(RelativeCardCore.subset_core B M hm x a xa ca)as cx.
   pose proof(RelativeCardCore.member_core B M hm u a ua ca)as cu.
   pose proof(RelativeCardCore.subset_core B M hm y a
    (RelativeCardAdjoin.join_included B M hm x u y a xa ua join)ca)as cy.
   apply RelativeHLogic.stable;intro deny.
   assert(fresh:R u x->B).
   { intro ux. apply deny. assert(eqv:forall i,E(ext x v i)(ext y v i)).
     { intros[|i];[exact(RelativeCardFresh.same_old B M hm x u y join ux)|apply RelativeHLogic.refl,hm]. }
     exact(proj1(RelativeDomain.proper B M hm p (ext x v)(ext y v) eqv)px). }
   apply deny,(step x y cx cy);[|exact px]. intro reject.
   apply(RelativeCardTerms.succ_total B M hm x cx);intros[s [_ sx]].
   apply reject;exists s;split;[exact sx|exact(RelativeCardFresh.fresh_bijection B M hm x u s y cx cu fresh sx join)].
Qed.
Definition matrix p t0 t1 rho x := reads(ext x(ext t0(ext t1 rho)))(hcm_induction_body p).
Theorem formula_induction p v (wf:formula_wf TH p=true)
 (base:forall e,core e -> empty e -> reads(ext e v)p)
 (step:forall x y,core x -> core y -> successor x y -> reads(ext x v)p -> reads(ext y v)p):
 forall a,core a -> reads(ext a v)p.
Proof. intros a ca. exact(on_finite p v wf a ca (RelativeCardFiniteCore.core_finite B M hm a ca)base step). Qed.

Theorem hce_induction p (accepted:delta0b TEA p=true) t0 t1 rho :
 (forall e,core e -> empty e -> matrix p t0 t1 rho e) ->
 (forall x y,core x -> core y -> successor x y -> matrix p t0 t1 rho x -> matrix p t0 t1 rho y) ->
 forall a,core a -> matrix p t0 t1 rho a.
Proof.
 exact(formula_induction (hcm_induction_body p) (ext t0(ext t1 rho))
   (hcm_induction_body_language p accepted)).
Qed.
End Objects.
Print Assumptions successor_read.
Print Assumptions on_finite.
Print Assumptions hce_induction.
