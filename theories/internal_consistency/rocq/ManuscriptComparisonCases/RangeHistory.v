(** Restrict the height induction to the funded prefix of a finite tower.
    Outside this prefix a digit need not represent a stage of the tower. *)
From Stdlib Require Import List.
From ManuscriptHeightComparison Require History DepthQuery.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticLogicalDeductions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Local Abbreviation rn:=rename_term.
Definition guard A top:=Imp(Le(Var 0)(shift_term top))A.
Lemma prefix G A r top (prior:derives G(before(guard A top)r))(paid:derives G(Le r top)):
 derives G(before A r).
Proof.
 pose proof(fresh_all _ _ prior)as P;pose proof(renaming _ _ S paid)as W.
 apply all_intro,imp_intro,imp_intro.
 eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[relax P|apply under,here]|apply here]|].
 eapply transitive;[apply under,here|relax W].
Qed.
Lemma guard_ren A top f:rename_formula(lift_rename f)(guard A top)=guard(rename_formula(lift_rename f)A)(rn f top).
Proof. unfold guard;cbn[rename_formula];rewrite ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Local Abbreviation prop:=ManuscriptHeightComparison.History.property.
Theorem through G e V H top
 (step:forall J f r,mv G J f -> derives J(Le r(rn f top)) ->
  derives J(ManuscriptHeightComparison.History.prior(act f e)(rn f V)(rn f H)r) -> derives J(DepthQuery.level(act f e)(rn f V)(rn f H)r)):
 derives G(All(guard(prop e V H)top)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply bounded_imp;[constructor|apply DepthQuery.small]|].
 apply all_intro,imp_intro,imp_intro.
 eapply(step _ S(Var 0));[intros A v;apply under,under,renaming;exact v|apply here|].
 apply(prefix _ _ _ (shift_term top));[|apply here].
 unfold insert,past in *;rewrite <-ManuscriptHeightComparison.History.property_ren,<-guard_ren;apply under,here.
Qed.
Lemma read G e V H top r (P:derives G(All(guard(prop e V H)top)))(fits:derives G(Le r top)):
 derives G(DepthQuery.level e V H r).
Proof.
 pose proof(all_elim _ _ r P)as D.
 change(derives G(Imp(Le r(subst_term(replace_zero r)(shift_term top)))(inst r(prop e V H))))in D.
 rewrite ArithmeticEquality.instantiate_shift_term,ManuscriptHeightComparison.History.inst_level in D;exact(imp_elim _ _ _ D fits).
Qed.
Print Assumptions through.
