(** Four original EA base schemes, including the powerset equation for
    exponent zero, in the published cardinal translation. *)
From Hw Require Import Theories Syntax HSetoidSemantics HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets
 RelativeCardOrdinals RelativeCardCore RelativeCardTerms RelativeCardValues RelativeCardZero RelativeCardIdentity.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation r := (RelativeRecovery.interpret B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation empty_set := (RelativeCardOrdinals.empty_set B M).
Local Abbreviation tm := (hs_term_denote M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Lemma power_empty z w p s (ez:empty_set z) (ew:empty_set w)
  (power:RelativeCardCore.power B M z p)(next:RelativeCardOrdinals.successor B M w s) : E p s.
Proof.
  apply RelativeCardSets.extensional;[exact hm|]. intro x. rewrite (power x),(next x). split.
  - intro small. apply RelativeR.unit;left. apply RelativeCardSets.extensional;[exact hm|].
    intro a;split;intros edge no;[exact (ez a (small a edge))|exact (ew a edge)].
  - intros choices a ax no. apply choices. intros [eq|xw];[|exact (ew x xw)].
    exact (ew a (proj1 (RelativeHLogic.mem_congr B M hm a a x w (refl a) eq) ax)).
Qed.
Variable l u : term.
Variable v:hs_valuation M.
Variable cl:core (tm v l).
Variable cu:core (tm v u).
Variable env:forall i,core (v i).
Lemma equality_refl a : r v (hcf_translate l u (Eq a a)).
Proof.
  apply RelativeCardZero.expression. intro no. apply (RelativeCardTerms.total B M hm l u a v cl cu env).
  intros [x [cx val]]. apply no. exists x,x. split;[exact val|]. split;[exact val|].
  apply RelativeCardZero.equiv_read,RelativeCardIdentity.reflexive;assumption.
Qed.
Theorem exponent_zero : r v (hcf_translate l u (Eq (exp2 zero) one)).
Proof.
  apply RelativeCardZero.expression. intro no.
  apply (RelativeCardTerms.total B M hm l u (exp2 zero) v cl cu env). intros [p [cp actual]].
  apply (RelativeCardTerms.total B M hm l u one v cl cu env). intros [s [cs unit]].
  apply no. exists p,s. split;[exact actual|]. split;[exact unit|]. apply RelativeCardZero.equiv_read.
  apply (RelativeCardIdentity.from_equality B M hm p s cp). intro deny.
  apply RelativeCardTerms.unary_value in actual. apply actual. intros [z [ez power]].
  apply RelativeCardTerms.unary_value in unit. apply unit. intros [w [ew next]].
  exact (power_empty z w p s ez ew power next deny).
Qed.
Theorem four_schemes i a b p (index:i=1 \/ i=5 \/ i=7 \/ i=9)
  (law:ea_base_formula i a b=Some p) : r v (hcf_translate l u p).
Proof.
  destruct index as [idx | [idx | [idx | idx]]];subst i;injection law;intros <-.
  - apply RelativeCardZero.successor_nonzero,hm.
  - apply RelativeCardZero.multiply_zero;assumption.
  - apply exponent_zero.
  - apply RelativeCardZero.order_zero.
Qed.
End Objects.
Print Assumptions equality_refl.
Print Assumptions four_schemes.
