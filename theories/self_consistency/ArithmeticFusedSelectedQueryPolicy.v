(** Carry a fixed arithmetic source certificate in the observer. Its
    unused tail stores the original EA valuation. At every recursive site
    the two query tables and their capacity agree with the same evaluated
    source, including under arbitrary object substitutions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticFormulaSubstitution ArithmeticSubstitutionComposition ArithmeticFiniteSetActions ArithmeticRankedOccurrenceInduction
 ArithmeticUniformSweepSite ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedLive ArithmeticFusedSelectedQueryStart
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQueryPolicy.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation repl:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Definition wire (p:fs) (i:nat):=if Nat.ltb i 32 then p i else Var(i-32).
Definition env (p:fs) i:=p(32+i).
Definition physical (q:fs) i:=q(8+i).
Definition certificate (A:formula)(original p:fs):=let rho:=env p in
 And(Eq(p 29)(st rho(original 29)))(And(Eq(p 30)(st rho(original 30)))(And(Eq(p 31)(st rho(original 31)))(subst_formula rho A))).
Definition gate A (original:fs) (HA:bounded A):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine (ArithmeticRankedOccurrenceInduction.Motive (fun q _ _ _ _ _ _=>certificate A original (physical q)) _ _ _ _).
 - intros;repeat apply bounded_and;try apply bounded_eq;apply ArithmeticFiniteSetActions.substitution_bounded;exact HA.
 - intros p q d n t l i j E;unfold certificate,physical,env;rewrite (E (8+29)),(E (8+30)),(E (8+31)).
   f_equal;[f_equal;apply subst_term_ext|f_equal;[f_equal;apply subst_term_ext|f_equal;[f_equal;apply subst_term_ext|apply ArithmeticFormulaSubstitution.subst_formula_ext]]];intro k;apply E.
 - intros;unfold certificate;cbn [rename_formula];rewrite !ArithmeticDigitSubstitution.rename_subst_term,ArithmeticFormulaActions.rename_subst_formula;reflexivity.
 - intros;unfold certificate;cbn [subst_formula];rewrite !ArithmeticSubstitutionComposition.term_comp,ArithmeticSubstitutionComposition.formula_comp;reflexivity.
Defined.
Lemma oldest p i:i<32->wire p i=p i.
Proof. intro h;unfold wire;rewrite (proj2(Nat.ltb_lt _ _)h);reflexivity. Qed.
Lemma own_variable p i:env(wire p)i=Var i.
Proof. unfold env,wire;assert (test:Nat.ltb (32+i) 32=false) by (apply Nat.ltb_ge;lia);rewrite test;replace (32+i-32) with i by lia;reflexivity. Qed.
Definition install G A template (H:bounded A) q (F:derives G A):derives G(allowed(gate A template H)(wire template)q).
Proof.
 change (derives G(certificate A template (wire template)));unfold certificate.
 assert (id:forall t,st(env(wire template)) t=t) by (intro t;rewrite <-(subst_term_identity t) at 2;apply subst_term_ext,own_variable).
 rewrite !id,!oldest by lia. apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|]]].
 rewrite <-(ArithmeticFormulaSubstitution.subst_formula_identity A) in F;erewrite ArithmeticFormulaSubstitution.subst_formula_ext;[exact F|apply own_variable].
Defined.
Definition recover G A template (H:bounded A) p q (S:derives G(allowed(gate A template H)p q)):
 derives G(certificate A template p).
Proof. exact S. Defined.
End ArithmeticFusedSelectedQueryPolicy.
Print Assumptions ArithmeticFusedSelectedQueryPolicy.install.
