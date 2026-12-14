(** Classical production of the fixed arithmetic proof package. Its
    constructive consumer is ZeroMarginRemoval.remove. *)
From Hw Require Import Theories Syntax Hilbert HSetSemantics HSetoidSemantics HSetoidFacts
 HFullNatGraphLaws HFullNatGraphs HNativeFullNatSuppliers HNativeFullNatSyntax
 RelationalInterpretation HFiniteMarginSemantics HModelCompleteness HStandardNumerals.
From Pi1Limits Require ZeroMarginLaws RelativeSumCertificates RelativeSumLocal.
Unset Implicit Arguments.
Section Validity.
Variable classic:h_classical.
Variable M:h_setoid_structure.
Variable hm:hs_model M.
Lemma raw c v:hs_formula_denote M v(ZeroMarginLaws.law c).
Proof.
 destruct c;cbn [ZeroMarginLaws.law].
 - unfold hfg_add_zero_statement. rewrite !hss_denote_imp,(hfg_nat_formula_denote M classic),
    hss_empty_denote,(hss_denote_iff M classic),hfg_add_formula_denote,hss_denote_eq.
   apply(hfg_add_zero M classic (hn_full_nat_add_laws classic) hm).
 - unfold hfg_add_successor_statement. rewrite hss_denote_imp,(hss_successor_denote M classic),
    (hss_denote_iff M classic),hfg_add_formula_denote,(hss_denote_ex M classic);intro step.
   rewrite(hfg_add_successor M classic (hn_full_nat_add_laws classic)hm _ _ _ _ step).
   apply hns_ex_iff;intro x;rewrite(hss_denote_and M classic),hfg_add_formula_denote,(hss_successor_denote M classic);reflexivity.
 - unfold hfg_mul_zero_statement. rewrite !hss_denote_imp,(hfg_nat_formula_denote M classic),
    !hss_empty_denote,(hss_denote_iff M classic),hfg_mul_formula_denote,hss_empty_denote.
   apply(hfg_mul_zero M classic (hn_full_nat_mul_laws classic)hm).
 - unfold hfg_mul_successor_statement. rewrite hss_denote_imp,(hss_successor_denote M classic),
    (hss_denote_iff M classic),hfg_mul_formula_denote,(hss_denote_ex M classic);intro step.
   rewrite(hfg_mul_successor M classic (hn_full_nat_mul_laws classic)hm _ _ _ _ step).
   apply hns_ex_iff;intro x;rewrite(hss_denote_and M classic),hfg_mul_formula_denote,hfg_add_formula_denote;reflexivity.
 - rewrite hss_denote_imp,hss_empty_denote,(hss_denote_iff M classic),hfg_exp_formula_denote.
   intro empty;rewrite(hfg_exp_zero M classic (hn_full_nat_exp_laws classic)hm _ _ empty),(hfg_one_adequate M classic).
   unfold instantiate1;rewrite hs_formula_denote_subst,(hsn_numeral_template_denote M classic);reflexivity.
 - unfold hfg_exp_successor_statement. rewrite hss_denote_imp,(hss_successor_denote M classic),
    (hss_denote_iff M classic),hfg_exp_formula_denote,(hss_denote_ex M classic);intro step.
   rewrite(hfg_exp_successor M classic (hn_full_nat_exp_laws classic)hm _ _ _ step).
   apply hns_ex_iff;intro x;rewrite(hss_denote_and M classic),hfg_exp_formula_denote,hfg_add_formula_denote;reflexivity.
Qed.
End Validity.
Theorem classical_certificate (classic:h_classical):ZeroMarginLaws.certificate.
Proof.
 intro c;apply(@h_model_semantic_completeness classic).
 - destruct c;reflexivity.
 - destruct c;reflexivity.
 - intros M hm v a b d e;exact(raw classic M hm c _).
Qed.
Theorem fixed (classic:h_classical):ZeroMarginLaws.certificate /\ RelativeSumLocal.certificate.
Proof. exact(conj(classical_certificate classic)(RelativeSumCertificates.classical_certificate classic)). Qed.
Print Assumptions classical_certificate.
Print Assumptions fixed.
