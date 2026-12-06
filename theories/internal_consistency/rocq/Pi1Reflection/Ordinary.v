(** An unrelativized first-order EA proof of an accepted universal statement
    gives actual proofs on both cuts and a family at the canonical zero margin. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Theories Syntax Hilbert EAInterpretation ArithmeticSemantics
 HSetSemantics HFiniteMarginSemantics FullNATInterpretation RelationalInterpretation
 SuperexponentialCut EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
 EANativeModelLaws EANativeOrder EANativeDivision EASumAdditionLaws SumArithmeticLaws
 EANativeCutSum EASumSemantics EACutSumSemantics EAAckermannCutModels
 EAPredicateCut EAPredicateFinitePrefix SumRelationalSemantics SumRelationalTransfer EAModelCompleteness.
From Pi1Reflection Require StandardPart.
From CutTransfer Require Transfer.
Unset Implicit Arguments.

Lemma downward_double M (classic:h_classical)(HM:er_model M):
 epn_initial_segment M(eas_domain M double_superexp_cut_template).
Proof.
 intros x y leq hy. pose(A:=er_model_algebra M HM);pose(base:=ean_model_base_laws M classic HM).
 pose(addlaws:=ea_sum_add_laws_from_interval M classic HM base (ean_add_interval M classic HM)).
 pose(down:=eas_superexp_downward M classic HM).
 pose(pair:=eas_double_superexp_contains_pairs M classic HM).
 apply (proj1(eanc_double_cut_denote M classic A y)) in hy as [q [half cq]].
 assert(parts:exists r,er_addition M q r y /\ eas_domain M superexp_cut_template r).
 { destruct half as [even|[s [double succ]]];[exists q;auto|].
   destruct(er_unary_total M A 0 q)as [r step];exists r;split.
   - apply(proj2(er_add_successor_iff M A base q q r s y step double));exact succ.
   - exact(eacm_cut_successor M classic HM q r step cq). }
 destruct parts as [r [sum cr]].
 destruct(ean_order_total M classic HM x q)as [small|big].
 - destruct(er_zero_total M A)as [z hz].
   apply(pair x z x);[exact(down x q cq small)|exact(down z q cq (ean_zero_le M classic HM z q hz))|].
   apply (proj2(sum_add_zero M addlaws x z x hz)),er_eq_refl,A.
 - destruct(ean_add_interval M classic HM q x big)as [delta part].
   apply(pair q delta x cq);[|exact part]. apply(down delta r cr).
   exact(proj2(eas_add_order M classic HM q delta x r y part sum)leq).
Qed.

Lemma restrict_prefix M D n q (down:epn_initial_segment M D)(bp:bounded q)
 (wf:formula_wf TPred q=true)(sc:scoped n q=true) rho:
 sum_rel_denote M(fun _=>True)rho(hfm_prefix n q)->sum_rel_denote M D rho(hfm_prefix n q).
Proof.
 rewrite !eapf_prefix_denote. intros all tau inside tail.
 apply(proj2(epn_bounded_absolute M D q down bp wf n tau sc inside));apply all;auto.
Qed.

Lemma restrict_to (classic:h_classical) dom phi (syntax:pi1_pred_sentenceb phi=true)
 (wf:formula_wf TEA dom=true)(sd:scoped 1 dom=true)
 (down:forall M, er_model M->epn_initial_segment M(eas_domain M dom))
 (ordinary:Provable TEA(StandardPart.flat phi)):
 Provable TEA(translate(ea_arithmetic_interpretation dom)phi).
Proof.
 pose proof syntax as shape;unfold pi1_pred_sentenceb in shape;repeat rewrite andb_true_iff in shape.
 destruct shape as [[language closed] _].
 apply(@ea_model_semantic_completeness classic).
 - apply ea_arithmetic_translate_language;assumption.
 - apply translate_closed;[now apply ea_arithmetic_interpretation_scoped|exact closed].
 - intros M HM rho;pose(A:=er_model_algebra M HM).
   apply(proj2(eas_interpretation_denote M A dom phi sd language rho)).
   pose proof(proj1(StandardPart.model M A phi language rho)(er_provable_sound M classic HM _ ordinary rho))as body.
   destruct(hfm_accepted_decompose phi syntax)as (n & q & pos & -> & bp & legal & sc).
   exact(restrict_prefix M _ n q (down M HM) bp legal sc rho body).
Qed.

Theorem both_cuts (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true)
 (ordinary:Provable TEA(StandardPart.flat phi)):
 Provable TEA(ea_superexp_translation phi) /\ Provable TEA(ea_double_superexp_translation phi).
Proof.
 split.
 - apply(restrict_to classic _ phi syntax);[reflexivity|apply superexp_cut_formula_scoped;reflexivity| |exact ordinary].
   intros M HM x y xy cut;exact(eas_superexp_downward M classic HM x y cut xy).
 - apply(restrict_to classic _ phi syntax);[reflexivity|apply double_superexp_cut_scoped;reflexivity| |exact ordinary].
   intros;now apply downward_double.
Qed.
Definition zero_margin (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true)
 (ordinary:Provable TEA(StandardPart.flat phi)):
 Transfer.family(full_nat_translation 0 phi) :=
 @Transfer.double_cut classic phi syntax (proj2(both_cuts classic phi syntax ordinary)).
Print Assumptions downward_double.
Print Assumptions both_cuts.
Print Assumptions zero_margin.
