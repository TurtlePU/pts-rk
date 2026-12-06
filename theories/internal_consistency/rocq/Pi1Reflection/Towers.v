(** Internally finite tests for the entire accepted predicate Pi1 class.
    The ambient model and the cut countertuple are chosen before the margin
    and axiom stage. A code in that model need not be a standard natural. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Hilbert Theories SuperexponentialCut EAInterpretation
 RelationalInterpretation HInterpretation HFullNatGraphs FullNATInterpretation HSetSemantics
 SumRelationalSemantics EARelationalSemantics EARelationalModelLaws EASumSemantics EACutSumSemantics
 EAPredicateCut EAModelCompleteness EAPredicateFinitePrefix HFiniteMarginSemantics
 HRelationalSemantics EANativeFieldSemantics EANativeTowerSemantics
 EAAckermannModelCarrier EAAckermannModel EAAckermannCutModels
 EAAckermannBoundedAgreement CertifiedForwardTranslation.
From FiniteReflection Require Reading Inference Diagram.
From CutTransfer Require Prefix Transfer.
From EqualityPatterns Require FiniteTruth.
Unset Implicit Arguments.
Local Opaque h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template.

(** Each leaf must hold for every assignment, which also pays for every
    bounded generalization in an actual stage. *)
Fixpoint admits (H:ea_rel_structure) (g:Reading.guard) : Prop :=
 match g with
 | Reading.leaf a => forall rho, er_formula_denote H rho a
 | Reading.fork l r => admits H l /\ admits H r
 | Reading.bind l => admits H l
 end.
Lemma admission H (classic:h_classical) (model:hr_model H) g
 (gen:Inference.genuine g): admits H g.
Proof.
 induction g as [a|l il r ir|l il];cbn in *.
 - destruct gen as [tag ok]. intros rho;eapply hr_provable_sound;[exact classic|exact model|exact(D_Ax tag ok)].
 - split;[apply il;apply gen|apply ir;apply gen].
 - now apply il.
Qed.

Definition fails (M:ea_rel_structure) phi margin stage :=
 exists n D c (z:eah_carrier M D) sigma,
 er_zero M (eah_value M D z) /\ ean_field M c D (eah_value M D z) D /\
 ent_tower_trace M c D n D /\
 let H:=eah_structure M c D n D D z in
 hr_model H /\ admits H (Prefix.stage stage) /\
 ~ er_formula_denote H sigma (full_nat_translation margin phi).

Lemma countermodel (classic:h_classical) p (wf:formula_wf TEA p=true)(cl:closed p=true)
 (missing:~Provable TEA p):
 exists M,er_model M /\ exists rho,~ er_formula_denote M rho p.
Proof.
 apply classic;intro none;apply missing,(@ea_model_semantic_completeness classic p wf cl).
 intros M HM rho;apply classic;intro absent;apply none;exists M;split;[exact HM|now exists rho].
Qed.

Definition cut_failure M phi :=
 exists arity q rho, phi=hfm_prefix arity q /\ bounded q /\
 formula_wf TPred q=true /\ scoped arity q=true /\
 epn_values_in M(eas_domain M superexp_cut_template)arity rho /\
 ~sum_rel_denote M(eas_domain M superexp_cut_template)rho q.

Lemma find_failure (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true)
 (missing:~Provable TEA(ea_superexp_translation phi)):
 exists M,er_model M /\ cut_failure M phi.
Proof.
 pose proof syntax as guards;unfold pi1_pred_sentenceb in guards.
 repeat rewrite andb_true_iff in guards;destruct guards as [[lang cl] _].
 destruct(countermodel classic _ (ea_superexp_translation_language _ lang)
   (ea_superexp_translation_scoped 0 _ cl) missing)as [M [HM [rho bad]]].
 pose(A:=er_model_algebra M HM).
 assert(fails_cut:~sum_rel_denote M (eas_domain M superexp_cut_template) rho phi).
 { intro h;apply bad;apply (proj2 (eas_interpretation_denote M A superexp_cut_template phi
     (superexp_cut_formula_scoped 1 (Var 0) eq_refl) lang rho));exact h. }
 destruct(hfm_accepted_decompose phi syntax)as (arity & matrix & positive & shape & bounded & legal & scoped).
 rewrite shape in fails_cut.
 destruct(eapf_prefix_counterexample M classic (eas_domain M superexp_cut_template)
      arity matrix rho fails_cut)as [parameters [inside rejected]].
 exists M;split;[exact HM|]. exists arity,matrix,parameters;repeat split;assumption.
Qed.

Lemma lift_failure M (classic:h_classical) (HM:er_model M) phi
 (failure:cut_failure M phi):forall margin stage, fails M phi margin stage.
Proof.
 destruct failure as (arity & matrix & parameters & shape & bounded & legal & scoped & inside & rejected).
 intros margin stage.
 destruct(eacm_parameter_model M classic HM margin arity parameters inside)
   as (n & D & c & z & tau & zero & head & trace & related).
 pose(H:=eah_structure M c D n D D z).
 pose(HM':=eah_tower_model M classic HM c D n D D z zero head trace).
 exists n,D,c,z. assert(refuted:~forall sigma,er_formula_denote H sigma (full_nat_translation margin phi)).
 { intro holds;apply rejected.
   apply (proj2(epn_bounded_absolute M (eas_domain M superexp_cut_template) matrix
     ltac:(intros x y Hxy Hy; exact (eas_superexp_downward M classic HM x y Hy Hxy))
     bounded legal arity parameters scoped inside)).
   apply (proj2(eob_bounded_agreement M classic HM c D n D D z zero head trace
     margin matrix bounded legal arity parameters tau scoped related)).
   apply(eapf_translated_closed_prefix H (hr_algebra H HM') (full_nat_interpretation margin)
     arity matrix tau);[apply h_nat_minus_template_scoped|now rewrite <-shape|].
   intros i hi;exact(proj2(related i hi)). }
 apply classic;intro none;apply refuted;intro sigma;apply classic;intro no.
 apply none;exists sigma;repeat apply conj;try assumption.
 exact(admission H classic HM' _ (Prefix.genuine stage)).
Qed.

Theorem all_margins (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true)
 (missing:~Provable TEA(ea_superexp_translation phi)):
 exists M, er_model M /\ forall margin stage, fails M phi margin stage.
Proof. destruct(find_failure classic phi syntax missing)as [M [HM failed]].
 exists M;split;[exact HM|exact(lift_failure M classic HM phi failed)]. Qed.

Definition tower_tests phi := exists margin stage,forall M,er_model M->~fails M phi margin stage.

Theorem source_iff_tests (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true):
 Provable TEA(ea_superexp_translation phi) <-> tower_tests phi.
Proof.
 split.
 - intro proof;destruct(ea_h_superexp_conservation classic phi syntax proof)as [margin h].
   exists margin,0;intros M HM (n & D & c & z & sigma & zero & head & trace & model & admit & bad).
   apply bad;exact(hr_provable_sound _ classic model _ h sigma).
 - intros [m [b tests]];apply classic;intro absent.
   destruct(all_margins classic phi syntax absent)as [M [HM fails_all]].
   exact(tests M HM (fails_all m b)).
Qed.

Theorem separation (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true)
 m b (term:Transfer.closed_at(Transfer.classifier phi m b))
 (missing:~Provable TEA(ea_superexp_translation phi)):
 (forall k,Diagram.T.den k 0 (full_nat_translation m phi)) /\
 exists M,er_model M /\ forall margin stage,fails M phi margin stage.
Proof. split;[exact(@FiniteTruth.every_level _ _ _ term)|exact(all_margins classic phi syntax missing)]. Qed.
Print Assumptions all_margins.
Print Assumptions source_iff_tests.
Print Assumptions separation.
