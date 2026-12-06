(** A cut proof has an ordinary arithmetic consequence over EA plus the
    single axiom of total superexponentiation. This applies to both cuts. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool.
From Hw Require Import Syntax Theories Hilbert CertifiedProofSearch ProofCode ArithmeticSemantics
  SuperexponentialCut EAInterpretation HSetSemantics EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EANativeModelLaws
  SumRelationalSemantics EASumSemantics EACutSumSemantics EAModelCompleteness.
From Pi1Reflection Require StandardPart.
From EqualityPatterns Require Standard.
From Pi1Reification Require Levels.

Unset Implicit Arguments.
Definition total := All superexp_cut_template.
Definition domain (doubled:bool) := if doubled then double_superexp_cut_template else superexp_cut_template.
Definition on_cut (doubled:bool) phi := if doubled then ea_double_superexp_translation phi else ea_superexp_translation phi.

Lemma total_domain M (classic:h_classical) (hm:er_model M) rho
    (all:er_formula_denote M rho total) doubled :
 forall x,eas_domain M (domain doubled) x.
Proof.
 pose (alg:=er_model_algebra M hm).
 assert (one:forall x,eas_domain M superexp_cut_template x).
 { intro x;exact(proj1(eas_domain_denote M alg _ (er_extend M x rho)
      (superexp_cut_formula_scoped 1 (Var 0) eq_refl))(all x)). }
 destruct doubled;[|exact one]. intro x. destruct(er_zero_total M alg) as [z hz].
 apply(eas_double_superexp_contains_pairs M classic hm x z x (one x) (one z)).
 apply (proj2(er_add_zero_iff M alg (ean_model_base_laws M classic hm) x z x hz)),er_eq_refl,alg.
Qed.

Lemma erase M (D:er_carrier M->Prop) (all:forall x,D x) phi rho :
 sum_rel_denote M D rho phi <-> sum_rel_denote M (fun _=>True) rho phi.
Proof.
 revert rho;induction phi;intro rho;cbn [sum_rel_denote];try reflexivity;
 try solve [rewrite IHphi;tauto|rewrite IHphi1,IHphi2;tauto].
 split;intros yes x _;apply IHphi,yes;auto.
Qed.

Theorem upper (classic:h_classical) doubled phi
    (wf:formula_wf TPred phi=true)(closed_phi:closed phi=true)
    (cut:Provable TEA (on_cut doubled phi)):
 Provable TEA (Imp total (StandardPart.flat phi)).
Proof.
 apply (@ea_model_semantic_completeness classic).
 - change (formula_wf TEA superexp_cut_template && formula_wf TEA (StandardPart.flat phi)=true).
   unfold superexp_cut_template. rewrite (superexp_cut_formula_language (Var 0)) by reflexivity. apply StandardPart.language,wf.
 - change (scoped 1 superexp_cut_template && closed(StandardPart.flat phi)=true).
   unfold superexp_cut_template. rewrite (superexp_cut_formula_scoped 1 (Var 0) eq_refl). now apply StandardPart.scope.
 - intros M hm rho all. pose (alg:=er_model_algebra M hm).
   apply (proj2(StandardPart.model M alg phi wf rho)).
   apply (proj1(erase M _ (total_domain M classic hm rho all doubled) phi rho)).
   assert(sc:scoped 1 (domain doubled)=true) by (destruct doubled;reflexivity).
   apply (proj1(eas_interpretation_denote M alg _ phi sc wf rho)).
   destruct doubled;exact(er_provable_sound M classic hm _ cut rho).
Qed.

(** The exact frozen EA proof checker, on the same contradiction as the
    published H checker. This is external, quantified over binary packets. *)
Theorem no_standard_ea_packet c : check_code_for TEA contradiction c=false.
Proof.
 destruct(check_code_for TEA contradiction c)eqn:result;[|reflexivity].
 exfalso. pose proof (Standard.sound contradiction (@code_checker_sound TEA contradiction c result)
   (fun _=>0%N)) as bad. apply bad. intros x diseq;apply diseq;reflexivity.
Qed.

(** Pointwise interface for a predicate-language graph of the EA packet
    checker. The second quantified variable accommodates a computation witness. *)
Definition denies graph := All (All (Not graph)).
Definition represents_packets graph :=
 forall rho c, (exists w,predicate_arithmetic_denote
   (extend_valuation w (extend_valuation c rho)) graph) <->
   check_code_for TEA contradiction c=true.

Theorem consistency_levels (classic:h_classical) graph
    (syntax:pi1_pred_sentenceb (denies graph)=true)
    (representation:represents_packets graph) m k :
 Levels.level (denies graph) m k.
Proof.
 refine (Levels.small_domain classic _ syntax _ _ (AppendixA.FiniteModel.base_model k)
   _ (Levels.finite_missing k) m _).
 intros rho c w accepted. pose proof (proj1(representation rho c) (ex_intro _ w accepted)) as ok.
 now rewrite no_standard_ea_packet in ok.
Qed.

(** External unprovability in EA plus total superexponentiation suffices
    to separate all the standard tests from both cut deductions. *)
Theorem separates (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true)
    (standard:Levels.truth phi)
    (independent:~Provable TEA (Imp total (StandardPart.flat phi))) :
 (forall m k,Levels.level phi m k) /\
 (forall doubled,~Provable TEA (on_cut doubled phi)).
Proof.
 split.
 - intros m k;exact (Levels.small_domain classic phi syntax standard _
     (AppendixA.FiniteModel.base_model k) _ (Levels.finite_missing k) m _).
 - unfold pi1_pred_sentenceb in syntax;repeat rewrite andb_true_iff in syntax.
   destruct syntax as [[wf sc] _]. intros doubled cut;apply independent.
   exact (upper classic doubled phi wf sc cut).
Qed.
Print Assumptions upper.
Print Assumptions no_standard_ea_packet.
Print Assumptions consistency_levels.
Print Assumptions separates.
