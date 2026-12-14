(** Remove the extra numeral axioms from proofs of full-NAT translations.
    Each HFinite derivation uses only finitely many of the extra axioms. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories ProofCode CertifiedProofSearch
  EAInterpretation HSetSemantics HSetoidSemantics HSetoidFacts
  HStandardNumerals HSmallDomain HFiniteMarginSemantics HModelCompleteness
  FullNATInterpretation HRelationalSemantics CertifiedForwardTranslation.
From AppendixA Require FiniteModel.
From HRealization Require HInterpretCertificate.
From CutTransfer Require Transfer.
From EqualityPatterns Require FiniteTruth.
From Pi1Reflection Require Towers.
From Pi1Reification Require Levels.
Unset Implicit Arguments.
Local Opaque full_nat_translation.

Definition present n := Ex (numeral n).

Lemma numeral_syntax n : numeral n = hsn_numeral_template n.
Proof. induction n;[reflexivity|cbn [numeral hsn_numeral_template];now rewrite IHn]. Qed.

Lemma present_denote M (classic:h_classical) n rho :
 hs_formula_denote M rho (present n) <-> exists x, hsn_numeral M n x.
Proof.
 unfold present;rewrite numeral_syntax,hss_denote_ex by exact classic.
 now setoid_rewrite (hsn_numeral_template_denote M classic).
Qed.

Lemma to_base tag p : axiom_formula THFinite tag=Some p ->
 axiom_formula TH tag=Some p \/ exists n,tag=HNumeral n /\ p=present n.
Proof.
 intro H. destruct (HRealization.HInterpretCertificate.base_reason (Ax tag)) eqn:h.
 - left. rewrite HRealization.HInterpretCertificate.same_base_axiom by exact h. assumption.
 - destruct tag;try discriminate. right. exists index. split;[reflexivity|].
   now apply numeral_guard in H as [_ ->].
Qed.

Lemma prefix_sound (classic:h_classical) p
    (proof:Provable THFinite p) :
 exists height, forall M, hs_model M -> (forall i,i<=height->exists x,hsn_numeral M i x) ->
                forall rho,hs_formula_denote M rho p.
Proof.
 induction proof as [tag p accepted|p q _ [m f] _ [n arg]|p _ [m ih]].
 - exists (FiniteModel.tag_height tag);intros M model names rho.
   destruct (to_base tag p accepted) as [base|[n [-> ->]]].
   + exact(model tag p base rho).
   + apply (proj2(present_denote M classic n rho));apply names;reflexivity.
 - exists (Nat.max m n);intros M model names rho.
   apply (f M model ltac:(intros i hi;apply names;lia) rho).
   apply (arg M model);intros i hi;apply names;lia.
 - exists m;intros M model names rho x;apply (ih M model names).
Qed.

Lemma target_shape phi m (syntax:pi1_pred_sentenceb phi=true):
 formula_wf TH (full_nat_translation m phi)=true /\ closed(full_nat_translation m phi)=true.
Proof.
 unfold pi1_pred_sentenceb in syntax;repeat rewrite andb_true_iff in syntax.
 split;[apply full_nat_translation_language|apply full_nat_translation_scoped];tauto.
Qed.

(** An arbitrary original inhabitant produces actual H deductions over
    every missing-numeral hypothesis, including margins other than its own. *)
Definition missing_certificate (classic:h_classical) phi m b
    (syntax:pi1_pred_sentenceb phi=true)
    (value:Transfer.closed_at(Transfer.classifier phi m b)) n r :
 Checked (axiom_formula TH) (Imp (Not (present n)) (full_nat_translation r phi)).
Proof.
 apply certified_single_proof, (@h_model_semantic_completeness classic).
 - change (formula_wf TH (numeral n) && formula_wf TH (full_nat_translation r phi)=true).
   rewrite numeral_syntax,hsn_numeral_template_language. apply (proj1(target_shape phi r syntax)).
 - change (scoped 1 (numeral n) && closed(full_nat_translation r phi)=true).
   rewrite numeral_syntax,hsn_numeral_template_scoped. apply (proj2(target_shape phi r syntax)).
 - intros M model rho absent. refine (Levels.small_domain classic phi syntax _ M model n _ r rho).
   + apply (proj1(Levels.cofinal_truth classic phi syntax m)). intro low;exists low;split;[lia|].
     exact(@FiniteTruth.every_level phi m b value low).
   + intro has;apply absent;now apply (proj2(present_denote M classic n rho)).
Defined.

(** Globally, the HFinite proof alone already pays for the small models:
    the derivation is true on all sufficiently large standard levels. *)
Theorem eliminate (classic:h_classical) phi m (syntax:pi1_pred_sentenceb phi=true)
    (proof:Provable THFinite (full_nat_translation m phi)):
 Provable TH (full_nat_translation m phi).
Proof.
 destruct (target_shape phi m syntax) as [wf sc].
 destruct (FiniteModel.theorem_height _ proof) as [floor eventual].
 assert (standard:Levels.truth phi).
 { apply (proj1(Levels.cofinal_truth classic phi syntax m)). intro low.
   exists (Nat.max low floor);split;[lia|apply eventual;lia]. }
 apply (@h_model_semantic_completeness classic _ wf sc);intros M model rho.
 destruct (prefix_sound classic _ proof) as [bound all_models].
 specialize (all_models M model) as local.
 destruct (classic ((exists x,hsn_numeral M bound x) \/ ~exists x,hsn_numeral M bound x)
                   ltac:(tauto)) as [[x hx]|missing].
 - apply local. intros i hi. destruct(hsn_numeral_below_exists M classic model bound x hx i hi)
     as [y [hy _]]. now exists y.
 - exact(Levels.small_domain classic phi syntax standard M model bound missing m rho).
Qed.

Lemma include_h p (h:Provable TH p) : Provable THFinite p.
Proof.
 destruct(@certified_single_proof TH p h)as [cert ok].
 exact(object_checker_sound THFinite cert p (HRealization.HInterpretCertificate.include_proof cert p ok)).
Qed.

Theorem same_margin (classic:h_classical) phi m (syntax:pi1_pred_sentenceb phi=true):
 Provable THFinite (full_nat_translation m phi) <-> Provable TH (full_nat_translation m phi).
Proof. split;[exact(eliminate classic phi m syntax)|apply include_h]. Qed.

Theorem single_cut (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true):
 Provable TEA (ea_superexp_translation phi) <->
 exists m,Provable THFinite (full_nat_translation m phi).
Proof.
 split.
 - intros cut. destruct(ea_h_superexp_conservation classic phi syntax cut) as [m proof].
   exists m;now apply include_h.
 - intros [m finite]. pose proof(eliminate classic phi m syntax finite) as proof.
   apply(proj2(Towers.source_iff_tests classic phi syntax)). exists m,0.
   intros M model (n & D & c & z & sigma & zero & head & trace & Hmodel & admits & bad).
   apply bad. exact(hr_provable_sound _ classic Hmodel _ proof sigma).
Qed.
Print Assumptions missing_certificate.
Print Assumptions same_margin.
Print Assumptions single_cut.

(** A single positive numeral premise is enough: it supplies all smaller
    numeral axioms used in the proof. *)
Lemma present_language n : formula_wf TH (present n)=true.
Proof. unfold present;change (formula_wf TH (numeral n)=true).
 rewrite numeral_syntax;apply hsn_numeral_template_language. Qed.
Lemma present_closed n : closed (present n)=true.
Proof. change (scoped 1 (numeral n)=true).
 rewrite numeral_syntax;apply hsn_numeral_template_scoped. Qed.

Theorem one_hypothesis (classic:h_classical) p
    (wf:formula_wf TH p=true) (sc:closed p=true):
 Provable THFinite p <-> exists n,Provable TH (Imp (present n) p).
Proof.
 split.
 - intros h. destruct(prefix_sound classic p h) as [n sound]. exists n.
   apply (@h_model_semantic_completeness classic).
   + change (formula_wf TH (present n) && formula_wf TH p=true).
     now rewrite present_language,wf.
   + change (closed (present n) && closed p=true). now rewrite present_closed,sc.
   + intros M model rho positive. apply (sound M model).
     destruct(proj1(present_denote M classic n rho) positive) as [x hx].
     intros i hi. destruct(hsn_numeral_below_exists M classic model n x hx i hi)
       as [y [hy _]]. now exists y.
 - intros [n conditional]. apply (D_MP (include_h _ conditional)).
   exact(D_Ax (HNumeral n) (numeral_axiom_accepted n)).
Qed.

Theorem positive_cut (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true):
 Provable TEA (ea_superexp_translation phi) <->
 exists m n,Provable TH (Imp (present n) (full_nat_translation m phi)).
Proof.
 rewrite (single_cut classic phi syntax). split;intros [m h];exists m;
 destruct(target_shape phi m syntax) as [wf sc];now apply (one_hypothesis classic _ wf sc).
Qed.

Theorem strict_extension (classic:h_classical) :
 Provable THFinite (present 1) /\ ~Provable TH (present 1).
Proof.
 split;[exact(D_Ax (HNumeral 1) (numeral_axiom_accepted 1))|].
 intro h. pose proof (hs_provable_sound _ (FiniteModel.base_model 0) _ h
   (fun _=>hs_default (FiniteModel.model 0))) as yes.
 apply (Levels.finite_missing 0). exact (proj1(present_denote _ classic 1 _) yes).
Qed.
Print Assumptions one_hypothesis.
Print Assumptions positive_cut.
Print Assumptions strict_extension.
