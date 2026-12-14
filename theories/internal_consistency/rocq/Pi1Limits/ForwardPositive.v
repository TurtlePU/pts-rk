(** The literal three Hilbert certificates used at the boundary. The
    arithmetic predicates live in H; the indicated R family is canonical. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Hw Require Import Theories Syntax Hilbert HInterpretation HFullNatGraphs
 HFullNatGraphLaws HFiniteMarginSemantics RelationalInterpretation FullNATInterpretation
 CertifiedProofSearch.
From Pi1Limits Require Import ForwardDeduction ForwardOrdinals ForwardInduction ForwardRecursion.
From Pi1Limits Require ForwardSwap.
From CutTransfer Require Transfer.
Import ListNotations.
Unset Implicit Arguments.

Lemma fields : natural_fields h_full_nat_add_template.
Proof.
 intros G x y z row.
 split;[exact (mmc_and_left row)|]. pose proof (mmc_and_right row) as rest.
 split;[exact (mmc_and_left rest)|exact (mmc_and_left (mmc_and_right rest))].
Qed.

Definition argument3 a b c i := nth i [a;b;c] 0.
Definition argument4 a b c d i := nth i [a;b;c;d] 0.

Lemma right_zero (pr:Provable TH hfg_add_zero_statement) a b c :
 Provable TH (zero_clause h_full_nat_add_template a b c).
Proof.
 pose proof (@h_provable_renaming _ (argument3 a b c) pr) as renamed.
 change (Provable TH (ren (argument3 a b c) (zero_clause h_full_nat_add_template 0 1 2))) in renamed.
 unfold zero_clause,sum,nat_at in renamed. normalize_h_in renamed. exact renamed.
Qed.
Lemma right_successor (pr:Provable TH hfg_add_successor_statement) a b s c :
 Provable TH (successor_clause h_full_nat_add_template a b s c).
Proof.
 pose proof (@h_provable_renaming _ (argument4 a b s c) pr) as renamed.
 change (Provable TH (ren (argument4 a b s c) (successor_clause h_full_nat_add_template 0 1 2 3))) in renamed.
 unfold successor_clause,sum in renamed. normalize_h_in renamed. exact renamed.
Qed.

Theorem hilbert (reg:Provable TH regularity) (zero:Provable TH hfg_add_zero_statement)
 (next:Provable TH hfg_add_successor_statement) m :
 Provable TH (full_nat_translation m ForwardSwap.sentence).
Proof.
 pose proof (commute _ h_full_nat_add_template_language h_full_nat_add_template_scoped
   (right_zero zero) (right_successor next) fields reg) as body.
 do 3 (apply D_Gen,h_context_empty_provable,h_context_weaken;
       [apply h_nat_minus_template_language|apply HC_theorem]).
 exact body.
Qed.

Definition family (reg:Provable TH regularity) (zero:Provable TH hfg_add_zero_statement)
 (next:Provable TH hfg_add_successor_statement) m :
 Transfer.family (full_nat_translation m ForwardSwap.sentence).
Proof.
 pose (checked:=certified_single_proof (hilbert reg zero next m)).
 exact (@Transfer.from_certificate (certificate checked) _ (certificate_ok checked)).
Defined.

Theorem positive reg zero next m : 0 < projT1 (family reg zero next m).
Proof. apply ForwardSwap.positive_threshold. Qed.

Definition at_positive_stage (reg:Provable TH regularity) (zero:Provable TH hfg_add_zero_statement)
 (next:Provable TH hfg_add_successor_statement) m :
 { b : nat & { t : Transfer.closed_at (Transfer.classifier ForwardSwap.sentence m b) | 0<b } }.
Proof.
 pose (result:=family reg zero next m). exists (projT1 result).
 exists (projT2 result _ (Nat.le_refl _)). exact (ForwardSwap.positive_threshold m result).
Defined.

Print Assumptions hilbert.
Print Assumptions family.
Print Assumptions positive.
Print Assumptions at_positive_stage.
