(** Internal consistency for the exact frozen THFinite proof predicate.
    A hypothetical counterproof in the actual double cut supplies one
    finite model and both coded tables. All axiom and rule laws are proved. *)
From Hw Require Import Syntax Hilbert Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EAAckermannModelCarrier EAInterpretation EASumSemantics
  FullNATInterpretation HConsistencyPredicate HConsistencyNativeSoundness
  EAProofNativeNumeralResources EACodedSatisfactionWitnesses EACodedSatisfactionAxioms.
Unset Implicit Arguments.

Theorem hcn_counterproof_model_truth M (classic : forall P : Prop, ~~P -> P) (HM : er_model M) cap rho :
  eas_domain M double_superexp_cut_template cap -> er_formula_denote M (er_extend M cap rho) PrfCntH ->
  inhabited (hcn_finite_truth M cap).
Proof.
  intros Hcut Hproof.
  destruct (eann_counterproof_model_resources M classic HM cap rho Hcut Hproof)
    as (height & D & tower & z & Hhalf & Hheight & Hz & Hhead & Htower & Hmodel & Hfit).
  destruct (ecs_model_tables_exist M classic HM cap D tower D height D (eah_value M D z)
    Hz (eah_value_bound M D z)) as (slots & stride & length & values & truths & Hslots & Hcapacity & Hlength & Hvalues & Htruths).
  constructor. apply (ecs_finite_truth_from_axioms M classic HM cap D slots stride values truths tower D height D
    length length cap (eah_value M D z) Hvalues Htruths Hslots Hcapacity Hz (eah_value_bound M D z)).
  exact (ecs_axiom_valid M classic HM cap D slots stride values truths length tower D height D z cap
    Hhalf Hz Hhead Htower Hvalues Htruths (ean_successor_strict M classic HM cap slots Hslots) Hslots Hcapacity).
Qed.

Theorem PrfCntH_native_cut_rejection (classic : forall P : Prop, ~~P -> P) : PrfCntH_cut_rejection.
Proof.
  intros M HM cap rho Hcut Hproof.
  destruct (hcn_counterproof_model_truth M classic HM cap rho Hcut Hproof) as [truth].
  exact (hcn_counterproof_rejected M classic HM cap truth rho Hproof).
Qed.

Theorem ConPredH_EA_provable (classic : forall P : Prop, ~~P -> P) : Provable TEA ConPredH_EA.
Proof. exact (ConPredH_EA_from_cut_rejection classic (PrfCntH_native_cut_rejection classic)). Qed.

Theorem ConPredH_H_provable (classic : forall P : Prop, ~~P -> P) : Provable TH ConPredH_H.
Proof. exact (ConPredH_H_from_cut_rejection classic (PrfCntH_native_cut_rejection classic)). Qed.

Theorem H_proves_THFinite_consistency (classic : forall P : Prop, ~~P -> P) :
  Provable TH (full_nat_translation 0 ConPredH).
Proof. exact (ConPredH_H_provable classic). Qed.

Print Assumptions hcn_counterproof_model_truth.
Print Assumptions PrfCntH_native_cut_rejection.
Print Assumptions ConPredH_EA_provable.
Print Assumptions ConPredH_H_provable.
Print Assumptions H_proves_THFinite_consistency.
