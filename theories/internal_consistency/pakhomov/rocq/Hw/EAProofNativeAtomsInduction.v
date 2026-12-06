(** Reverse induction over the literal two-array Atom trace.  The state
    invariant must be an actual Delta0 formula with payload and code slots. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EANativeFieldSemantics EANativeFields EANativeOrder
  EANativeRelationTrace EABoundedReverseInduction EAAckermannNumerals
  EAAckermannOrdinalSynchronization EAProofNativeAtomsValues.
Unset Implicit Arguments.

Section AtomInduction.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eana_trace_fields_induction R rho payload codes width bound k n c :
  delta0b TEA R = true -> eana_trace M payload codes width bound k n c ->
  (forall o t, eaa_index_value M 1 o -> eaa_index_value M 2 t -> enrt_relation M rho R o t) ->
  (forall n c m d, eana_step M n c m d -> enrt_relation M rho R m d -> enrt_relation M rho R n c) ->
  forall i, er_order M i k -> eans_fields M rho R payload width codes width i.
Proof.
  intros HR (z & o & t & Hz & Ho & Ht & Hhead & Hcode & Hlast & Hend & Hedges) Hbase Hstep.
  apply (ean_bounded_reverse_induction M classic HM (eans_fields M rho R payload width codes width) k).
  - exact (eans_fields_definable M classic HM R rho payload width codes width HR).
  - intros x y Hx Hy. apply (proj2 (enrt_relation_proper M HM rho R x o y t
      (ean_field_unique M classic HM payload width k x o Hx Hlast)
      (ean_field_unique M classic HM codes width k y t Hy Hend))), (Hbase o t Ho Ht).
  - intros i si Hi Hsi Hsik IH x y Hx Hy.
    destruct (Hedges i si Hi Hsi Hsik) as (nn & cc & mm & dd & Hn & Hc & Hm & Hd & Hfn & Hfc & Hfm & Hfd & HS).
    apply (proj2 (enrt_relation_proper M HM rho R x nn y cc
      (ean_field_unique M classic HM payload width i x nn Hx Hfn)
      (ean_field_unique M classic HM codes width i y cc Hy Hfc))).
    exact (Hstep nn cc mm dd HS (IH mm dd Hfm Hfd)).
Qed.

Theorem eana_trace_induction R rho payload codes width bound k n c :
  delta0b TEA R = true -> eana_trace M payload codes width bound k n c ->
  (forall o t, eaa_index_value M 1 o -> eaa_index_value M 2 t -> enrt_relation M rho R o t) ->
  (forall n c m d, eana_step M n c m d -> enrt_relation M rho R m d -> enrt_relation M rho R n c) ->
  enrt_relation M rho R n c.
Proof.
  intros HR HT Hbase Hstep.
  destruct HT as (z & o & t & Hz & Ho & Ht & Hhead & Hcode & Hlast & Hend & Hedges).
  refine (eana_trace_fields_induction R rho payload codes width bound k n c HR _ Hbase Hstep
    z (ean_zero_le M classic HM z k Hz) n c Hhead Hcode).
  exists z,o,t. auto 9.
Qed.

Theorem eana_positive_induction R rho : delta0b TEA R = true ->
  (forall o t, eaa_index_value M 1 o -> eaa_index_value M 2 t -> enrt_relation M rho R o t) ->
  (forall n c m d, eana_step M n c m d -> enrt_relation M rho R m d -> enrt_relation M rho R n c) ->
  forall n c, eana_positive M n c -> enrt_relation M rho R n c.
Proof.
  intros HR Hbase Hstep n c
    (k & payload & codes & width & bound & sn & span & cap & Hk & HB & Hw & Hsn & Hspan & Hcap & HP & HC & HT).
  exact (eana_trace_induction R rho payload codes width bound k n c HR HT Hbase Hstep).
Qed.

End AtomInduction.
Print Assumptions eana_trace_fields_induction.
Print Assumptions eana_trace_induction.
Print Assumptions eana_positive_induction.
