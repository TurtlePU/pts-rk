(** Formula-indexed induction along any native ordinal trace.  This is a
    consequence of bounded trace synchronization, not an additional
    induction axiom for arbitrary predicates or set-theoretic ordinals. *)
From Hw Require Import Syntax Theories TraceFormulas EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativeFields EANativeRelationTrace
  EAAckermannNumerals EAAckermannOrdinalSyntax EAAckermannOrdinalSemantics
  EAAckermannOrdinalTrace EAAckermannOrdinalSynchronization.
Unset Implicit Arguments.

Section OrdinalInduction.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eao_native_relation_trace rho c w n B : eao_trace M c w n B ->
  exists initial, er_zero M initial /\ enrt_trace M rho eao_relation_formula c w n initial B.
Proof.
  intros (z & sn & Hz & Hsn & Hcap & Hlast & Hhead & Hedges).
  exists z. split; [exact Hz|]. exists z,sn. split; [exact Hz|]. split; [exact Hsn|].
  split; [exact Hcap|]. split; [exact Hlast|]. split; [exact Hhead|].
  intros i si Hi Hsi Hsin. destruct (Hedges i si Hi Hsi Hsin)
    as (x & y & Hx & Hy & Hfx & Hfy & Hsucc). exists x,y.
  split; [exact Hx|]. split; [exact Hy|]. split; [exact Hfx|]. split; [exact Hfy|].
  now apply (proj2 (eao_relation_denote M classic HM rho x y)).
Qed.

Lemma eao_unary_transfer rho p x a :
  enrt_relation M rho (ren (up_ren S) p) x a <-> er_formula_denote M (er_extend M a rho) p.
Proof.
  unfold enrt_relation. rewrite (er_formula_denote_ren M A).
  apply er_formula_valuation_proper; [exact A|]. intros [|i]; apply er_eq_refl, A.
Qed.

Theorem eao_ordinal_formula_induction p rho : delta0b TEA p = true ->
  (forall z, er_zero M z -> er_formula_denote M (er_extend M z rho) p) ->
  (forall a b, eaa_set_successor M a b -> er_formula_denote M (er_extend M a rho) p ->
    er_formula_denote M (er_extend M b rho) p) ->
  forall k a, eao_ordinal M k a -> er_formula_denote M (er_extend M a rho) p.
Proof.
  intros Hp Hbase Hstep k a (c & w & B & z & Hz & Htrace & Hhead).
  destruct (eao_native_relation_trace rho c w k B Htrace) as (initial & Hinitial & HRtrace).
  assert (HR : delta0b TEA (ren (up_ren S) p) = true).
  { apply delta0b_correct in Hp as [Wp Bp]. apply delta0b_correct. split.
    - now rewrite formula_wf_ren.
    - now apply bounded_ren. }
  apply (proj1 (eao_unary_transfer rho p a a)).
  refine (eans_trace_synchronize M classic HM (ren (up_ren S) p) rho eao_relation_formula rho
    c w k initial B c w B HR HRtrace Htrace _ _ z (ean_zero_le M classic HM z k Hz) a a Hhead Hhead).
  - intros q Hq. apply eao_unary_transfer. now apply Hbase.
  - intros x y b q HS Hsucc H. apply eao_unary_transfer.
    apply (Hstep b q Hsucc), (proj1 (eao_unary_transfer rho p x b)), H.
Qed.

End OrdinalInduction.

Print Assumptions eao_native_relation_trace.
Print Assumptions eao_ordinal_formula_induction.
