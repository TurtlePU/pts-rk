(** The literal frozen numeral-code graph is synchronized with a native
    ordinal trace at the same possibly nonstandard index.  A later truth
    table instantiates the explicitly guarded two-slot transfer formula. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax
  EANativeFieldSemantics EANativeFields EANativeEvalTactics EANativeOrder
  EANativeRelationTrace EANativeRecoding EAAckermannNumerals
  EAAckermannOrdinalSemantics EAAckermannOrdinalTrace EAAckermannOrdinalSynchronization
  EAProofPredicateNumeral.
Unset Implicit Arguments.

Section NativeNumerals.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eapn_numeral_trace rho tn tc n code :
  er_term_denote M rho tn n -> er_term_denote M rho tc code ->
  er_formula_denote M rho (eap_numeral_formula tn tc) ->
  exists payload width initial z,
    er_successor M code width /\
    er_term_denote M (er_extend M payload rho) eap_numeral_initial initial /\
    er_zero M z /\
    enrt_trace M (er_extend M payload rho) eap_numeral_step_formula payload width n initial code /\
    ean_field M payload width z code.
Proof.
  intros Hn Hcode H. destruct (er_term_total M A rho (eap_numeral_capacity tn tc)) as [cap Hcap].
  unfold eap_numeral_formula in H.
  rewrite (enc_bounded_exists_denote M classic A rho (eap_numeral_capacity tn tc) _ cap Hcap) in H.
  destruct H as [payload [Hpayload Hbody]]. apply (er_and_denote M classic) in Hbody as [Htrace Hhead].
  destruct (er_unary_total M A 0 code) as [width Hwidth], (er_zero_total M A) as [z Hz],
    (er_term_total M A (er_extend M payload rho) eap_numeral_initial) as [initial Hinitial].
  exists payload,width,initial,z. split; [exact Hwidth|]. split; [exact Hinitial|]. split; [exact Hz|].
  split.
  - exact (proj1 (enrt_trace_denote M classic HM (er_extend M payload rho) eap_numeral_step_formula
      (Var 0) (succ (ren_term S tc)) (ren_term S tn) eap_numeral_initial (ren_term S tc)
      payload width n initial code ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
      Hinitial ltac:(enc_eval A)) Htrace).
  - exact (proj1 (ean_field_denote M classic A (er_extend M payload rho)
      (Var 0) (succ (ren_term S tc)) zero (ren_term S tc) payload width z code
      ltac:(enc_eval A) ltac:(enc_eval A) Hz ltac:(enc_eval A)) Hhead).
Qed.

(** R has the ordinal value at slot zero and the literal formula code at
    slot one.  Its remaining free variables have valuation [parameters].
    The base and step hypotheses mention the actual frozen numerical syntax
    formulas, with no external decoding of [n] or [code]. *)
Theorem eapn_numeral_ordinal_synchronize R parameters : delta0b TEA R = true ->
  (forall tau initial z, er_term_denote M tau eap_numeral_initial initial -> er_zero M z ->
    enrt_relation M parameters R initial z) ->
  (forall tau x y a b, enrt_relation M tau eap_numeral_step_formula x y ->
    eaa_set_successor M a b -> enrt_relation M parameters R x a -> enrt_relation M parameters R y b) ->
  forall rho tn tc n code a,
    er_term_denote M rho tn n -> er_term_denote M rho tc code ->
    er_formula_denote M rho (eap_numeral_formula tn tc) -> eao_ordinal M n a ->
    enrt_relation M parameters R code a.
Proof.
  intros HR Hbase Hstep rho tn tc n code a Hn Hcode Hnum
    (d & v & C & zz & Hzz & Hordinal & Ha).
  destruct (eapn_numeral_trace rho tn tc n code Hn Hcode Hnum)
    as (payload & width & initial & z & Hwidth & Hinitial & Hz & Htrace & Hhead).
  refine (eans_trace_synchronize M classic HM R parameters eap_numeral_step_formula
    (er_extend M payload rho) payload width n initial code d v C HR Htrace Hordinal _ _
    z (ean_zero_le M classic HM z n Hz) code a Hhead _).
  - intros q Hq. exact (Hbase (er_extend M payload rho) initial q Hinitial Hq).
  - intros x y b q HS Hsucc H. exact (Hstep (er_extend M payload rho) x y b q HS Hsucc H).
  - exact (enc_field_index M classic HM d v zz z a (er_zero_unique M A zz z Hzz Hz) Ha).
Qed.

End NativeNumerals.

Print Assumptions eapn_numeral_trace.
Print Assumptions eapn_numeral_ordinal_synchronize.
