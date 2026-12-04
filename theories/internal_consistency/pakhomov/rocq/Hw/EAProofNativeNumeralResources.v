(** Uniform numeral resources for an actual frozen counterproof whose code
    lies in the literal 2S cut.  One supplied tower and one bounded H carrier
    serve every HNumeral branch below that packet cap.  This proves ordinal
    fit and literal Nat membership, not the remaining coded-truth clauses. *)
From Hw Require Import Syntax Theories HInterpretation TraceFormulas SuperexponentialCut EAInterpretation
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeCodingSyntax
  EANativeEvalTactics EANativeDivision EANativeCutSum EANativeFieldSemantics
  EANativeTowerSemantics EASumSemantics EAAckermannNumerals EAAckermannModelCarrier
  EAAckermannModel HRelationalSemantics EAAckermannOrdinalTrace EAAckermannOrdinalNaturals
  EAProofPredicateNumeralAxiom EAProofPredicatePacket EAProofNativeSyntaxPatterns
  EAProofNativeNumeralBounds EAProofNativeNumeralWitnesses HConsistencyPredicate.
Unset Implicit Arguments.

Definition eann_numerals_fit M cap tower width height B D (z : eah_carrier M D) :=
  forall rho ta tc tag claim,
    er_term_denote M rho ta tag -> er_term_denote M rho tc claim ->
    er_order M tag cap -> er_order M claim cap ->
    er_formula_denote M rho (eap_hnum_axiom_formula ta tc) ->
    exists index code (a : eah_carrier M D),
      ~er_order M height index /\ er_order M code claim /\ er_order M code cap /\
      eann_numeral_graph M index code /\ eas_unary_graph M eap_hnum_ex_pattern code claim /\
      eao_ordinal M index (eah_value M D a) /\
      er_formula_denote (eah_structure M tower width height B D z) (fun _ => a) h_nat_template.

Section NativeNumeralResources.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eann_counterproof_half_positive cap height rho : ean_half_relation M cap height ->
  er_formula_denote M (er_extend M cap rho) PrfCntH -> ~er_zero M height.
Proof.
  intros Hhalf H. unfold PrfCntH, eph_counterproof_formula in H.
  apply (proj1 (enc_bounded_exists_denote M classic A (er_extend M cap rho) (Var 0) _ cap
    ltac:(enc_eval A))) in H.
  destruct H as [root [Hroot H]]. apply (er_and_denote M classic) in H as [Hpacket Hproof].
  exact (eann_packet_half_positive M classic HM (er_extend M root (er_extend M cap rho))
    (Var 0) (ren_term S (Var 0)) cap height ltac:(enc_eval A) Hhalf Hpacket).
Qed.

Theorem eann_model_numeral_resources cap tower width height B D (z : eah_carrier M D) :
  ean_half_relation M cap height -> er_zero M (eah_value M D z) ->
  ean_field M tower width (eah_value M D z) D -> ent_tower_trace M tower width height B ->
  eann_numerals_fit M cap tower width height B D z.
Proof.
  intros Hhalf Hz HD HT rho ta tc tag claim Htag Hclaim Htagcap Hclaimcap H.
  destruct (eann_hnum_axiom_below_half M classic HM rho ta tc tag claim cap height
    Htag Hclaim Htagcap Hhalf H) as (index & code & Hi & Hcode & Hnum & Hex).
  destruct (eao_tower_natural_exists M classic HM tower width height B D z index Hz HD HT Hi)
    as [a [Hordinal Hnat]].
  exists index,code,a. split; [exact Hi|]. split; [exact Hcode|].
  split; [exact (ean_order_transitive M classic HM code claim cap Hcode Hclaimcap)|]. auto.
Qed.

(** All numerical parameters, including [cap], [height], and each numeral
    index, are native values in the arbitrary original EA model.  The
    half-height and tower are obtained from the actual double-cut formula.
    The actual packet header makes this shared carrier nonempty. *)
Theorem eann_counterproof_model_resources cap rho :
  eas_domain M double_superexp_cut_template cap ->
  er_formula_denote M (er_extend M cap rho) PrfCntH ->
  exists height D tower (z : eah_carrier M D),
    ean_half_relation M cap height /\ ~er_zero M height /\
    er_zero M (eah_value M D z) /\ ean_field M tower D (eah_value M D z) D /\
    ent_tower_trace M tower D height D /\
    hr_model (eah_structure M tower D height D D z) /\
    eann_numerals_fit M cap tower D height D D z.
Proof.
  intros Hcut Hproof.
  destruct (proj1 (eanc_double_cut_denote M classic A cap) Hcut) as [height [Hhalf Hsuper]].
  assert (Hheight : ~er_zero M height) by (exact (eann_counterproof_half_positive cap height rho Hhalf Hproof)).
  change (er_formula_denote M (fun _ => height) (superexp_cut_formula (Var 0))) in Hsuper.
  apply (proj1 (ent_superexp_denote M classic HM (fun _ => height) (Var 0) height
    ltac:(enc_eval A))) in Hsuper.
  destruct Hsuper as [D [tower [HT [zero [Hz HD]]]]].
  pose proof (eaa_zero_below_tower M classic HM tower D height D zero D Hz HD HT Hheight) as Hzero.
  pose (z := (exist _ zero Hzero : eah_carrier M D)).
  exists height,D,tower,z. split; [exact Hhalf|]. split; [exact Hheight|].
  split; [exact Hz|]. split; [exact HD|]. split; [exact HT|]. split.
  - exact (eah_tower_model M classic HM tower D height D D z Hz HD HT).
  - exact (eann_model_numeral_resources cap tower D height D D z Hhalf Hz HD HT).
Qed.

End NativeNumeralResources.
Print Assumptions eann_counterproof_half_positive.
Print Assumptions eann_model_numeral_resources.
Print Assumptions eann_counterproof_model_resources.
