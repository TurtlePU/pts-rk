(** Native H typing of every code in the literal numeral trace.  Fixed
    syntax fragments are finite literals; the index may be nonstandard and
    is handled by the original EA bounded induction scheme. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeCodingSyntax
  EANativeEvalTactics EANativeFieldSemantics EANativeFields EANativeRecoding
  EANativeRelationTrace EABoundedReverseInduction EAAckermannOrdinalSynchronization
  EAProofSyntaxPatterns EAProofSyntaxH EAProofSyntaxHGuards EAProofSyntaxHConstructors
  EAProofPredicateDirectAxioms EAProofPredicateNumeral EAProofNativeSyntaxPatterns
  EAProofNativeSyntaxShapes EAProofNativeSyntaxTyping EAProofNativeContextPatterns
  EAProofNativeFixedSyntax EAProofNativeNumerals EAProofNativeNumeralWitnesses.
Import ListNotations.
Unset Implicit Arguments.

Inductive eann_formula_pattern : eap_pattern -> Prop :=
| EANN_Code i : eann_formula_pattern (EAPCode i)
| EANN_Fixed p : formula_wf TH p = true -> eann_formula_pattern (EAPFixed (enc_formula p))
| EANN_Imp p q : eann_formula_pattern p -> eann_formula_pattern q -> eann_formula_pattern (eap_pat_imp p q)
| EANN_Not p : eann_formula_pattern p -> eann_formula_pattern (eap_pat_not p)
| EANN_All p : eann_formula_pattern p -> eann_formula_pattern (eap_pat_all p).

Definition eann_typed_relation := eap_h_diagram_formula false (Var 1).
Lemma eann_typed_relation_delta0 : delta0b TEA eann_typed_relation = true.
Proof. apply delta0b_correct. split; [apply eap_h_diagram_language; reflexivity|apply eap_h_diagram_bounded]. Qed.

Section NumeralTyping.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eann_formula_pattern_typed p : eann_formula_pattern p -> forall values numbers code,
  (forall i, eas_h_typed M false (values i)) -> eas_pattern_values M p values numbers code ->
  eas_h_typed M false code.
Proof.
  intro Hp. induction Hp as [i|p Hp|p q Hp IHp Hq IHq|p Hp IH|p Hp IH]; intros values numbers code HV H.
  - exact (proj2 (eas_h_typed_proper M HM false code (values i) H) (HV i)).
  - exact (eann_fixed_formula_typed M classic HM p code Hp H).
  - destruct (eac_binary_parts M classic HM [Atom 4] p q values numbers code H) as (a & b & Hg & Ha & Hb).
    exact (eas_h_imp_typed M classic HM a b code (IHp values numbers a HV Ha) (IHq values numbers b HV Hb) Hg).
  - destruct (eac_unary_parts M classic HM [Atom 5] p values numbers code H) as (a & Hg & Ha).
    exact (eas_h_not_typed M classic HM a code (IH values numbers a HV Ha) Hg).
  - destruct (eac_unary_parts M classic HM [Atom 6] p values numbers code H) as (a & Hg & Ha).
    exact (eas_h_all_typed M classic HM a code (IH values numbers a HV Ha) Hg).
Qed.

Lemma eann_numeral_step_graph rho x y :
  enrt_relation M rho eap_numeral_step_formula x y <->
  eas_unary_graph M eap_numeral_step_pattern x y.
Proof. apply eas_unary_graph_denote; enc_eval A. Qed.

Theorem eann_numeral_step_typed rho x y :
  enrt_relation M rho eap_numeral_step_formula x y -> eas_h_typed M false x -> eas_h_typed M false y.
Proof.
  intros HS Hx. destruct (er_zero_total M A) as [z Hz].
  unfold enrt_relation, eap_numeral_step_formula, eap_unary_formula in HS.
  apply (proj1 (eas_pattern_values_denote M classic HM (er_extend M y (er_extend M x rho))
    eap_numeral_step_pattern (fun _ => Var 1) (fun _ => zero)
    (fun _ => x) (fun _ => z) (Var 0) y
    ltac:(intro; cbn beta; enc_eval A) ltac:(intro; exact Hz) ltac:(enc_eval A))) in HS.
  assert (HP : eann_formula_pattern eap_numeral_step_pattern).
  { unfold eap_numeral_step_pattern, eap_pat_ex, eap_pat_and.
    repeat constructor; reflexivity. }
  exact (eann_formula_pattern_typed eap_numeral_step_pattern HP (fun _ => x) (fun _ => z) y
    ltac:(intro; exact Hx) HS).
Qed.

Theorem eann_numeral_initial_typed rho initial : er_term_denote M rho eap_numeral_initial initial ->
  eas_h_typed M false initial.
Proof.
  intro H. apply (eann_fixed_formula_typed M classic HM (numeral 0) initial eq_refl).
  exact (proj1 (eann_fixed_denote M HM rho (enc_formula (numeral 0)) initial) H).
Qed.

Lemma eann_typed_relation_denote rho x y :
  enrt_relation M rho eann_typed_relation x y <-> eas_h_typed M false x.
Proof. apply eas_h_typed_denote; enc_eval A. Qed.

Theorem eann_numeral_trace_typed rho payload width n initial bound :
  enrt_trace M rho eap_numeral_step_formula payload width n initial bound ->
  eas_h_typed M false initial -> forall i, er_order M i n -> forall code,
    ean_field M payload width i code -> eas_h_typed M false code.
Proof.
  intros HT Hinitial. destruct HT as (z & sn & Hz & Hsn & Hcap & Hlast & Hhead & Hedges).
  assert (H : forall i, er_order M i n -> eans_fields M rho eann_typed_relation payload width payload width i).
  { apply (ean_bounded_reverse_induction M classic HM
      (eans_fields M rho eann_typed_relation payload width payload width) n).
    - exact (eans_fields_definable M classic HM eann_typed_relation rho payload width payload width eann_typed_relation_delta0).
    - intros x y Hx Hy. apply (proj2 (eann_typed_relation_denote rho x y)).
      exact (proj2 (eas_h_typed_proper M HM false x initial
        (ean_field_unique M classic HM payload width n x initial Hx Hlast)) Hinitial).
    - intros i si Hi Hsi Hsin IH x y Hx Hy.
      destruct (Hedges i si Hi Hsi Hsin) as (u & v & Hu & Hv & Hfu & Hfv & HS).
      apply (proj2 (eann_typed_relation_denote rho x y)).
      apply (proj2 (eas_h_typed_proper M HM false x v
        (ean_field_unique M classic HM payload width i x v Hx Hfv))).
      apply (eann_numeral_step_typed rho u v HS).
      exact (proj1 (eann_typed_relation_denote rho u u) (IH u u Hfu Hfu)). }
  intros i Hi code Hcode. exact (proj1 (eann_typed_relation_denote rho code code)
    (H i Hi code code Hcode Hcode)).
Qed.

Theorem eann_numeral_typed rho tn tc n code : er_term_denote M rho tn n -> er_term_denote M rho tc code ->
  er_formula_denote M rho (eap_numeral_formula tn tc) -> eas_h_typed M false code.
Proof.
  intros Hn Hcode Hnum. destruct (eapn_numeral_trace M classic HM rho tn tc n code Hn Hcode Hnum)
    as (payload & width & initial & z & Hwidth & Hinitial & Hz & HT & Hhead).
  exact (eann_numeral_trace_typed (er_extend M payload rho) payload width n initial code HT
    (eann_numeral_initial_typed _ initial Hinitial) z (ean_zero_le M classic HM z n Hz) code Hhead).
Qed.

Theorem eann_numeral_graph_typed n code : eann_numeral_graph M n code -> eas_h_typed M false code.
Proof. apply (eann_numeral_typed (enc_values M [code;n]) (Var 1) (Var 0) n code); enc_eval A. Qed.

End NumeralTyping.
Print Assumptions eann_formula_pattern_typed.
Print Assumptions eann_numeral_trace_typed.
Print Assumptions eann_numeral_typed.
