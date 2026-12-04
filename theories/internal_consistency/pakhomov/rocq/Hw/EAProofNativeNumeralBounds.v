(** Native resource bounds for arbitrary HNumeral tags and frozen packet
    headers.  No numeral index or packet is decoded into external syntax. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec BitAccess ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeModelLaws EANativeOrder
  EANativeCodingSyntax EANativeEvalTactics EANativeCodingAlgebra EANativeDivision
  EADoubleCutDownward EAProofSyntaxPatterns EAProofPredicateDirectAxioms
  EAProofPredicateNumeralAxiom EAProofPredicatePacket EAProofNativeWords
  EAProofNativeWordsBounds EAProofNativeSyntaxValues EAProofNativeSyntaxFork
  EAProofNativeSyntaxConstructors EAProofNativeSyntaxPatterns
  EAProofNativeAtomsValues EAProofNativeAtomsBounds.
Import ListNotations.
Unset Implicit Arguments.

Section NativeNumeralBounds.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let Base := ean_model_base_laws M classic HM.

Lemma eann_atom_strict n c : eana_atom M n c -> ~er_order M c n.
Proof.
  intros H Hcn. destruct (er_binary_total M A 0 n n) as [nn Hnn].
  exact (eana_atom_twice M classic HM n c nn H Hnn
    (ean_order_transitive M classic HM c n nn Hcn (ean_add_lower_left M classic HM n n nn Hnn))).
Qed.

Lemma eann_fork_right_twice a b c bb : eas_fork_values M a b c ->
  er_addition M b b bb -> ~er_order M c bb.
Proof.
  intros Hfork Hbb. destruct (er_binary_total M A 0 a a) as [aa Haa].
  pose (rho := enc_values M [a;b;c]).
  exact (proj2 (eaw_fork_twice M classic HM rho (Var 0) (Var 1) (Var 2) a b c aa bb
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) Haa Hbb
    (proj2 (eas_fork_values_denote M classic HM rho (Var 0) (Var 1) (Var 2) a b c
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)) Hfork))).
Qed.

Lemma eann_fork_right_half a b tag cap height : eas_fork_values M a b tag ->
  er_order M tag cap -> ean_half_relation M cap height -> er_order M b height.
Proof.
  intros HF Hcap Hhalf. destruct (er_binary_total M A 0 b b) as [bb Hbb].
  assert (Hbbtag : er_order M bb tag).
  { destruct (ean_order_total M classic HM bb tag) as [H|H]; [exact H|].
    exfalso. exact (eann_fork_right_twice a b tag bb HF Hbb H). }
  exact (ecd_half_monotone M classic HM bb cap b height
    (ean_order_transitive M classic HM bb tag cap Hbbtag Hcap) (or_introl Hbb) Hhalf).
Qed.

Lemma eann_hnum_tag_parts rho tn ta n tag :
  er_term_denote M rho tn n -> er_term_denote M rho ta tag ->
  er_formula_denote M rho (eap_hnum_tag_formula tn ta) ->
  exists head payload, er_order M head tag /\ er_order M payload tag /\
    eas_fork_values M head payload tag /\ eana_atom M n payload.
Proof.
  intros Hn Htag H. destruct (er_term_total M A rho (eap_literal 4%N)) as [four Hfour].
  unfold eap_hnum_tag_formula in H.
  apply (proj1 (eas_pattern_values_denote M classic HM rho eap_hnum_tag_pattern
    (fun _ => eap_literal 4%N) (fun _ => tn) (fun _ => four) (fun _ => n) ta tag
    ltac:(intro; exact Hfour) ltac:(intro; exact Hn) Htag)) in H.
  destruct H as (head & payload & Hhead & Hpayload & Hfork & Hfixed & Hatom).
  exists head,payload. auto.
Qed.

Theorem eann_hnum_tag_twice rho tn ta n tag nn :
  er_term_denote M rho tn n -> er_term_denote M rho ta tag -> er_addition M n n nn ->
  er_formula_denote M rho (eap_hnum_tag_formula tn ta) -> ~er_order M tag nn.
Proof.
  intros Hn Htag Hnn H Hbad.
  destruct (eann_hnum_tag_parts rho tn ta n tag Hn Htag H) as (head & payload & Hhead & Hpayload & Hfork & Hatom).
  exact (eana_atom_twice M classic HM n payload nn Hatom Hnn
    (ean_order_transitive M classic HM payload tag nn Hpayload Hbad)).
Qed.

Theorem eann_hnum_below_half rho tn ta n tag cap height :
  er_term_denote M rho tn n -> er_term_denote M rho ta tag -> er_order M tag cap ->
  ean_half_relation M cap height -> er_formula_denote M rho (eap_hnum_tag_formula tn ta) ->
  ~er_order M height n.
Proof.
  intros Hn Htag Hcap Hhalf H Hhn.
  destruct (eann_hnum_tag_parts rho tn ta n tag Hn Htag H) as (head & payload & Hhead & Hpayload & Hfork & Hatom).
  exact (eann_atom_strict n payload Hatom
    (ean_order_transitive M classic HM payload height n
      (eann_fork_right_half head payload tag cap height Hfork Hcap Hhalf) Hhn)).
Qed.

Theorem eann_packet_half_positive rho root code cap height :
  er_term_denote M rho code cap -> ean_half_relation M cap height ->
  er_formula_denote M rho (eph_packet_formula root code) -> ~er_zero M height.
Proof.
  intros Hcap Hhalf H Hz. unfold eph_packet_formula, eph_packet_pattern in H.
  apply (eas_pattern_fork_values M classic HM rho _ _ (fun _ => root) (fun _ => zero) code cap Hcap) in H.
  destruct H as (a & b & Ha & Hb & HF & Hfixed & Hrest).
  pose proof (eann_fork_right_half a b cap cap height HF (ean_order_reflexive M classic HM cap) Hhalf) as Hbh.
  destruct HF as (len & prefix & Hlen & Hp & blen & Hnz & Hblen & Heq).
  apply (eaw_length_nonzero M classic HM b blen Hblen).
  exact (proj2 (er_zero_proper M A b height (proj1 (erb_order_zero M Base b height Hz) Hbh)) Hz).
Qed.

End NativeNumeralBounds.
Print Assumptions eann_hnum_tag_twice.
Print Assumptions eann_hnum_below_half.
Print Assumptions eann_packet_half_positive.
