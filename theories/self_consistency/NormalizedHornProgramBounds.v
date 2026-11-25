(** Bounds for every ground rule generated from a bounded local instance,
    including invalid candidates. Constructed substitution and shifted context
    lookup fields are charged. The final execution bound concerns saturation;
    enumeration and validation have separate operational obligations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes
  ExplicitRuleCodes ExplicitDecoderExecution PositiveNormalizationCertificates
  PositiveNormalizationSerialization PositiveNormalizationSyntaxBounds
  PositiveNormalizationSourceInput CertificateMassEncoding
  NormalizedHornRules NormalizedHornUniverse FiniteHornClosure FiniteHornExecution FiniteHornTables.
Module NormalizedHornProgramBounds.
Import ContextLookupCodes.ContextLookupCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationSourceInput.PositiveNormalizationSourceInput
  CertificateMassEncoding.CertificateMassEncoding
  NormalizedHornRules.NormalizedHornRules NormalizedHornUniverse.NormalizedHornUniverse.
Import ListNotations.

Lemma numeric_code x : x<=2^(code_size (encode_nat x)).
Proof.
  apply ExplicitDecoderExecution.nat_bound.
  rewrite ExplicitDecoderExecution.nat_value;apply nat_roundtrip.
Qed.
Lemma numeric_field x F : code_size (encode_nat x)<=F -> x<=2^F.
Proof. intro HF;eapply Nat.le_trans;[apply numeric_code|apply Nat.pow_le_mono_r;lia]. Qed.
Lemma term_nodes n (t:Term nat n) : nodes t<=code_size (encode_term t).
Proof. induction t;cbn [nodes encode_term code_size];lia. Qed.
Lemma term_encoding n (t:Term nat n) : forall F,code_size (encode_term t)<=F ->
  encodingSize t<=(2^F+2)*nodes t.
Proof.
  induction t;intros F HF;cbn [encode_term code_size] in HF;
    cbn [encodingSize nodes].
  - match type of HF with context [encode_nat ?r]=>pose proof (numeric_field r F ltac:(lia)) end;lia.
  - specialize (IHt1 F ltac:(lia));specialize (IHt2 F ltac:(lia));nia.
  - pose proof (numeric_field (fin_number f) F ltac:(lia));
      pose proof (fin_number_indexSize _ f);lia.
  - specialize (IHt1 F ltac:(lia));specialize (IHt2 F ltac:(lia));nia.
  - specialize (IHt1 F ltac:(lia));specialize (IHt2 F ltac:(lia));nia.
Qed.
Definition magnitude F:=(2^F+3)*(F+1).
Lemma magnitude_inflates F : F<=magnitude F /\ 2^F<=magnitude F.
Proof. unfold magnitude;nia. Qed.
Lemma term_field n (t:Term nat n) F : code_size (encode_term t)<=F -> encodingSize t<=magnitude F.
Proof. intro HF;pose proof (term_encoding _ t F HF);pose proof (term_nodes _ t);unfold magnitude;nia. Qed.
Lemma context_encoding n (G:Ctx nat n) : forall F,code_size (encode_ctx G)<=F ->
  context_weight G<=(2^F+3)*code_size (encode_ctx G).
Proof.
  induction G;intros F HF;cbn [context_weight encode_ctx empty_code extend_code code_size] in *;[lia|].
  specialize (IHG F ltac:(lia));pose proof (term_encoding _ t F ltac:(lia));
    pose proof (term_nodes _ t);nia.
Qed.
Lemma context_field n (G:Ctx nat n) F : code_size (encode_ctx G)<=F -> context_weight G<=magnitude F.
Proof. intro HF;pose proof (context_encoding _ G F HF);unfold magnitude;nia. Qed.
Lemma lookup_encoding n (G:Ctx nat n) : forall i,
  nodes (G!!i)<=context_weight G /\ encodingSize (G!!i)<=(n+1)*context_weight G.
Proof.
  induction G as [|n G IHG A];intro i;[dependent elimination i|].
  dependent elimination i as [fzero|fsucc j].
  - match type of G with Ctx nat ?k=>
      change (nodes (shift A)<=context_weight (G&A) /\
        encodingSize (shift A)<=(S k+1)*context_weight (G&A)) end.
    pose proof (encoding_shift _ A);pose proof (nodes_encoding _ A).
    assert (E:nodes (shift A)=nodes A) by apply nodes_rename.
    rewrite E;cbn [context_weight];split;nia.
  - match type of G with Ctx nat ?k=>
      change (nodes (shift (G!!j))<=context_weight (G&A) /\
        encodingSize (shift (G!!j))<=(S k+1)*context_weight (G&A)) end.
    destruct (IHG j) as [HN HE];pose proof (encoding_shift _ (G!!j)).
    assert (E:nodes (shift (G!!j))=nodes (G!!j)) by apply nodes_rename.
    rewrite E;cbn [context_weight];split;nia.
Qed.
Lemma lookup_code n (G:Ctx nat n) i U : n<=U -> context_weight G<=U ->
  code_size (encode_term (G!!i))<=3*(U+1)*U.
Proof.
  intros Hn HG;pose proof (proj2 (lookup_encoding _ G i));
    pose proof (serialized_term_bound _ (G!!i));nia.
Qed.
Lemma substitution_code n (B:Term nat (S n)) u U : encodingSize B<=U -> encodingSize u<=U ->
  code_size (encode_term (subst B u))<=16*(U+1)^3.
Proof.
  intros HB HU;pose proof (encoding_subst_at 0 n B u) as HS.
  change (encodingSize (subst B u)<=encodingSize B*(encodingSize u+0*nodes u+1+nodes u*nodes B)) in HS.
  pose proof (nodes_encoding _ B);pose proof (nodes_encoding _ u);
    pose proof (serialized_term_bound _ (subst B u)).
  assert (HX:nodes u*nodes B<=U*U) by (apply Nat.mul_le_mono;lia).
  assert (HY:encodingSize B*(encodingSize u+0*nodes u+1+nodes u*nodes B)<=U*(U+1+U*U))
    by (apply Nat.mul_le_mono;lia).
  cbn [Nat.pow];nia.
Qed.

Definition fact_bound F:=128*(magnitude F+1)^4.
Lemma substituted_fact_frame U : 16*(U+1)^3+4*U+8<=128*(U+1)^4.
Proof. cbn [Nat.pow];nia. Qed.
Ltac bound_numerals HF F U :=
  repeat match type of HF with
  | context [code_size (encode_nat ?x)] =>
    let z:=fresh "z" in let E:=fresh "Enat" in let H:=fresh "Hnat" in
    assert (H:x<=U) by (eapply Nat.le_trans;[exact (numeric_field x F ltac:(lia))|apply (proj2 (magnitude_inflates F))]);
    remember (code_size (encode_nat x)) as z eqn:E in HF
  end.
Ltac finish_fact HF F U :=
  cbn [encode_fact context typing ExplicitRuleCodes.encode_judgment encode_term
    encode_ctx empty_code extend_code encodeN encodeA encodeW code_size];
  written_nat_bounds;unfold fact_bound;fold U;cbn [Nat.pow];nia.

Theorem instance_facts i F : code_size (encode_instance i)<=F ->
  code_size (encode_fact (output i))<=fact_bound F /\
  Forall (fun j=>code_size (encode_fact j)<=fact_bound F) (inputs i).
Proof.
  intro HF;set (U:=magnitude F).
  pose proof (proj1 (magnitude_inflates F)) as HU;fold U in HU.
  destruct i;cbn [encode_instance ExplicitRuleCodes.encode_list code_size] in HF;
    bound_numerals HF F U.
  all: try match goal with G:Ctx nat _,i:Fin _ |- _ =>
    let HC:=fresh "HC" in let HL:=fresh "HL" in
    assert (HC:context_weight G<=U) by (apply context_field;lia);
    pose proof (lookup_code _ G i U ltac:(lia) HC) as HL end.
  all: try match goal with |- context [inputs (@HApplication ?n ?G ?f ?u ?A ?B ?C ?du ?v ?a ?b ?dc)] =>
    let HB:=fresh "HB" in let HV:=fresh "HV" in let HS:=fresh "HS" in
    assert (HB:encodingSize B<=U) by (apply term_field;lia);
    assert (HV:encodingSize v<=U) by (apply term_field;lia);
    pose proof (substitution_code _ B v U HB HV) as HS end.
  all: cbn [output inputs];split.
  all: repeat match goal with
    | |- Forall _ (_::_) => apply Forall_cons
    | |- Forall _ [] => apply Forall_nil end.
  all: first [match goal with |- context [ReadNormal (subst ?B ?u) _ _] =>
    cbn [encode_fact code_size];written_nat_bounds;
    eapply Nat.le_trans with (m:=16*(U+1)^3+4*U+8);
      [lia|unfold fact_bound;fold U;apply substituted_fact_frame] end
    | finish_fact HF F U].
Qed.

Lemma arity i : length (inputs i)<=8.
Proof. destruct i;cbn [inputs length];lia. Qed.
Definition label_bound F:=2^(6*fact_bound F+1).
Lemma fact_label F j : code_size (encode_fact j)<=fact_bound F -> label j<=label_bound F.
Proof.
  intro HF;unfold label,label_bound.
  eapply Nat.le_trans;[apply Nat.lt_le_incl,binary_upper|apply Nat.pow_le_mono_r;lia].
Qed.
Theorem ground_bounds i F : code_size (encode_instance i)<=F ->
  FiniteHornTables.rule_bounded (label_bound F) (ground i).
Proof.
  intro HF;destruct (instance_facts _ _ HF) as [HO HI];split.
  - apply fact_label,HO.
  - apply Forall_map;apply Forall_impl with (P:=fun j=>code_size (encode_fact j)<=fact_bound F);
      [intros;apply fact_label;assumption|exact HI].
Qed.
Lemma program_weight xs : FiniteHornExecution.weight (program xs)<=9*length xs.
Proof.
  induction xs as [|i xs IH];[reflexivity|].
  cbn [program filter map];destruct (valid i);cbn [map FiniteHornExecution.weight ground FiniteHornClosure.premises];
    fold (program xs);rewrite ?length_map;pose proof (arity i);cbn [length];lia.
Qed.
Theorem universe_program_fields F :
  Forall (FiniteHornTables.rule_bounded (label_bound F)) (program (universe F)).
Proof.
  apply Forall_forall;intros r HR;unfold program in HR;apply in_map_iff in HR as [i [<- HI]].
  apply ground_bounds,universe_fields;apply filter_In in HI;tauto.
Qed.
Theorem universe_program_weight F : FiniteHornExecution.weight (program (universe F))<=9*code_limit F.
Proof. pose proof (program_weight (universe F));pose proof (universe_count F);lia. Qed.
Theorem table_code_bound F :
  code_size (FiniteHornTables.encode_table (fst (FiniteHornExecution.run (program (universe F)))))<=
    1+(2*label_bound F+4)*(9*code_limit F)^2.
Proof.
  eapply Nat.le_trans;[apply FiniteHornTables.emitted_size,universe_program_fields|].
  apply Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.pow_le_mono_l,universe_program_weight.
Qed.
Theorem saturation_work F : snd (FiniteHornExecution.run (program (universe F)))<=40*(9*code_limit F+1)^4.
Proof.
  eapply Nat.le_trans;[apply FiniteHornExecution.run_work|].
  apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;pose proof (universe_program_weight F);lia.
Qed.
End NormalizedHornProgramBounds.
Print Assumptions NormalizedHornProgramBounds.instance_facts.
Print Assumptions NormalizedHornProgramBounds.ground_bounds.
Print Assumptions NormalizedHornProgramBounds.table_code_bound.
Print Assumptions NormalizedHornProgramBounds.saturation_work.
