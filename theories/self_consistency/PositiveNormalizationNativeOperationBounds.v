(** Sizes of actual original annotated PTS operation witnesses.  The bounds
    count the whole native term, including fixed constructor annotations and
    quoted fields; they are not bounds for execution time or internal admission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution BranchingCarrier NamedBeta
  PositiveNormalizationSyntaxBounds PositiveNormalizationNativeDataBounds
  ResourceAnalysisShift ResourceSourceLiftBinaryRealization
  ResourceSourceLiftIndex ResourceSourceLiftIndexRealization
  ResourceSourceLift ResourceSourceLiftRealization ResourceSourceSubstitution
  ResourceSourceSubstitutionRealization ResourceSubstitutionSplice
  ResourceSubstitutionNativeUnselectedRealization.
Import ListNotations.
Module PositiveNormalizationNativeOperationBounds.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationNativeDataBounds.PositiveNormalizationNativeDataBounds.
Local Notation quote := BranchingCarrier.BranchingCarrier.quote.
Local Notation shift_index := ResourceAnalysisShift.ResourceAnalysisShift.shift_index.
Local Notation index_witness := ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness.
Local Notation lift_witness := ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness.
Local Notation shifted_code := ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code.

Lemma binary_budget_mono s t : s<=t -> binary_budget s<=binary_budget t.
Proof. intro H;unfold binary_budget;apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;lia. Qed.
Lemma quote_nat_size i s : i<=s -> encodingSize(quote(encode_nat i))<=quote_constant*(2*s+1).
Proof. intro H;pose proof(quote_size(encode_nat i));pose proof(nat_code_value_bound i);nia. Qed.
Lemma shift_index_size k i : shift_index k i<=S i.
Proof. rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_index_formula;destruct(i<?k);lia. Qed.

Definition index_heads := [ResourceSourceLiftIndex.ResourceSourceLiftIndex.zero;
  ResourceSourceLiftIndex.ResourceSourceLiftIndex.bound;
  ResourceSourceLiftIndex.ResourceSourceLiftIndex.step].
Definition index_frame s := 10+terms_weight index_heads+
  6*(quote_constant*(2*S s+1))+3*binary_budget(S s).
Lemma index_head_size h : In h index_heads -> encodingSize h<=terms_weight index_heads.
Proof. apply term_in_weight. Qed.
Ltac index_head h := pose proof(index_head_size h ltac:(unfold index_heads;cbn[In];auto)).
Local Opaque ResourceSourceLiftIndex.ResourceSourceLiftIndex.zero
  ResourceSourceLiftIndex.ResourceSourceLiftIndex.bound
  ResourceSourceLiftIndex.ResourceSourceLiftIndex.step.

Theorem index_witness_size k i s : k<=s -> i<=s ->
  encodingSize(index_witness k i)<=S k*index_frame s.
Proof.
  revert i;induction k as[|k IH];intros i Hk Hi.
  - cbn[index_witness];unfold ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.zero_application.
    rewrite apply_spine_size;cbn[terms_weight fold_right length].
    index_head ResourceSourceLiftIndex.ResourceSourceLiftIndex.zero.
    pose proof(quote_nat_size i(S s)ltac:(lia));pose proof(quote_nat_size(S i)(S s)ltac:(lia)).
    pose proof(natural_successor_witness_size i);pose proof(binary_budget_mono i(S s)ltac:(lia)).
    unfold index_frame;nia.
  - destruct i as[|i].
    + cbn[index_witness];unfold ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.bound_application.
      rewrite apply_spine_size;cbn[terms_weight fold_right length].
      index_head ResourceSourceLiftIndex.ResourceSourceLiftIndex.bound.
      pose proof(quote_nat_size k(S s)ltac:(lia));pose proof(quote_nat_size(S k)(S s)ltac:(lia)).
      pose proof(natural_successor_witness_size k);pose proof(binary_budget_mono k(S s)ltac:(lia)).
      unfold index_frame;nia.
    + cbn[index_witness];unfold ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.step_application.
      rewrite apply_spine_size;cbn[terms_weight fold_right length].
      index_head ResourceSourceLiftIndex.ResourceSourceLiftIndex.step.
      pose proof(shift_index_size k i).
      pose proof(quote_nat_size k(S s)ltac:(lia));pose proof(quote_nat_size i(S s)ltac:(lia)).
      pose proof(quote_nat_size(shift_index k i)(S s)ltac:(lia)).
      pose proof(quote_nat_size(S k)(S s)ltac:(lia));pose proof(quote_nat_size(S i)(S s)ltac:(lia)).
      pose proof(quote_nat_size(S(shift_index k i))(S s)ltac:(lia)).
      pose proof(natural_successor_witness_size k);pose proof(natural_successor_witness_size i).
      pose proof(natural_successor_witness_size(shift_index k i)).
      pose proof(binary_budget_mono k(S s)ltac:(lia));pose proof(binary_budget_mono i(S s)ltac:(lia)).
      pose proof(binary_budget_mono(shift_index k i)(S s)ltac:(lia)).
      specialize(IH i ltac:(lia)ltac:(lia));unfold index_frame in *;nia.
Qed.

Lemma structural_fin_number n(i:Fin n) : Structural.fin_number i=fin_number i.
Proof. reflexivity. Qed.

Lemma shifted_code_size n(M:Term nat n) k : code_size(shifted_code k M)<=6*encodingSize M.
Proof.
  revert k;induction M as[n r|n M1 IHM1 M2 IHM2|n f|n M1 IHM1 M2 IHM2|n M1 IHM1 M2 IHM2];intro k;cbn[shifted_code sort_code var_code pi_code lam_code app_code code_size encodingSize];rewrite ?structural_fin_number.
  - pose proof(nat_code_value_bound r);lia.
  - specialize(IHM1 k);specialize(IHM2(S k));lia.
  - pose proof(nat_code_value_bound(shift_index k(fin_number f))).
    pose proof(shift_index_size k(fin_number f));pose proof(fin_number_indexSize _ f);lia.
  - specialize(IHM1 k);specialize(IHM2(S k));lia.
  - specialize(IHM1 k);specialize(IHM2 k);lia.
Qed.

Definition lift_heads := [ResourceSourceLift.ResourceSourceLift.sort;
  ResourceSourceLift.ResourceSourceLift.variable;
  ResourceSourceLift.ResourceSourceLift.binder true;
  ResourceSourceLift.ResourceSourceLift.binder false;
  ResourceSourceLift.ResourceSourceLift.application].
Definition field_cap s := 6*quote_constant*S s.
Definition lift_frame s := 10+terms_weight lift_heads+6*field_cap s+
  binary_budget(S s)+S s*index_frame(S s).
Lemma lift_head_size h : In h lift_heads -> encodingSize h<=terms_weight lift_heads.
Proof. apply term_in_weight. Qed.
Ltac lift_head h := pose proof(lift_head_size h ltac:(unfold lift_heads;cbn[In];auto 6)).
Local Opaque ResourceSourceLift.ResourceSourceLift.sort
  ResourceSourceLift.ResourceSourceLift.variable
  ResourceSourceLift.ResourceSourceLift.binder
  ResourceSourceLift.ResourceSourceLift.application.

Lemma quote_nat_field i s : i<=S s -> encodingSize(quote(encode_nat i))<=field_cap s.
Proof. intro H;pose proof(quote_nat_size i(S s)H);unfold field_cap;nia. Qed.
Lemma quote_term_field n(M:Term nat n)s : encodingSize M<=s ->
  encodingSize(quote(encode_term M))<=field_cap s.
Proof. intro H;pose proof(quote_size(encode_term M));pose proof(serialized_term_bound n M);unfold field_cap;nia. Qed.
Lemma quote_shifted_field n(M:Term nat n)k s : encodingSize M<=s ->
  encodingSize(quote(shifted_code k M))<=field_cap s.
Proof. intro H;pose proof(quote_size(shifted_code k M));pose proof(shifted_code_size n M k);unfold field_cap;nia. Qed.

Theorem lift_witness_size n(M:Term nat n) : forall k s,
  k+encodingSize M<=s -> encodingSize(lift_witness k M)<=nodes M*lift_frame s.
Proof.
  induction M as[n r|n M1 IHM1 M2 IHM2|n f|n M1 IHM1 M2 IHM2|n M1 IHM1 M2 IHM2];intros k s0 HS;cbn[encodingSize]in HS;cbn[lift_witness];rewrite ?structural_fin_number.
  - unfold ResourceSourceLiftRealization.ResourceSourceLiftRealization.sort_application.
    rewrite apply_spine_size;cbn[terms_weight fold_right length nodes].
    lift_head ResourceSourceLift.ResourceSourceLift.sort.
    pose proof(quote_nat_field k s0 ltac:(lia));pose proof(quote_nat_field r s0 ltac:(lia)).
    pose proof(natural_witness_size r);pose proof(binary_budget_mono r(S s0)ltac:(lia)).
    unfold lift_frame;nia.
  - unfold ResourceSourceLiftRealization.ResourceSourceLiftRealization.binder_application.
    rewrite apply_spine_size;cbn[terms_weight fold_right length nodes].
    lift_head(ResourceSourceLift.ResourceSourceLift.binder true).
    pose proof(quote_nat_field k s0 ltac:(lia));pose proof(quote_nat_field(S k)s0 ltac:(lia)).
    pose proof(quote_term_field _ M1 s0 ltac:(lia));pose proof(quote_term_field _ M2 s0 ltac:(lia)).
    pose proof(quote_shifted_field _ M1 k s0 ltac:(lia));pose proof(quote_shifted_field _ M2(S k)s0 ltac:(lia)).
    pose proof(natural_successor_witness_size k);pose proof(binary_budget_mono k(S s0)ltac:(lia)).
    specialize(IHM1 k s0 ltac:(lia));specialize(IHM2(S k)s0 ltac:(lia)).
    unfold lift_frame in *;nia.
  - unfold ResourceSourceLiftRealization.ResourceSourceLiftRealization.variable_application.
    rewrite apply_spine_size;cbn[terms_weight fold_right length nodes].
    lift_head ResourceSourceLift.ResourceSourceLift.variable.
    pose proof(fin_number_indexSize _ f);pose proof(shift_index_size k(fin_number f)).
    pose proof(quote_nat_field k s0 ltac:(lia));pose proof(quote_nat_field(fin_number f)s0 ltac:(lia)).
    pose proof(quote_nat_field(shift_index k(fin_number f))s0 ltac:(lia)).
    pose proof(index_witness_size k(fin_number f)(S s0)ltac:(lia)ltac:(lia)).
    unfold lift_frame;nia.
  - unfold ResourceSourceLiftRealization.ResourceSourceLiftRealization.binder_application.
    rewrite apply_spine_size;cbn[terms_weight fold_right length nodes].
    lift_head(ResourceSourceLift.ResourceSourceLift.binder false).
    pose proof(quote_nat_field k s0 ltac:(lia));pose proof(quote_nat_field(S k)s0 ltac:(lia)).
    pose proof(quote_term_field _ M1 s0 ltac:(lia));pose proof(quote_term_field _ M2 s0 ltac:(lia)).
    pose proof(quote_shifted_field _ M1 k s0 ltac:(lia));pose proof(quote_shifted_field _ M2(S k)s0 ltac:(lia)).
    pose proof(natural_successor_witness_size k);pose proof(binary_budget_mono k(S s0)ltac:(lia)).
    specialize(IHM1 k s0 ltac:(lia));specialize(IHM2(S k)s0 ltac:(lia)).
    unfold lift_frame in *;nia.
  - unfold ResourceSourceLiftRealization.ResourceSourceLiftRealization.app_application.
    rewrite apply_spine_size;cbn[terms_weight fold_right length nodes].
    lift_head ResourceSourceLift.ResourceSourceLift.application.
    pose proof(quote_nat_field k s0 ltac:(lia)).
    pose proof(quote_term_field _ M1 s0 ltac:(lia));pose proof(quote_term_field _ M2 s0 ltac:(lia)).
    pose proof(quote_shifted_field _ M1 k s0 ltac:(lia));pose proof(quote_shifted_field _ M2 k s0 ltac:(lia)).
    specialize(IHM1 k s0 ltac:(lia));specialize(IHM2 k s0 ltac:(lia)).
    unfold lift_frame in *;nia.
Qed.

Local Notation substituted_code := ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.substituted_code.
Local Notation substitution_witness := ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness.
Local Notation lower_index := ResourceSubstitutionSplice.ResourceSubstitutionSplice.lower_index.
Lemma lower_index_size k i : lower_index k i<=i.
Proof. unfold lower_index;destruct(i<?k);lia. Qed.

(** The second cap pays the repeated shifts of the current replacement along
    one source branch; unlike repeated doubling, it is stable under a binder. *)
Lemma substituted_code_size m(M:Term nat m) : forall n k(v:Term nat n)s,
  encodingSize v+nodes M*nodes v<=s ->
  code_size(substituted_code k v M)<=6*encodingSize M*S s.
Proof.
  induction M as[m r|m A IHA B IHB|m i|m A IHA B IHB|m A IHA B IHB];
    intros n k v s HV;cbn[nodes]in HV;cbn[substituted_code sort_code var_code pi_code lam_code app_code code_size encodingSize].
  - pose proof(nat_code_value_bound r);nia.
  - pose proof(encoding_shift n v);pose proof(nodes_rename v (S n) fsucc)as EN.
    change(nodes(shift v)=nodes v)in EN.
    specialize(IHA n k v s ltac:(nia));specialize(IHB(S n)(S k)(shift v)s ltac:(nia));nia.
  - unfold ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.point.
    destruct(fin_number i=?k).
    + pose proof(serialized_term_bound n v);nia.
    + cbn[var_code code_size];pose proof(nat_code_value_bound(lower_index k(fin_number i))).
      pose proof(lower_index_size k(fin_number i));pose proof(fin_number_indexSize _ i);nia.
  - pose proof(encoding_shift n v);pose proof(nodes_rename v (S n) fsucc)as EN.
    change(nodes(shift v)=nodes v)in EN.
    specialize(IHA n k v s ltac:(nia));specialize(IHB(S n)(S k)(shift v)s ltac:(nia));nia.
  - specialize(IHA n k v s ltac:(nia));specialize(IHB n k v s ltac:(nia));nia.
Qed.

Definition substitution_heads := [ResourceSourceSubstitution.ResourceSourceSubstitution.sort;
  ResourceSourceSubstitution.ResourceSourceSubstitution.selected;
  ResourceSourceSubstitution.ResourceSourceSubstitution.other;
  ResourceSourceSubstitution.ResourceSourceSubstitution.binder true;
  ResourceSourceSubstitution.ResourceSourceSubstitution.binder false;
  ResourceSourceSubstitution.ResourceSourceSubstitution.application].
Definition substitution_field_cap s := 6*quote_constant*(S s)^2.
Definition substitution_frame s := 16+terms_weight substitution_heads+8*substitution_field_cap s+
  binary_budget(S s)+generation_constant*(3*s)^2+S s*index_frame(S s)+s*lift_frame s.
Lemma substitution_head_size h : In h substitution_heads -> encodingSize h<=terms_weight substitution_heads.
Proof. apply term_in_weight. Qed.
Ltac substitution_head h := pose proof(substitution_head_size h
  ltac:(unfold substitution_heads;cbn[In];auto 7)).
Local Opaque ResourceSourceSubstitution.ResourceSourceSubstitution.sort
  ResourceSourceSubstitution.ResourceSourceSubstitution.selected
  ResourceSourceSubstitution.ResourceSourceSubstitution.other
  ResourceSourceSubstitution.ResourceSourceSubstitution.binder
  ResourceSourceSubstitution.ResourceSourceSubstitution.application.

Lemma field_cap_substitution s : field_cap s<=substitution_field_cap s.
Proof. unfold field_cap,substitution_field_cap;cbn[Nat.pow];nia. Qed.
Lemma quote_substituted_field m(M:Term nat m)n k(v:Term nat n)s :
  encodingSize M<=s -> encodingSize v+nodes M*nodes v<=s ->
  encodingSize(quote(substituted_code k v M))<=substitution_field_cap s.
Proof.
  intros HM HV;pose proof(substituted_code_size m M n k v s HV).
  pose proof(quote_size(substituted_code k v M));unfold substitution_field_cap;cbn[Nat.pow];nia.
Qed.

Theorem substitution_witness_size m(M:Term nat m) : forall n k(v:Term nat n)s,
  k+encodingSize M<=s -> encodingSize v+nodes M*nodes v<=s ->
  encodingSize(substitution_witness k v M)<=nodes M*substitution_frame s.
Proof.
  induction M as[m r|m A IHA B IHB|m i|m A IHA B IHB|m A IHA B IHB];
    intros n k v s HM HV;cbn[nodes]in HV;cbn[encodingSize]in HM;cbn[substitution_witness].
  - unfold ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.sort_application.
    rewrite Structural.lift_closed_zero,apply_spine_size;cbn[terms_weight fold_right length nodes].
    substitution_head ResourceSourceSubstitution.ResourceSourceSubstitution.sort.
    pose proof(quote_nat_field k s ltac:(lia));pose proof(quote_nat_field r s ltac:(lia)).
    pose proof(quote_term_field n v s ltac:(lia));pose proof(field_cap_substitution s).
    pose proof(natural_witness_size r);pose proof(binary_budget_mono r(S s)ltac:(lia)).
    unfold substitution_frame;nia.
  - unfold ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.binder_application.
    rewrite Structural.lift_closed_zero,apply_spine_size;cbn[terms_weight fold_right length nodes].
    substitution_head(ResourceSourceSubstitution.ResourceSourceSubstitution.binder true).
    pose proof(encoding_shift n v);pose proof(nodes_rename v(S n)fsucc)as EN.
    change(nodes(shift v)=nodes v)in EN.
    assert(HVA:encodingSize v+nodes A*nodes v<=s)by nia.
    assert(HVB:encodingSize(shift v)+nodes B*nodes(shift v)<=s)by nia.
    pose proof(quote_nat_field k s ltac:(lia));pose proof(quote_nat_field(S k)s ltac:(lia)).
    pose proof(quote_term_field n v s ltac:(lia));pose proof(quote_term_field(S n)(shift v)s ltac:(nia)).
    pose proof(quote_term_field _ A s ltac:(lia));pose proof(quote_term_field _ B s ltac:(lia)).
    pose proof(quote_substituted_field _ A n k v s ltac:(lia)HVA).
    pose proof(quote_substituted_field _ B(S n)(S k)(shift v)s ltac:(lia)HVB).
    pose proof(field_cap_substitution s);pose proof(natural_successor_witness_size k).
    pose proof(binary_budget_mono k(S s)ltac:(lia)).
    pose proof(lift_witness_size n v 0 s ltac:(lia));pose proof(nodes_encoding n v).
    specialize(IHA n k v s ltac:(lia)HVA);specialize(IHB(S n)(S k)(shift v)s ltac:(lia)HVB).
    unfold substitution_frame in *;nia.
  - destruct(fin_number i=?k)eqn:EI.
    + unfold ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.selected_application.
      rewrite Structural.lift_closed_zero,apply_spine_size;cbn[terms_weight fold_right length nodes].
      substitution_head ResourceSourceSubstitution.ResourceSourceSubstitution.selected.
      pose proof(quote_nat_field k s ltac:(lia));pose proof(quote_term_field n v s ltac:(lia)).
      pose proof(field_cap_substitution s);pose proof(natural_witness_size k).
      pose proof(binary_budget_mono k(S s)ltac:(lia)).
      pose proof(serialized_term_bound n v).
      assert(HG:encodingSize(BranchingCarrier.BranchingCarrier.generation4(encode_term v))<=generation_constant*(3*s)^2).
      { eapply Nat.le_trans;[apply generation_size|].
        replace(generation_constant*(3*s)^2)with((generation_constant*(3*s))*(3*s))by(cbn[Nat.pow];nia).
        apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l|];lia. }
      unfold substitution_frame;nia.
    + unfold ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.other_application.
      rewrite Structural.lift_closed_zero,apply_spine_size;cbn[terms_weight fold_right length nodes].
      substitution_head ResourceSourceSubstitution.ResourceSourceSubstitution.other.
      pose proof(fin_number_indexSize _ i);pose proof(lower_index_size k(fin_number i)).
      pose proof(quote_nat_field k s ltac:(lia));pose proof(quote_term_field n v s ltac:(lia)).
      pose proof(quote_nat_field(fin_number i)s ltac:(lia)).
      pose proof(quote_nat_field(lower_index k(fin_number i))s ltac:(lia)).
      pose proof(field_cap_substitution s).
      unfold ResourceSubstitutionNativeUnselectedRealization.ResourceSubstitutionNativeUnselectedRealization.inverse_index_witness.
      pose proof(index_witness_size k(lower_index k(fin_number i))(S s)ltac:(lia)ltac:(lia)).
      unfold substitution_frame;nia.
  - unfold ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.binder_application.
    rewrite Structural.lift_closed_zero,apply_spine_size;cbn[terms_weight fold_right length nodes].
    substitution_head(ResourceSourceSubstitution.ResourceSourceSubstitution.binder false).
    pose proof(encoding_shift n v);pose proof(nodes_rename v(S n)fsucc)as EN.
    change(nodes(shift v)=nodes v)in EN.
    assert(HVA:encodingSize v+nodes A*nodes v<=s)by nia.
    assert(HVB:encodingSize(shift v)+nodes B*nodes(shift v)<=s)by nia.
    pose proof(quote_nat_field k s ltac:(lia));pose proof(quote_nat_field(S k)s ltac:(lia)).
    pose proof(quote_term_field n v s ltac:(lia));pose proof(quote_term_field(S n)(shift v)s ltac:(nia)).
    pose proof(quote_term_field _ A s ltac:(lia));pose proof(quote_term_field _ B s ltac:(lia)).
    pose proof(quote_substituted_field _ A n k v s ltac:(lia)HVA).
    pose proof(quote_substituted_field _ B(S n)(S k)(shift v)s ltac:(lia)HVB).
    pose proof(field_cap_substitution s);pose proof(natural_successor_witness_size k).
    pose proof(binary_budget_mono k(S s)ltac:(lia)).
    pose proof(lift_witness_size n v 0 s ltac:(lia));pose proof(nodes_encoding n v).
    specialize(IHA n k v s ltac:(lia)HVA);specialize(IHB(S n)(S k)(shift v)s ltac:(lia)HVB).
    unfold substitution_frame in *;nia.
  - unfold ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.app_application.
    rewrite Structural.lift_closed_zero,apply_spine_size;cbn[terms_weight fold_right length nodes].
    substitution_head ResourceSourceSubstitution.ResourceSourceSubstitution.application.
    assert(HVA:encodingSize v+nodes A*nodes v<=s)by nia.
    assert(HVB:encodingSize v+nodes B*nodes v<=s)by nia.
    pose proof(quote_nat_field k s ltac:(lia));pose proof(quote_term_field n v s ltac:(lia)).
    pose proof(quote_term_field _ A s ltac:(lia));pose proof(quote_term_field _ B s ltac:(lia)).
    pose proof(quote_substituted_field _ A n k v s ltac:(lia)HVA).
    pose proof(quote_substituted_field _ B n k v s ltac:(lia)HVB);pose proof(field_cap_substitution s).
    specialize(IHA n k v s ltac:(lia)HVA);specialize(IHB n k v s ltac:(lia)HVB).
    unfold substitution_frame in *;nia.
Qed.

Lemma index_frame_mono s t : s<=t -> index_frame s<=index_frame t.
Proof. intro H;pose proof(binary_budget_mono(S s)(S t)ltac:(lia));unfold index_frame;nia. Qed.
Lemma lift_frame_mono s t : s<=t -> lift_frame s<=lift_frame t.
Proof.
  intro H;pose proof(binary_budget_mono(S s)(S t)ltac:(lia)).
  pose proof(index_frame_mono(S s)(S t)ltac:(lia));unfold lift_frame,field_cap;nia.
Qed.
Lemma substitution_frame_mono s t : s<=t -> substitution_frame s<=substitution_frame t.
Proof.
  intro H;pose proof(binary_budget_mono(S s)(S t)ltac:(lia)).
  pose proof(index_frame_mono(S s)(S t)ltac:(lia));pose proof(lift_frame_mono s t H).
  assert(HF:substitution_field_cap s<=substitution_field_cap t).
  { unfold substitution_field_cap;apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;lia. }
  assert(HG:generation_constant*(3*s)^2<=generation_constant*(3*t)^2).
  { apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;lia. }
  unfold substitution_frame;nia.
Qed.
Definition lift_budget s := s*lift_frame(2*s).
Definition substitution_budget s := s*substitution_frame(2*(S s)^2).
Lemma lift_budget_mono s t : s<=t -> lift_budget s<=lift_budget t.
Proof. intro H;pose proof(lift_frame_mono(2*s)(2*t)ltac:(lia));unfold lift_budget;nia. Qed.
Lemma substitution_budget_mono s t : s<=t -> substitution_budget s<=substitution_budget t.
Proof.
  intro H;assert(E:2*(S s)^2<=2*(S t)^2)by(cbn[Nat.pow];nia).
  pose proof(substitution_frame_mono _ _ E);unfold substitution_budget;nia.
Qed.
Corollary lift_witness_uniform n(M:Term nat n)k s :
  k<=s -> encodingSize M<=s -> encodingSize(lift_witness k M)<=lift_budget s.
Proof.
  intros HK HM;pose proof(lift_witness_size n M k(2*s)ltac:(lia));pose proof(nodes_encoding n M).
  unfold lift_budget;nia.
Qed.
Corollary substitution_witness_uniform m(M:Term nat m)n k(v:Term nat n)s :
  k<=s -> encodingSize M<=s -> encodingSize v<=s ->
  encodingSize(substitution_witness k v M)<=substitution_budget s.
Proof.
  intros HK HM HV;pose proof(nodes_encoding m M);pose proof(nodes_encoding n v).
  pose proof(substitution_witness_size m M n k v(2*(S s)^2)
    ltac:(cbn[Nat.pow];nia)ltac:(cbn[Nat.pow];nia)).
  unfold substitution_budget;nia.
Qed.

End PositiveNormalizationNativeOperationBounds.
Print Assumptions PositiveNormalizationNativeOperationBounds.index_witness_size.
Print Assumptions PositiveNormalizationNativeOperationBounds.shifted_code_size.
Print Assumptions PositiveNormalizationNativeOperationBounds.lift_witness_size.
Print Assumptions PositiveNormalizationNativeOperationBounds.substituted_code_size.
Print Assumptions PositiveNormalizationNativeOperationBounds.substitution_witness_size.
Print Assumptions PositiveNormalizationNativeOperationBounds.lift_witness_uniform.
Print Assumptions PositiveNormalizationNativeOperationBounds.substitution_witness_uniform.
