(** An accepted non-erasing certificate bounds the nodes of its actual
    annotated subject. Literal and scope caps then bound its unary encoding.
    These checker facts use no typing or normalization theorem. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Rank Bounds Literals.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationSubstitutionBounds.

Module PositiveNormalizationCertificateSubjectBounds.
Import RankEstimate
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds.

Lemma nodes_replace_inflation m (t : Term nat m) : forall n (sigma : Fin m -> Term nat n),
  nodes t <= nodes(replace sigma t).
Proof.
  induction t;intros n' sigma;cbn[replace nodes].
  - lia.
  - specialize(IHt1 _ sigma);specialize(IHt2 _ (transpose sigma));lia.
  - apply nodes_positive.
  - specialize(IHt1 _ sigma);specialize(IHt2 _ (transpose sigma));lia.
  - specialize(IHt1 _ sigma);specialize(IHt2 _ sigma);lia.
Qed.

Corollary nodes_subst_inflation n (b:Term nat(S n))(u:Term nat n) :
  nodes b<=nodes(subst b u).
Proof. apply nodes_replace_inflation. Qed.

Theorem accepted_subject_nodes :
  (forall d n (t:Term nat n), checkN t d=true -> nodes t<=normal_size d) /\
  (forall d n (t:Term nat n), checkA t d=true -> nodes t<=atomic_size d) /\
  (forall d n (t v:Term nat n), checkW t d=true -> witness_target t d=Some v ->
    nodes t<=step_size d+nodes v).
Proof.
  apply certificates_induction.
  - intros a IH n t H;specialize(IH _ _ H).
    change(nodes t<=2+atomic_size a);lia.
  - intros da IHA db IHB n t H;destruct t;try discriminate.
    apply andb_true_iff in H as[HA HB].
    specialize(IHA _ _ HA);specialize(IHB _ _ HB).
    change(1+nodes t1+nodes t2<=3+normal_size da+normal_size db);lia.
  - intros w IHW q IHQ n t H;cbn[checkN]in H.
    destruct(witness_target t w)as[v|]eqn:E;try discriminate.
    apply andb_true_iff in H as[HW HQ].
    specialize(IHW _ _ _ HW E);specialize(IHQ _ _ HQ).
    change(nodes t<=3+step_size w+normal_size q);lia.
  - intros n t H;destruct t;try discriminate;reflexivity.
  - intros n t H;destruct t;try discriminate;reflexivity.
  - intros da IHA db IHB n t H;destruct t;try discriminate.
    apply andb_true_iff in H as[HA HB].
    specialize(IHA _ _ HA);specialize(IHB _ _ HB).
    change(1+nodes t1+nodes t2<=3+normal_size da+normal_size db);lia.
  - intros df IHF dx IHX n t H;destruct t;try discriminate.
    apply andb_true_iff in H as[HF HX].
    specialize(IHF _ _ HF);specialize(IHX _ _ HX).
    change(1+nodes t1+nodes t2<=3+atomic_size df+normal_size dx);lia.
  - intros da IHA du IHU n t v H E;destruct t;try discriminate;
      destruct t1;try discriminate.
    apply andb_true_iff in H as[HA HU].
    cbn[witness_target]in E;inversion E;subst v.
    specialize(IHA _ _ HA);specialize(IHU _ _ HU).
    pose proof(nodes_subst_inflation _ t1_2 t2).
    change(2+nodes t1_1+nodes t1_2+nodes t2<=
      3+normal_size da+normal_size du+nodes(subst t1_2 t2));lia.
  - intros w IH n t v H E;destruct t;try discriminate.
    cbn[witness_target]in E.
    destruct(witness_target t1 w)as[g|]eqn:EG;try discriminate.
    inversion E;subst v;specialize(IH _ _ _ H EG).
    change(1+nodes t1+nodes t2<=2+step_size w+(1+nodes g+nodes t2));lia.
Qed.

Local Lemma index_scope n (i:Fin n) : indexSize i<=n.
Proof. induction i;cbn[indexSize];lia. Qed.

Theorem encoding_nodes_bound n (t:Term nat n) L :
  maxRankLiteral t<=L -> encodingSize t<=(L+n+nodes t+1)*nodes t.
Proof.
  induction t;intro H;cbn[encodingSize nodes maxRankLiteral]in *.
  - nia.
  - specialize(IHt1 ltac:(lia));specialize(IHt2 ltac:(lia));nia.
  - pose proof(index_scope _ f);nia.
  - specialize(IHt1 ltac:(lia));specialize(IHt2 ltac:(lia));nia.
  - specialize(IHt1 ltac:(lia));specialize(IHt2 ltac:(lia));nia.
Qed.

Corollary accepted_normal_encoding d n (t:Term nat n) L :
  checkN t d=true -> maxRankLiteral t<=L ->
  encodingSize t<=(L+n+normal_size d+1)*normal_size d.
Proof.
  intros H HL;pose proof(proj1 accepted_subject_nodes d n t H).
  pose proof(encoding_nodes_bound n t L HL);nia.
Qed.

Corollary accepted_atomic_encoding d n (t:Term nat n) L :
  checkA t d=true -> maxRankLiteral t<=L ->
  encodingSize t<=(L+n+atomic_size d+1)*atomic_size d.
Proof.
  intros H HL;pose proof(proj1(proj2 accepted_subject_nodes)d n t H).
  pose proof(encoding_nodes_bound n t L HL);nia.
Qed.

Lemma push_literal m n (u:Term nat n) : forall i:Fin(S m+n),
  maxRankLiteral(@push nat m n u i)<=maxRankLiteral u.
Proof.
  induction m;intro i;dependent elimination i as[fzero|fsucc j].
  - change(maxRankLiteral u<=maxRankLiteral u);lia.
  - change(0<=maxRankLiteral u);lia.
  - change(0<=maxRankLiteral u);lia.
  - change(maxRankLiteral(shift(@push nat m n u j))<=maxRankLiteral u).
    unfold shift;rewrite literal_rename;apply IHm.
Qed.

Theorem subst_at_literal m n (t:Term nat(S m+n))(u:Term nat n) :
  maxRankLiteral(t ◁ᵢ u)<=Nat.max(maxRankLiteral t)(maxRankLiteral u).
Proof.
  apply literal_replace;[apply Nat.le_max_l|].
  intro i;pose proof(push_literal m n u i);lia.
Qed.

Theorem witness_target_literal w : forall n (t v:Term nat n),
  witness_target t w=Some v -> maxRankLiteral v<=maxRankLiteral t.
Proof.
  induction w as[da du|w IH];intros n t v H;destruct t;try discriminate.
  - destruct t1;try discriminate;inversion H;subst v.
    pose proof(literal_subst t1_2 t2);cbn[maxRankLiteral];lia.
  - cbn[witness_target]in H.
    destruct(witness_target t1 w)as[g|]eqn:E;try discriminate.
    inversion H;subst v;specialize(IH _ _ _ E);cbn[maxRankLiteral];lia.
Qed.

End PositiveNormalizationCertificateSubjectBounds.
Print Assumptions PositiveNormalizationCertificateSubjectBounds.accepted_subject_nodes.
Print Assumptions PositiveNormalizationCertificateSubjectBounds.accepted_normal_encoding.
Print Assumptions PositiveNormalizationCertificateSubjectBounds.accepted_atomic_encoding.
Print Assumptions PositiveNormalizationCertificateSubjectBounds.subst_at_literal.
Print Assumptions PositiveNormalizationCertificateSubjectBounds.witness_target_literal.
