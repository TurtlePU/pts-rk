(** A single extra rank suffices for every packet produced by compilation.
    The cap depends on source literals, never on the number of copies. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Rank Literals.
From PTSrk.SelfConsistency Require Import NativeProofCodes ExplicitJudgments ExplicitRuleCodes
  ExplicitSourceRanks ExplicitCertificateCompiler CertificatePackets CertificateRenaming
  CertificateEqualityOperations CertificateRankBounds CertificatePacketRanks.
Import ListNotations.

Module ExplicitCompilerRanks.
Import RankEstimate NativeProofCodes.NativeProofCodes ExplicitJudgments.ExplicitJudgments
  ExplicitRuleCodes.ExplicitRuleCodes ExplicitSourceRanks.ExplicitSourceRanks
  ExplicitCertificateCompiler.ExplicitCertificateCompiler CertificatePackets.CertificatePackets
  CertificateRenaming.CertificateRenaming CertificateEqualityOperations.CertificateEqualityOperations
  CertificateRankBounds.CertificateRankBounds CertificatePacketRanks.CertificatePacketRanks.

Definition context_ranks {n G} (H : @ContextPacket n G) R :=
  forall i, projT1 (H i) <= R /\ certificate_rank (raw (projT2 (H i))) <= R.
Definition typing_ranks {n G t A} (P : @TypedPacket n G t A) R :=
  certificate_rank (raw (term_certificate P)) <= R /\ classifier_rank P <= R /\
  certificate_rank (raw (classifier_certificate P)) <= R.
Definition equality_ranks {n G t u A} (P : @EqualityPacket n G t u A) R :=
  certificate_rank (raw (left_certificate P)) <= R /\ certificate_rank (raw (right_certificate P)) <= R /\
  CertificatePackets.equality_rank P <= R /\ certificate_rank (raw (equality_classifier P)) <= R.
Definition typing_result_ranks {n G t A} (P : (@ContextPacket n G * TypedPacket G t A)%type) R :=
  context_ranks (fst P) R /\ typing_ranks (snd P) R.
Definition equality_result_ranks {n G t u A} (P : (@ContextPacket n G * EqualityPacket G t u A)%type) R :=
  context_ranks (fst P) R /\ equality_ranks (snd P) R.

Lemma extension_ranks n G A a (H : @ContextPacket n G) (p : CertificateFor G A (𝓤 a)) R :
  context_ranks H R -> a <= R -> certificate_rank (raw p) <= R -> context_ranks (extend_context H p) R.
Proof.
  intros HH Ha HP i; dependent elimination i as [fzero|fsucc j].
  - change (a <= R /\ certificate_rank (rename_certificate (raw p) fsucc) <= R).
    rewrite certificate_rename_rank;auto.
  - specialize (HH j);cbn; destruct (H j) as [b q].
    change (b <= R /\ certificate_rank (rename_certificate (raw q) fsucc) <= R).
    rewrite certificate_rename_rank;exact HH.
Qed.

Ltac unpack_ranks :=
  repeat match goal with
  | IH : typing_result_ranks (compile_typing ?d) _ |- _ =>
    let C := fresh "C" in let P := fresh "P" in
    destruct (compile_typing d) as [C P];
    cbn [typing_result_ranks typing_ranks fst snd] in IH;
    destruct IH as [? [? [? ?]]]
  | IH : equality_result_ranks (compile_equal ?d) _ /\ _ |- _ => destruct IH as [? ?]
  | IH : equality_result_ranks (compile_equal ?d) _ |- _ =>
    let C := fresh "C" in let P := fresh "P" in
    destruct (compile_equal d) as [C P];
    cbn [equality_result_ranks equality_ranks fst snd] in IH;
    destruct IH as [? [? [? [? ?]]]]
  end.

Theorem compiler_ranks :
  (forall n G (d : @wf n G) R, context_literals d <= R ->
    context_ranks (compile_context d) (S R)) /\
  (forall n G t A (d : @typ n G t A) R, typing_literals d <= R ->
    typing_result_ranks (compile_typing d) (S R)) /\
  (forall n G t u A (d : @equal n G t u A) R, equality_literals d <= R ->
    equality_result_ranks (compile_equal d) (S R) /\ equality_rank (compile_equality d) <= S R).
Proof.
  apply certificate_induction;intros.
  all: repeat match goal with IH : forall R, _ -> _ |- _ =>
    specialize (IH R ltac:(cbn [context_literals typing_literals equality_literals maximum fold_right] in *;lia))
  end.
  all: cbn [compile_context compile_typing compile_equal];unpack_ranks.
  all: cbn [context_literals typing_literals equality_literals instance_literals maximum fold_right fst snd] in *.
  all: try solve [unfold context_ranks;intro i;inversion i].
  all: try solve [apply extension_ranks;try assumption;lia].
  all: try match goal with H : context_ranks (compile_context ?w) _
      |- context [compile_context ?w ?i] =>
    pose proof (H i) as Hlookup; destruct (compile_context w i) as [a0 p]
  end.
  all: try match goal with |- context [product_parts ?p] =>
    assert (HP : parts_rank (product_parts p) <= S R) by
      (eapply Nat.le_trans; [apply product_parts_rank|eassumption]);
    destruct (product_parts p) as [a0 [b0 [pA pB]]]
  end.
  all: cbn [typing_result_ranks equality_result_ranks typing_ranks equality_ranks
    fst snd term_certificate classifier_certificate classifier_rank left_certificate right_certificate
    CertificatePackets.equality_rank equality_classifier].
  all: repeat split;try assumption.
  all: cbn [fst snd term_certificate classifier_certificate classifier_rank left_certificate right_certificate
    CertificatePackets.equality_rank equality_classifier sort_certificate variable_certificate product_certificate
    lambda_certificate application_certificate conversion_certificate raw certificate_rank maximum fold_right
    compile_equality step_rank maxRankLiteral].
  all: cbn [parts_rank maximum fold_right fst snd projT1 projT2] in *.
  all: repeat match goal with H : Nat.max _ _ <= _ |- _ =>
    apply Nat.max_lub_iff in H as [? ?]
  end.
  all: try solve [match goal with H : context_ranks ?C _ |- context [?C ?i] =>
    exact (proj1 (H i)) || exact (proj2 (H i)) end].
  all: repeat apply Nat.max_lub; try lia;try assumption.
  all: try solve [eapply Nat.le_trans; [apply lookup_rank|lia]].
  all: try solve [eapply Nat.le_trans; [apply literal_subst|lia]].
  all: try solve [apply substitution_packet_rank; try lia;assumption].
  all: try solve [apply binder_packet_rank;try lia;assumption].
  all: try solve [first [apply product_equality_rank|apply lambda_equality_rank|
      apply application_equality_rank|apply substitution_equality_rank];cbn [equality_rank maxRankLiteral];lia].
  all: fold (@equality_rank n) in *.
  all: fold (@maxRankLiteral n) (@maxRankLiteral (S n)) in *.
  all: try solve [cbn [equality_rank];lia].
  all: try apply lift_equality_rank.
  all: intros;cbn [equality_rank step_rank maxRankLiteral equality_source equality_target].
  all: repeat match goal with
  | |- context [equality_source (compile_equality ?e)] =>
    rewrite (proj1 (proj2 (compile_equality_witnessed _ _ _ _ _ e)))
  | |- context [equality_target (compile_equality ?e)] =>
    rewrite (proj2 (proj2 (compile_equality_witnessed _ _ _ _ _ e)))
  end.
  all: fold (@maxRankLiteral n) (@maxRankLiteral (S n)) in *;lia.
Qed.

Theorem compiled_rank_bound n G t A (d : @typ n G t A) R :
  typing_literals d <= R -> certificate_rank (compile d) <= S R.
Proof. intro H;exact (proj1 (proj2 (proj1 (proj2 compiler_ranks) _ _ _ _ d R H))). Qed.

End ExplicitCompilerRanks.
Print Assumptions ExplicitCompilerRanks.compiler_ranks.
Print Assumptions ExplicitCompilerRanks.compiled_rank_bound.
