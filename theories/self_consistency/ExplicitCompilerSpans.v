(** Source initialization for retained spans. The support budget is quadratic
    in the original explicit derivation size, regardless of compiler copying. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes ExplicitJudgments
  ExplicitRuleCodes ExplicitSourceSize ExplicitCertificateCompiler ExplicitConversionBounds
  CertificateRenaming CertificatePackets CertificateEqualityOperations
  CertificateConversionBounds CertificateParallelSpans CertificateSpanBudget CertificateSpanPackets.

Module ExplicitCompilerSpans.
Import NativeProofCodes.NativeProofCodes ExplicitJudgments.ExplicitJudgments
  ExplicitRuleCodes.ExplicitRuleCodes ExplicitSourceSize.ExplicitSourceSize
  ExplicitCertificateCompiler.ExplicitCertificateCompiler ExplicitConversionBounds.ExplicitConversionBounds
  CertificateRenaming.CertificateRenaming CertificatePackets.CertificatePackets
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificateConversionBounds.CertificateConversionBounds CertificateParallelSpans.CertificateParallelSpans
  CertificateSpanBudget.CertificateSpanBudget CertificateSpanPackets.CertificateSpanPackets.

Definition context_supported {n G} (H : @ContextPacket n G) R :=
  forall i, budget (projT2 (H i)) R.
Definition typing_supported {n G t A}
  (P : (@ContextPacket n G * TypedPacket G t A)%type) R :=
  context_supported (fst P) R /\ budget (term_certificate (snd P)) R /\
  budget (classifier_certificate (snd P)) R.
Definition equality_supported {n G t u A}
  (P : (@ContextPacket n G * EqualityPacket G t u A)%type) R :=
  context_supported (fst P) R /\ budget (left_certificate (snd P)) R /\
  budget (right_certificate (snd P)) R /\ budget (equality_classifier (snd P)) R.

Lemma context_mono n G (H : @ContextPacket n G) R S :
  context_supported H R -> R <= S -> context_supported H S.
Proof. intros HH HR i; eapply budget_mono; [apply HH | exact HR]. Qed.

Lemma extension_supported n G A a (H : @ContextPacket n G)
  (P : CertificateFor G A (𝓤 a)) R :
  context_supported H R -> budget P R -> context_supported (extend_context H P) R.
Proof.
  intros HH HP i; dependent elimination i as [fzero | fsucc j].
  - change (budget (weaken_packet P A) R); apply weaken_budget; exact HP.
  - specialize (HH j); cbn; destruct (H j) as [b Q].
    change (budget (weaken_packet Q A) R); apply weaken_budget; exact HH.
Qed.

Lemma compiled_span n G t u A (d : @equal n G t u A) N :
  equality_size d <= N -> span N t u.
Proof.
  intro H; eapply span_pad;
    [exact (witnessed_span n (compile_equality d) t u (compile_equality_witnessed _ _ _ _ _ d)) |].
  pose proof (compilation_rounds _ _ _ _ _ d); lia.
Qed.

Ltac source_arithmetic :=
  cbn [context_size typing_size equality_size] in *; unfold local_mass in *; nia.
Ltac source_span N :=
  first [solve [match goal with d : @equal _ _ _ _ _ |- _ =>
    apply (compiled_span _ _ _ _ _ d N); source_arithmetic end]
  | solve [apply span_symmetric; match goal with d : @equal _ _ _ _ _ |- _ =>
    apply (compiled_span _ _ _ _ _ d N); source_arithmetic end]
  | solve [replace N with (Nat.max N 0) at 1 by lia;
      apply product_span; [apply span_symmetric;
        match goal with d : @equal _ _ _ _ _ |- _ =>
          apply (compiled_span _ _ _ _ _ d N); source_arithmetic end
        | apply span_reflexive]]
  | solve [apply fixed_body_span, span_symmetric;
      match goal with d : @equal _ _ _ _ _ |- _ =>
        apply (compiled_span _ _ _ _ _ d N); source_arithmetic end]].

Ltac derive_budget N :=
  first [eassumption | apply sort_budget | apply variable_budget |
    apply product_budget; derive_budget N |
    apply lambda_budget; derive_budget N |
    apply application_budget; derive_budget N |
    apply substitution_budget; derive_budget N |
    apply conversion_budget with (k := N); [derive_budget N | derive_budget N | source_span N] |
    apply binder_budget with (k := N); [derive_budget N | derive_budget N | source_span N]].

Ltac unpack_supported :=
  repeat match goal with
  | IH : typing_supported (compile_typing ?d) _ |- _ =>
    let C := fresh "C" in let P := fresh "P" in
    destruct (compile_typing d) as [C P]; cbn [typing_supported fst snd] in IH;
    destruct IH as [? [? ?]]
  | IH : equality_supported (compile_equal ?d) _ |- _ =>
    let C := fresh "C" in let P := fresh "P" in
    destruct (compile_equal d) as [C P]; cbn [equality_supported fst snd] in IH;
    destruct IH as [? [? [? ?]]]
  end.

Theorem compiler_supported :
  (forall n G (d : @wf n G) N, context_size d <= N ->
    context_supported (compile_context d) (2*N*context_size d)) /\
  (forall n G t A (d : @typ n G t A) N, typing_size d <= N ->
    typing_supported (compile_typing d) (2*N*typing_size d)) /\
  (forall n G t u A (d : @equal n G t u A) N, equality_size d <= N ->
    equality_supported (compile_equal d) (2*N*equality_size d)).
Proof.
  apply certificate_induction; intros.
  all: repeat match goal with IH : forall N : nat, _ <= N -> _ |- _ =>
    specialize (IH N ltac:(source_arithmetic)) end.
  all: cbn [compile_context compile_typing compile_equal]; unpack_supported.
  all: cbv beta iota zeta delta [fst snd] in *.
  all: try match goal with H : context_supported (compile_context ?w) _
      |- context [compile_context ?w ?i] =>
    pose proof (H i) as Hlookup; destruct (compile_context w i) as [a0 p]
  end.
  all: try solve [unfold context_supported; intro i; inversion i].
  all: try solve [eapply context_mono;
    [eapply extension_supported; eassumption | source_arithmetic]].
  all: try match goal with |- context [product_parts ?p] =>
    match goal with HP : budget p ?R |- _ =>
      pose proof (product_parts_budget _ _ _ _ _ p R HP) as Hparts;
      destruct (product_parts p) as [a0 [b0 [pA pB]]]; cbn [projT2 snd] in Hparts
    end
  end.
  all: cbn [typing_supported equality_supported fst snd term_certificate classifier_certificate
    left_certificate right_certificate equality_classifier].
  all: repeat split.
  all: try solve [eapply context_mono; [eassumption | source_arithmetic]].
  all: eapply budget_mono; [derive_budget N | source_arithmetic].
Qed.

Corollary compiled_supported n G t A (d : @typ n G t A) :
  supported (compile d) (2*typing_size d*typing_size d).
Proof.
  exact (proj1 (proj2 (proj1 (proj2 compiler_supported) _ _ _ _ d (typing_size d) (Nat.le_refl _)))).
Qed.

End ExplicitCompilerSpans.
Print Assumptions ExplicitCompilerSpans.compiler_supported.
Print Assumptions ExplicitCompilerSpans.compiled_supported.
