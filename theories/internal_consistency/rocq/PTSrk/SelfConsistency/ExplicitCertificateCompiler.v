(** A total structural compiler from full PTSe derivation data to the
    original six-rule checker. Classifier certificates travel with the
    compiled judgments, avoiding an unbounded typing-search oracle.
    A quantitative bound on this compiler is a separate obligation. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes ExplicitJudgments
  CertificateEqualityOperations CertificatePackets.

Module ExplicitCertificateCompiler.
Import NativeProofCodes.NativeProofCodes ExplicitJudgments.ExplicitJudgments
  CertificateEqualityOperations.CertificateEqualityOperations CertificatePackets.CertificatePackets.

Fixpoint compile_context {n G} (d : @wf n G) : ContextPacket G
with compile_typing {n G t A} (d : @typ n G t A) : (ContextPacket G * TypedPacket G t A)%type
with compile_equal {n G t u A} (d : @equal n G t u A) : (ContextPacket G * EqualityPacket G t u A)%type.
Proof.
  - destruct d as [|n G A a d].
    + exact empty_context.
    + destruct (compile_typing _ _ _ _ d) as [H P].
      exact (extend_context H (term_certificate P)).
  - destruct d as [n G i d|n G i d|n G A B a b d e|n G A B t a b d e h|
      n G A B f u d e|n G t A B a d e].
    + split; [exact (compile_context _ _ d)|].
      exact {| term_certificate := sort_certificate G i;
        classifier_rank := 0; classifier_certificate := sort_certificate G 0 |}.
    + pose (H := compile_context _ _ d); destruct (H i) as [a p].
      split; [exact H|]. exact {| term_certificate := variable_certificate G i;
        classifier_rank := a; classifier_certificate := p |}.
    + destruct (compile_typing _ _ _ _ d) as [H P], (compile_typing _ _ _ _ e) as [H' Q].
      split; [exact H|]. exact {| term_certificate := product_certificate (term_certificate P) (term_certificate Q);
        classifier_rank := 0; classifier_certificate := sort_certificate G (Nat.max (S a) b) |}.
    + destruct (compile_typing _ _ _ _ d) as [H P], (compile_typing _ _ _ _ e) as [H' Q],
        (compile_typing _ _ _ _ h) as [H'' R].
      split; [exact H|]. exact {| term_certificate := lambda_certificate (term_certificate P) (term_certificate R);
        classifier_rank := Nat.max (S a) b;
        classifier_certificate := product_certificate (term_certificate P) (term_certificate Q) |}.
    + destruct (compile_typing _ _ _ _ d) as [H P], (compile_typing _ _ _ _ e) as [H' Q].
      destruct (product_parts (classifier_certificate P)) as [a [b [pA pB]]].
      split; [exact H|]. exact {| term_certificate := application_certificate (term_certificate P) (term_certificate Q);
        classifier_rank := b; classifier_certificate := substitution_certificate pB (term_certificate Q) |}.
    + destruct (compile_typing _ _ _ _ d) as [H P], (compile_equal _ _ _ _ _ e) as [H' Q].
      split; [exact H|]. exact {| term_certificate := conversion_certificate (term_certificate P)
        (right_certificate Q) (compile_equality e) (compile_equality_witnessed _ _ _ _ _ e);
        classifier_rank := a; classifier_certificate := right_certificate Q |}.
  - destruct d as [n G t A d|n G t u A d|n G t u v A d e|
      n G A B t u a b d e h k|n G A A' B B' a b d e|
      n G A A' B t t' a b d e h|n G A B f f' u u' d e|
      n G t u A B a d e].
    + destruct (compile_typing _ _ _ _ d) as [H P]; split; [exact H|].
      exact {| left_certificate := term_certificate P; right_certificate := term_certificate P;
        equality_rank := classifier_rank P; equality_classifier := classifier_certificate P |}.
    + destruct (compile_equal _ _ _ _ _ d) as [H P]; split; [exact H|].
      exact {| left_certificate := right_certificate P; right_certificate := left_certificate P;
        equality_rank := equality_rank P; equality_classifier := equality_classifier P |}.
    + destruct (compile_equal _ _ _ _ _ d) as [H P], (compile_equal _ _ _ _ _ e) as [H' Q].
      split; [exact H|]. exact {| left_certificate := left_certificate P; right_certificate := right_certificate Q;
        equality_rank := equality_rank P; equality_classifier := equality_classifier P |}.
    + destruct (compile_typing _ _ _ _ d) as [H P], (compile_typing _ _ _ _ e) as [H' Q],
        (compile_typing _ _ _ _ h) as [H'' R], (compile_typing _ _ _ _ k) as [H''' S].
      split; [exact H|]. exact {| left_certificate := application_certificate
        (lambda_certificate (term_certificate P) (term_certificate R)) (term_certificate S);
        right_certificate := substitution_certificate (term_certificate R) (term_certificate S);
        equality_rank := b; equality_classifier := substitution_certificate (term_certificate Q) (term_certificate S) |}.
    + destruct (compile_equal _ _ _ _ _ d) as [H P], (compile_equal _ _ _ _ _ e) as [H' Q].
      split; [exact H|]. exact {| left_certificate := product_certificate (left_certificate P) (left_certificate Q);
        right_certificate := product_certificate (right_certificate P)
          (binder_certificate (left_certificate P) (compile_equality d)
            (compile_equality_witnessed _ _ _ _ _ d) (right_certificate Q));
        equality_rank := 0; equality_classifier := sort_certificate G (Nat.max (S a) b) |}.
    + destruct (compile_equal _ _ _ _ _ d) as [H P], (compile_equal _ _ _ _ _ e) as [H' Q],
        (compile_typing _ _ _ _ h) as [H'' R].
      pose (form := product_certificate (left_certificate P) (term_certificate R)).
      pose (body := binder_certificate (left_certificate P) (compile_equality d)
        (compile_equality_witnessed _ _ _ _ _ d) (right_certificate Q)).
      split; [exact H|]. refine {| left_certificate := lambda_certificate (left_certificate P) (left_certificate Q);
        right_certificate := conversion_certificate (lambda_certificate (right_certificate P) body) form
          (eq_product (Symmetry (compile_equality d)) (Refl B)) _;
        equality_rank := Nat.max (S a) b; equality_classifier := form |}.
      apply product_witnessed; [apply symmetry_witnessed, compile_equality_witnessed|]; repeat split; reflexivity.
    + destruct (compile_equal _ _ _ _ _ d) as [H P], (compile_equal _ _ _ _ _ e) as [H' Q].
      destruct (product_parts (equality_classifier P)) as [a [b [pA pB]]].
      pose (form := substitution_certificate pB (left_certificate Q)).
      split; [exact H|]. refine {| left_certificate := application_certificate (left_certificate P) (left_certificate Q);
        right_certificate := conversion_certificate (application_certificate (right_certificate P) (right_certificate Q))
          form (equal_substitution B (Symmetry (compile_equality e))) _;
        equality_rank := b; equality_classifier := form |}.
      apply equal_substitution_witnessed, symmetry_witnessed, compile_equality_witnessed.
    + destruct (compile_equal _ _ _ _ _ d) as [H P], (compile_equal _ _ _ _ _ e) as [H' Q].
      split; [exact H|]. exact {| left_certificate := conversion_certificate (left_certificate P) (right_certificate Q)
          (compile_equality e) (compile_equality_witnessed _ _ _ _ _ e);
        right_certificate := conversion_certificate (right_certificate P) (right_certificate Q)
          (compile_equality e) (compile_equality_witnessed _ _ _ _ _ e);
        equality_rank := a; equality_classifier := right_certificate Q |}.
Defined.

Definition compile {n G t A} (d : @typ n G t A) : Certificate n :=
  raw (term_certificate (snd (compile_typing d))).
Theorem compiled_checked n G t A (d : @typ n G t A) :
  check G (compile d) = true /\ matches (compile d) t A.
Proof. exact (raw_checked (term_certificate (snd (compile_typing d)))). Qed.
Theorem compiled_bottom t (d : typ ε t Bottom) : accepts_bottom (compile d) = true.
Proof.
  destruct (compiled_checked _ _ _ _ d) as [HC [ET EA]].
  unfold accepts_bottom; rewrite HC,EA; reflexivity.
Qed.

End ExplicitCertificateCompiler.
Print Assumptions ExplicitCertificateCompiler.compile_typing.
Print Assumptions ExplicitCertificateCompiler.compile_equal.
Print Assumptions ExplicitCertificateCompiler.compiled_checked.
Print Assumptions ExplicitCertificateCompiler.compiled_bottom.
