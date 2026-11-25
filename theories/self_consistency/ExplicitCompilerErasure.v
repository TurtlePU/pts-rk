(** The costed compiler returns the literal existing certificates. Context
    closures agree pointwise; no function-extensionality axiom is needed. *)
From Stdlib Require Import Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes ExplicitJudgments
  ExplicitCertificateCompiler CertificatePackets CertificateRenaming
  CertificateEqualityOperations CertificateTraversalCost CertificateCongruenceCost
  CertificateEqualityCost CertificateLookupCost CertificatePacketCost
  CertificateProductCost ExplicitCompilerExecution.

Module ExplicitCompilerErasure.
Import NativeProofCodes.NativeProofCodes ExplicitJudgments.ExplicitJudgments
  ExplicitCertificateCompiler.ExplicitCertificateCompiler CertificatePackets.CertificatePackets
  CertificateRenaming.CertificateRenaming CertificateEqualityOperations.CertificateEqualityOperations
  CertificateTraversalCost.CertificateTraversalCost CertificateEqualityCost.CertificateEqualityCost
  CertificateLookupCost.CertificateLookupCost CertificatePacketCost.CertificatePacketCost
  CertificateProductCost.CertificateProductCost ExplicitCompilerExecution.ExplicitCompilerExecution.

Definition typing_view {n G t A}(P:@TypedPacket n G t A) :=
  {|data_term:=raw(term_certificate P);data_rank:=classifier_rank P;
    data_classifier:=raw(classifier_certificate P)|}.
Definition equality_view {n G t u A}(P:@EqualityPacket n G t u A) :=
  {|data_left:=raw(left_certificate P);data_right:=raw(right_certificate P);
    data_equality_rank:=equality_rank P;data_equality_classifier:=raw(equality_classifier P)|}.
Definition context_erases {n G}(D:ContextData n)(H:@ContextPacket n G) :=
  forall i,fst(D i)=(projT1(H i),raw(projT2(H i))).
Definition typing_erases {n G t A}(D:ContextData n*TypingData n)(H:@ContextPacket n G*TypedPacket G t A) :=
  context_erases(fst D)(fst H) /\ snd D=typing_view(snd H).
Definition equality_erases {n G t u A}(D:ContextData n*EqualityData n)(H:@ContextPacket n G*EqualityPacket G t u A) :=
  context_erases(fst D)(fst H) /\ snd D=equality_view(snd H).

Lemma evidence_value n G t u A(d:@equal n G t u A) : fst(evidence_run d)=compile_equality d.
Proof.
  induction d;cbn [evidence_run compile_equality build1 build2 compose_run fst snd];
    rewrite ?CertificateCongruenceCost.product_value,?CertificateCongruenceCost.lambda_value,
      ?CertificateCongruenceCost.application_value;congruence.
Qed.

Lemma extension_value n G A a D (H:@ContextPacket n G)(p:CertificateFor G A(𝓤 a)) :
  context_erases D H -> context_erases(extend_data D a(raw p))(extend_context H p).
Proof.
  intros HH i;dependent elimination i as[fzero|fsucc j].
  - change ((a,fst(rename_certificate_run(raw p)(fun k=>(fsucc k,1))))=
      (a,rename_certificate(raw p)fsucc)).
    rewrite (rename_certificate_value _(raw p)_(fun k=>(fsucc k,1))fsucc(fun _=>eq_refl));reflexivity.
  - specialize(HH j);cbn;destruct(H j)as[b q].
    change ((fst(fst(D j)),fst(rename_certificate_run(snd(fst(D j)))(fun k=>(fsucc k,1))))=
      (b,rename_certificate(raw q)fsucc)).
    cbn [projT1 projT2] in HH;rewrite HH;cbn [fst snd].
    rewrite (rename_certificate_value _(raw q)_(fun k=>(fsucc k,1))fsucc(fun _=>eq_refl));reflexivity.
Qed.

Ltac unpack_execution :=
  repeat match goal with
  | IH : typing_erases(fst(typing_run ?d))(compile_typing ?d) |- _ =>
    let C:=fresh "C" in let P:=fresh "P" in let D:=fresh "D" in let Q:=fresh "Q" in let cost:=fresh "cost" in
    destruct(compile_typing d)as[C P];destruct(typing_run d)as[[D Q]cost];
    cbn [typing_erases fst snd] in IH;let E:=fresh "E" in destruct IH as[? E];cbn [fst snd] in E;subst Q
  | IH : equality_erases(fst(equality_run ?d))(compile_equal ?d) |- _ =>
    let C:=fresh "C" in let P:=fresh "P" in let D:=fresh "D" in let Q:=fresh "Q" in let cost:=fresh "cost" in
    destruct(compile_equal d)as[C P];destruct(equality_run d)as[[D Q]cost];
    cbn [equality_erases fst snd] in IH;let E:=fresh "E" in destruct IH as[? E];cbn [fst snd] in E;subst Q
  | IH : context_erases(fst(context_run ?d))(compile_context ?d) |- _ =>
    let D:=fresh "D" in let cost:=fresh "cost" in destruct(context_run d)as[D cost]
  end.

Theorem compiler_erasure :
  (forall n G(d:@wf n G),context_erases(fst(context_run d))(compile_context d)) /\
  (forall n G t A(d:@typ n G t A),typing_erases(fst(typing_run d))(compile_typing d)) /\
  (forall n G t u A(d:@equal n G t u A),equality_erases(fst(equality_run d))(compile_equal d)).
Proof.
  apply certificate_induction;intros.
  all: cbn [context_run typing_run equality_run compile_context compile_typing compile_equal].
  all: unpack_execution.
  all: cbn [fst snd] in *.
  all: try solve[intro i;inversion i].
  all: try solve[apply extension_value;assumption].
  all: cbn [typing_view equality_view data_term data_rank data_classifier
    data_left data_right data_equality_rank data_equality_classifier fst snd].
  all: try match goal with H:context_erases ?D (compile_context ?w)
    |- context[compile_context ?w ?i]=>
      pose proof(H i)as HE;destruct(compile_context w i)as[a0 p];
      cbn [projT1 projT2] in HE;rewrite HE end.
  all: try match goal with |- context[product_parts ?p]=>
    pose proof(product_parts_value _ _ _ _ _ p)as HE;
    destruct(product_run(raw p))as[parts pc];cbn [fst] in HE;rewrite HE;
    destruct(product_parts p)as[a0[b0[pA pB]]]
  end.
  all: cbn [typing_erases equality_erases fst snd];split;try assumption.
  all: cbn [typing_view equality_view product_view data_term data_rank data_classifier
    data_left data_right data_equality_rank data_equality_classifier
    term_certificate classifier_rank classifier_certificate left_certificate right_certificate
    equality_rank equality_classifier fst snd projT1 projT2].
  all: rewrite ?variable_value,?evidence_value,?substitution_value,?binder_value,
    ?CertificateCongruenceCost.product_value,?equal_substitution_value,?substCosted_correct.
  all: try reflexivity.
Qed.

End ExplicitCompilerErasure.
Print Assumptions ExplicitCompilerErasure.compiler_erasure.
