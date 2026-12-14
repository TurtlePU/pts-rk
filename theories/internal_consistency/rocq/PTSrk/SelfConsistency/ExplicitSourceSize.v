(** A rank-value-independent measure of the full source. Every written
    context, annotation and conclusion is charged; numeric literals have
    unit cost here and their binary cost is accounted for by quotation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import ExplicitJudgments ExplicitRuleCodes
  ExplicitProofChecker StructuralCodes ContextLookupCodes CertificateMass.
Import ListNotations.

Module ExplicitSourceSize.
Import ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitProofChecker.ExplicitProofChecker ContextLookupCodes.ContextLookupCodes
  CertificateMass.CertificateMass.

Definition judgment_mass j :=
  match j with
  | ContextJudgment G => S (context_mass G)
  | TypingJudgment G t A => 1 + context_mass G + nodes t + nodes A
  | EqualityJudgment G t u A => 1 + context_mass G + nodes t + nodes u + nodes A
  end.
Definition instance_mass r :=
  match r with
  | REmpty => 1
  | RExtend G A _ => 1 + context_mass G + nodes A
  | RSort G _ | RVariable G _ => 1 + context_mass G
  | RProduct G A B _ _ => 1 + context_mass G + nodes A + nodes B
  | RLambda G A B t _ _ => 1 + context_mass G + nodes A + nodes B + nodes t
  | RApplication G A B f u => 1 + context_mass G + nodes A + nodes B + nodes f + nodes u
  | RConversion G t A B _ => 1 + context_mass G + nodes t + nodes A + nodes B
  | RReflexivity G t A => 1 + context_mass G + nodes t + nodes A
  | RSymmetry G t u A => 1 + context_mass G + nodes t + nodes u + nodes A
  | RTransitivity G t u v A => 1 + context_mass G + nodes t + nodes u + nodes v + nodes A
  | RBeta G A B t u _ _ => 1 + context_mass G + nodes A + nodes B + nodes t + nodes u
  | RProductEquality G A A' B B' _ _ => 1 + context_mass G + nodes A + nodes A' + nodes B + nodes B'
  | RLambdaEquality G A A' B t t' _ _ => 1 + context_mass G + nodes A + nodes A' + nodes B + nodes t + nodes t'
  | RApplicationEquality G A B f f' u u' => 1 + context_mass G + nodes A + nodes B + nodes f + nodes f' + nodes u + nodes u'
  | REqualityConversion G t u A B _ => 1 + context_mass G + nodes t + nodes u + nodes A + nodes B
  end.
Definition local_mass r := 1 + judgment_mass (conclusion r) + instance_mass r.

Fixpoint context_size {n G} (d : @wf n G) : nat :=
  match d with
  | wf_empty => local_mass REmpty
  | wf_extend G A a p => local_mass (RExtend G A a) + typing_size p
  end
with typing_size {n G t A} (d : @typ n G t A) : nat :=
  match d with
  | typ_sort G i p => local_mass (RSort G i) + context_size p
  | typ_variable G i p => local_mass (RVariable G i) + context_size p
  | typ_product G A B a b p q => local_mass (RProduct G A B a b) + typing_size p + typing_size q
  | typ_lambda G A B t a b p q s => local_mass (RLambda G A B t a b) + typing_size p + typing_size q + typing_size s
  | typ_application G A B f u p q => local_mass (RApplication G A B f u) + typing_size p + typing_size q
  | typ_conversion G t A B a p q => local_mass (RConversion G t A B a) + typing_size p + equality_size q
  end
with equality_size {n G t u A} (d : @equal n G t u A) : nat :=
  match d with
  | equal_reflexive G t A p => local_mass (RReflexivity G t A) + typing_size p
  | equal_symmetric G t u A p => local_mass (RSymmetry G t u A) + equality_size p
  | equal_transitive G t u v A p q => local_mass (RTransitivity G t u v A) + equality_size p + equality_size q
  | equal_beta G A B t u a b p q s v => local_mass (RBeta G A B t u a b) + typing_size p + typing_size q + typing_size s + typing_size v
  | equal_product G A A' B B' a b p q => local_mass (RProductEquality G A A' B B' a b) + equality_size p + equality_size q
  | equal_lambda G A A' B t t' a b p q s => local_mass (RLambdaEquality G A A' B t t' a b) + equality_size p + equality_size q + typing_size s
  | equal_application G A B f f' u u' p q => local_mass (RApplicationEquality G A B f f' u u') + equality_size p + equality_size q
  | equal_conversion G t u A B a p q => local_mass (REqualityConversion G t u A B a) + equality_size p + equality_size q
  end.

Lemma term_nodes_encoded n (t : Term nat n) : nodes t <= code_size (encode_term t).
Proof. induction t; cbn [nodes encode_term code_size]; lia. Qed.
Lemma context_mass_encoded n (G : Ctx nat n) : context_mass G <= code_size (encode_ctx G).
Proof.
  induction G; cbn [context_mass encode_ctx empty_code extend_code code_size]; [lia|].
  pose proof (term_nodes_encoded _ t); lia.
Qed.
Ltac term_code_bounds :=
  repeat match goal with |- context [nodes ?t] =>
    let k := fresh "k" in let E := fresh "E" in
    remember (nodes t) as k eqn:E;
    let H := fresh "H" in pose proof (term_nodes_encoded _ t) as H; rewrite <- E in H
  end.
Lemma judgment_mass_encoded j : judgment_mass j <= code_size (encode_judgment j).
Proof.
  destruct j; cbn [judgment_mass encode_judgment code_size];
    pose proof (context_mass_encoded _ c); term_code_bounds; lia.
Qed.
Lemma instance_mass_encoded r : instance_mass r <= code_size (encode_instance r).
Proof.
  destruct r; cbn [instance_mass encode_instance fields encode_list code_size];
    try match goal with G : Ctx nat _ |- _ => pose proof (context_mass_encoded _ G) end;
    term_code_bounds; lia.
Qed.

Theorem quoted_size :
  (forall n G (d : @wf n G), context_size d <= code_size (quote_context d)) /\
  (forall n G t A (d : @typ n G t A), typing_size d <= code_size (quote_typing d)) /\
  (forall n G t u A (d : @equal n G t u A), equality_size d <= code_size (quote_equality d)).
Proof.
  apply certificate_induction; intros;
    cbn [context_size typing_size equality_size quote_context quote_typing quote_equality];
    match goal with |- context [local_mass ?r] =>
      pose proof (judgment_mass_encoded (conclusion r)); pose proof (instance_mass_encoded r) end;
    unfold local_mass, node; cbn [encode_list code_size]; lia.
Qed.

Lemma typing_size_positive n G t A (d : @typ n G t A) : 1 <= typing_size d.
Proof. destruct d; cbn [typing_size]; unfold local_mass; lia. Qed.
Lemma equality_size_positive n G t u A (d : @equal n G t u A) : 1 <= equality_size d.
Proof. destruct d; cbn [equality_size]; unfold local_mass; lia. Qed.
Lemma context_size_positive n G (d : @wf n G) : 1 <= context_size d.
Proof. destruct d; cbn [context_size]; unfold local_mass; lia. Qed.

End ExplicitSourceSize.
Print Assumptions ExplicitSourceSize.quoted_size.
