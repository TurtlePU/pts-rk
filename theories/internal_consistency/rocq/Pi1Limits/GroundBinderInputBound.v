(** Assemble the quantifier costs and specialize the compiler to the original
    three-input arithmetic diagram, with its input order explicit. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require FullNATInterpretation.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix.
From Pi1Limits Require Import GroundBinderCanonical GroundBinderStatic GroundBinderFoldCost.
From Pi1Limits Require GroundBinderWindow GroundBinderCost GroundBinderQuantifier GroundBinderDecision
 GroundProofMatrix GroundProofDiagram GroundBinderClash GroundDegreeShape GroundDegreeMarks GroundDegreeWireSize.
Import DirectRKernel.Core Structural Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Lemma quantified n (p:formula(S n)) b (sub:GroundBinderDecision.program p) every F:
 GroundBinderCost.affordable sub F ->
 GroundBinderCost.affordable (GroundBinderQuantifier.run p b sub every)(quantified_price p b F).
Proof.
 intro child;apply (quantify p b sub every F (GroundBinderWindow.W p b) child).
 split;[intros s v M L fit;exact(GroundBinderWindow.all_largest p s b v M L fit)|].
 split.
 - intros s v M L i row fit inside paid;exact(GroundBinderWindow.pick_largest p s b v M L row fit paid).
 - intros M L L' less;apply GroundBinderWindow.monotone;[apply Nat.le_refl|exact less].
Qed.
Definition bound {n} (p:formula n)(syntax:GroundProofMatrix.bounded p) := matrix_price quantified p syntax.

Lemma digits_fit top period data i:
 GroundProofDiagram.coords top period data i<=Nat.max top(Nat.max period data).
Proof.
 repeat match goal with j:Fin _ |- _ => dependent elimination j end;
 unfold GroundProofDiagram.coords;cbn [fin_match eq_rect];lia.
Qed.
Theorem original phi margin stage:
 let K:=sentence_translation(Reading.close(Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi)) in
 exists cap (F:nat->nat),forall top period data,
 ~GroundProofMatrix.truth(matrix phi margin stage)(GroundProofDiagram.coords top period data) ->
 let N:=F(Nat.max top(Nat.max period data)) in
 exists t,Typed ε t(Neg K) /\ GroundDegreeShape.stamp t<=cap /\ nodes t<=N /\
 exists l,GroundDegreeMarks.labels ε t l /\ GroundDegreeMarks.lambda_max l<=S(cap+cap) /\
 GroundDegreeWireSize.volume l<=GroundDegreeWireSize.budget (S(cap+cap))N.
Proof.
 intros K;set(p:=matrix phi margin stage).
 set(syntax:=GroundProofDiagram.typed (Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi)).
 destruct(bound p syntax) as[F priced].
 destruct(priced_denial p (compile p syntax) F priced)as[c result].
 exists c,(negative_price p F);intros top period data bad.
 exact(result _ _ (digits_fit top period data) bad).
Qed.
Print Assumptions bound.
Print Assumptions original.
