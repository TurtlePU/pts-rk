(** The original term returned for a falsifying diagram has polynomial
    unshared node count in the largest input. Both bounds precede all inputs. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require FullNATInterpretation.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix.
From Pi1Limits Require Import GroundProofCostPolynomial.
From Pi1Limits Require GroundBinderCanonical GroundBinderStatic GroundBinderPoly GroundBinderInputBound
 GroundBinderWindowPolynomial GroundProofMatrix GroundProofDiagram GroundDegreeShape GroundDegreeMarks
 GroundDegreeWireSize.
Import DirectRKernel.Core Structural Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition window : GroundBinderPoly.binder_majorant.
Proof. intros n p b L;exists(GroundBinderWindowPolynomial.bill p b L);apply GroundBinderWindowPolynomial.priced. Defined.
Definition matrix {n} (p:formula n)(syntax:GroundProofMatrix.bounded p) := GroundBinderPoly.compile window p syntax.

Theorem original phi margin stage:
 let K:=sentence_translation(Reading.close(Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi)) in
 exists cap (P:poly),forall top period data,
 ~GroundProofMatrix.truth(GroundBinderCanonical.matrix phi margin stage)(GroundProofDiagram.coords top period data) ->
 let M:=Nat.max top(Nat.max period data) in let N:=run P M in
 exists t,Typed ε t(Neg K) /\ GroundDegreeShape.stamp t<=cap /\ nodes t<=N /\
 N<=run P 1*(S M)^degree P /\ exists l,GroundDegreeMarks.labels ε t l /\
 GroundDegreeMarks.lambda_max l<=S(cap+cap) /\ GroundDegreeWireSize.volume l<=GroundDegreeWireSize.budget (S(cap+cap))N.
Proof.
 intros K;set(p:=GroundBinderCanonical.matrix phi margin stage).
 set(syn:=GroundProofDiagram.typed (Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi)).
 destruct(matrix p syn)as[L paid].
 destruct(GroundBinderStatic.priced_denial p (GroundBinderCanonical.compile p syn)(run L)paid)as[c pick].
 exists c,(GroundBinderPoly.negative p L);intros top period data bad M N.
 destruct(pick _ _ (GroundBinderInputBound.digits_fit top period data) bad)as[t [ty [cap [sz lab]]]].
 assert(same:N=GroundBinderStatic.negative_price p(run L)M)by apply GroundBinderPoly.negative_run.
 exists t;split;[exact ty|];split;[exact cap|];split;[rewrite same;exact sz|].
 split;[apply monomial|rewrite same;exact lab].
Qed.
Print Assumptions matrix.
Print Assumptions original.
