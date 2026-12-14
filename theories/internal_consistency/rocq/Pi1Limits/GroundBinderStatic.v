(** Input-relative node and wire bounds for a single chosen signed proof. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundBinderCanonical GroundBinderCost.
From Pi1Limits Require GroundBinderDecision GroundBinderQuantifier GroundBinderAtom GroundBinderAtomSize
 GroundBinderWindow GroundBinderEstimate GroundBinderClash GroundProofArguments
 GroundProofCostPolynomial GroundProofMatrix GroundProofDiagram GroundDegreeShape GroundDegreeMarks GroundDegreeWireSize.
Import DirectRKernel.Core Structural Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Lemma atom_price {n} order (x y:FirstOrder.term n):
 affordable (atomic order x y) (GroundProofCostPolynomial.run (GroundBinderAtomSize.bill x y)).
Proof.
 intros v M fit;cbn [atomic projT2].
 destruct(GroundBinderAtom.construct order x y v) as [ty cap].
 exact(GroundBinderAtomSize.priced order x y v M fit).
Qed.
Definition quantified_price {n}(p:formula(S n))(b:FirstOrder.term n)(F:nat->nat) M :=
 GroundBinderWindow.W p b M (F(M+GroundBinderEstimate.magnitude b M)).

Section Compile.
Variable price_quantifier:forall n (p:formula(S n)) b (sub:GroundBinderDecision.program p) every F,
 affordable sub F -> affordable (GroundBinderQuantifier.run p b sub every)(quantified_price p b F).
Definition matrix_price {n} (p:formula n)(syntax:GroundProofMatrix.bounded p):
 {F:nat->nat | affordable (compile p syntax) F}.
Proof.
 induction syntax as[n x y|n x y|n|n p q s l t r|n p q s l t r|n b p s body|n b p s body].
 - eexists;apply(atom_price false).
 - eexists;apply(atom_price true).
 - eexists;apply GroundBinderCost.bottom.
 - destruct l as[L left],r as[R right];eexists;exact(GroundBinderCost.compound _ _ _ _ true L R left right).
 - destruct l as[L left],r as[R right];eexists;exact(GroundBinderCost.compound _ _ _ _ false L R left right).
 - destruct body as[F fee];eexists;exact(price_quantifier _ p b _ true F fee).
 - destruct body as[F fee];eexists;exact(price_quantifier _ p b _ false F fee).
Defined.
End Compile.

Definition negative_price (p:formula 3)(F:nat->nat) M:=
 S(nodes(GroundBinderClash.classifier p)+S(F M+(1+3*(3*GroundProofArguments.coefficient*(S M)^2+2)))).
Lemma negative_size p d v F M (fit:forall i,v i<=M)(fee:nodes d<=F M):
 nodes(GroundBinderClash.deny p v d)<=negative_price p F M.
Proof.
 pose proof(GroundProofArguments.run_size (@V0 0) 3 v M fit)as observed.
 unfold GroundBinderClash.deny,negative_price;cbn [nodes];unfold shift;rewrite nodes_rename.
 apply le_n_S,Nat.add_le_mono_l,le_n_S,Nat.add_le_mono;[exact fee|exact observed].
Qed.
Theorem priced_denial (p:formula 3) (sub:GroundBinderDecision.program p) F (fee:affordable sub F):
 exists cap,forall v M,(forall i,v i<=M)->~GroundProofMatrix.truth p v->
 exists t,Typed ε t(Neg(GroundBinderClash.classifier p)) /\ GroundDegreeShape.stamp t<=cap /\
 nodes t<=negative_price p F M /\ exists l,GroundDegreeMarks.labels ε t l /\
 GroundDegreeMarks.lambda_max l<=S(cap+cap) /\
 GroundDegreeWireSize.volume l<=GroundDegreeWireSize.budget (S(cap+cap))(negative_price p F M).
Proof.
 destruct sub as[c provide];exists(GroundBinderClash.ceiling p c);intros v M fit fail.
 set(cell:=provide v);set(d:=GroundBinderDecision.term cell);set(t:=GroundBinderClash.deny p v d).
 assert(bit:GroundBinderDecision.bit cell=false).
 { destruct(GroundBinderDecision.bit cell)eqn:dec;[exfalso;apply fail,(GroundBinderDecision.correct cell),dec|reflexivity]. }
 pose proof(GroundBinderDecision.typed cell)as ty;rewrite bit in ty.
 destruct(GroundBinderClash.close p v d c ty (GroundBinderDecision.paid cell))as[closed cap].
 assert(sz:nodes t<=negative_price p F M)by(exact(negative_size p d v F M fit (fee v M fit))).
 exists t;split;[exact closed|];split;[exact cap|];split;[exact sz|].
 exact(GroundDegreeWireSize.closed_wires _ _ _ _ closed cap sz).
Qed.
Print Assumptions priced_denial.
