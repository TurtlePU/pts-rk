(** A native original signed PTS witness for every admitted bounded matrix.
    A single ceiling covers all countertriples for a fixed diagram. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require FullNATInterpretation.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix.
From Pi1Reflection Require DiagramMatrix.
From Pi1Limits Require Import GroundBinderDecision GroundBinderClash GroundDegreeShape.
From Pi1Limits Require GroundBinderQuantifier GroundBinderAtom GroundProofAtoms GroundProofMatrix
 GroundProofDiagram GroundDegreeWireSize GroundDegreeMarks.
Import DirectRKernel.Core Structural Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition atomic {n} order (x y:FirstOrder.term n):program(GroundProofAtoms.atom order x y).
Proof.
 exists(GroundBinderAtom.ceiling x y);intro v.
 destruct(GroundBinderAtom.construct order x y v)as[ty bound].
 refine(Result _ _ _ ty bound).
 destruct order;[apply Nat.leb_le|apply Nat.eqb_eq].
Defined.
Definition compile {n} (p:formula n)(syntax:GroundProofMatrix.bounded p):program p.
Proof.
 induction syntax as[n x y|n x y|n|n p q s l t r|n p q s l t r|n b p s body|n b p s body].
 - exact(atomic false x y).
 - exact(atomic true x y).
 - apply bottom.
 - exact(compound p q l r true).
 - exact(compound p q l r false).
 - exact(GroundBinderQuantifier.run p b body true).
 - exact(GroundBinderQuantifier.run p b body false).
Defined.
Definition matrix phi margin stage:=
 DiagramMatrix.body (Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi).
Definition canonical phi margin stage:=
 from_program (matrix phi margin stage)
   (compile _ (GroundProofDiagram.typed (Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi))).
Theorem original phi margin stage:
 let K:=sentence_translation(Reading.close(Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi)) in
 exists cap,forall top period data,
 ~GroundProofMatrix.truth(matrix phi margin stage)(GroundProofDiagram.coords top period data) ->
 exists t,Typed ε t(Neg K) /\ stamp t<=cap /\
 exists m,GroundDegreeMarks.labels ε t m /\ GroundDegreeMarks.lambda_max m<=S(cap+cap) /\
 GroundDegreeWireSize.volume m<=GroundDegreeWireSize.budget (S(cap+cap))(nodes t).
Proof.
 destruct(canonical phi margin stage)as[c provider];exists c;intros top period data bad.
 destruct(provider _ bad)as[t [ty bound]];exists t;split;[exact ty|]. split;[exact bound|].
 eapply GroundDegreeWireSize.closed_wires;[exact ty|exact bound|apply Nat.le_refl].
Qed.
Print Assumptions compile.
Print Assumptions original.
