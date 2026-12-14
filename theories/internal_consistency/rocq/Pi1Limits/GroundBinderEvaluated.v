(** All-case bounded quantifier closure with a genuine computed upper term.
    The fixed stamp ceiling is chosen before the numeral assignment. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder.
From Pi1Limits Require Import GroundBinderLiteral GroundBinderClosed GroundBinderEstimate
 GroundBinderValue GroundBinderBudget GroundBinderMatrix GroundProofArguments GroundProofSequent GroundDegreeShape.
From Pi1Limits Require GroundProofAtoms GroundDegreeWireSize.
Import DirectRKernel.Core Structural Codes FirstOrder.
Unset Implicit Arguments.

Definition height {k} p sign (b:FirstOrder.term k):=Nat.max(operator_bound p sign b) GroundBinderEstimate.bound.
Definition bill {k} p sign (b:FirstOrder.term k) v M limit:=
 let N:=GroundProofAtoms.value v b in
 let B:=Nat.max M (magnitude b M) in
 nodes(program p sign b)+S k*(3*coefficient*(S B)^2+2)+budget b M+2+
 bytes_bound p sign v N limit.
Theorem construct {k} (p:formula(S k)) sign (b:FirstOrder.term k) v M row c limit
 (room:height p sign b<=c)(fit:forall i,v i<=M)
 (rows:forall i,i<=GroundProofAtoms.value v b ->
 Typed ε (row i)(translate_formula(signed sign p)(fin_match(@lift_closed 0 (Codes.numeral i))(digits v))) /\
 stamp(row i)<=c /\ nodes(row i)<=limit):
 let N:=GroundProofAtoms.value v b in
 let t:=output p sign b v N (witness v b) row in
 Typed ε t(translate_formula(conclusion p sign b)(digits v)) /\ nodes t<=bill p sign b v M limit /\stamp t<=S c.
Proof.
 pose proof(GroundBinderValue.typed v b)as ev;rewrite <-represented in ev.
 unfold height in room.
 assert(paid:stamp(witness v b)<=c)by(eapply Nat.le_trans;[apply stamp_tree,(tree v b)|lia]).
 pose proof(magnitude_ok v b M fit).
 set(B:=Nat.max M(magnitude b M)).
 assert(largest:forall i,v i<=B)by(intro i;specialize(fit i);unfold B;lia).
 destruct(GroundBinderLiteral.construct p sign b v (GroundProofAtoms.value v b) row(witness v b)c B limit
  ltac:(lia) ltac:(unfold B;lia) largest ltac:(rewrite lift_closed_zero;exact ev) paid rows)as[t [sz cap]].
 split;[exact t|]. split;[|exact cap].
 pose proof(proj2(proj2(priced v b M fit)));unfold node_bound in sz;unfold bill;fold B;lia.
Qed.
Print Assumptions construct.
