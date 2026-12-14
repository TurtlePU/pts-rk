(** Fixed residual program wiring for the two-occurrence resource rule.
    Self-comparisons are specialized to true; the two CHILD computations and
    their type comparisons remain separate input programs. The connection to
    the resource analyser is external, not an assumed internal parser. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import GuardedTables BranchingCarrierValidity
  ResourceExpressionValidity.
Import ListNotations.
Module ResourceResidualTransport.
Import CommonCodes Core Structural.
Module E := ResourceExpressionValidity.ResourceExpressionValidity.
Module V := BranchingCarrierValidity.BranchingCarrierValidity.
Module GT := GuardedTables.GuardedTables.

Inductive Formula := Slot : nat->Formula | Yes : Formula | Join : Formula->Formula->Formula.
Definition head := Join(Join(Slot 0)Yes)(Join(Join(Slot 1)Yes)(Slot 2)).
Definition self i := Join(Join(Slot i)Yes)Yes.
Definition source := Join(Join(Join head(self 0))(self 1))
  (Join(Slot 3)(Join(Slot 4)Yes)).
Definition target := Join(Join head(Join(Slot 3)Yes))(Join(Slot 4)Yes).
Fixpoint boolean f := match f with Slot i=>NVar i|Yes=>GT.T
  |Join a b=>V.And(boolean a)(boolean b)end.
Fixpoint canonical f := match f with Slot i=>NVar(10+i)
  |Yes=>NClosed(GT.canonical 2 true)
  |Join a b=>napps(NClosed V.and_guard)[boolean a;canonical a;boolean b;canonical b]end.
Fixpoint contains i f := match f with Slot j=>Nat.eqb i j|Yes=>false
  |Join a b=>contains i a || contains i b end.
Fixpoint project i from h := match from with
  |Slot _=>h|Yes=>NClosed top_proof
  |Join a b=>let left:=contains i a in
    project i (if left then a else b)
      (napps(NClosed(V.elim left))[boolean a;canonical a;boolean b;canonical b;h])
  end.
Fixpoint rebuild from to h := match to with
  |Slot i=>project i from h|Yes=>NClosed top_proof
  |Join a b=>napps(NClosed V.intro)[boolean a;canonical a;boolean b;canonical b;
    rebuild from a h;rebuild from b h]end.
Definition bool_fields := map(fun i=>(i,V.B))(seq 0 5)++
  map(fun i=>(10+i,V.Can(NVar i)))(seq 0 5).
Definition transport_type (inverse:bool) := close(npis bool_fields
  (nArrow(V.Holds(boolean(if inverse then target else source)))
    (V.Holds(boolean(if inverse then source else target)))))
  (ltac:(destruct inverse;reflexivity)).
Definition transport (inverse:bool) := close(nlams(bool_fields++
  [(99,V.Holds(boolean(if inverse then target else source)))])
  (rebuild(if inverse then target else source)(if inverse then source else target)(NVar 99)))
  (ltac:(destruct inverse;reflexivity)).
Theorem transport_type_sorted inverse : Typed ε(transport_type inverse)(𝓤 4).
Proof. destruct inverse;RkCheck.certify_with 4096. Qed.
Theorem transport_typed inverse : Typed ε(transport inverse)(transport_type inverse).
Proof. destruct inverse;RkCheck.certify_with 4096. Qed.

(** Replacing the five leaves by actual independently generated programs
    derives the guards; no input/output acceptance is hidden in Gen. *)
Fixpoint expression f := match f with Slot i=>NVar(20+i)|Yes=>E.True
  |Join a b=>E.Both(expression a)(expression b)end.
Fixpoint generated f := match f with Slot i=>NVar(30+i)|Yes=>NClosed(E.gen_leaf true)
  |Join a b=>napps(NClosed E.gen_both)[expression a;expression b;generated a;generated b]end.
Definition expr_fields := map(fun i=>(20+i,E.E))(seq 0 5)++
  map(fun i=>(30+i,E.Gen(NVar(20+i))))(seq 0 5).
Definition observed := map(fun i=>E.Eval(NVar(20+i)))(seq 0 5)++
  map(fun i=>napps(NClosed E.guard)[NVar(20+i);NVar(30+i)])(seq 0 5).
Definition residual_type (inverse:bool) := close(npis expr_fields
  (nArrow(E.Valid(expression(if inverse then target else source)))
    (E.Valid(expression(if inverse then source else target)))))
  (ltac:(destruct inverse;reflexivity)).
Definition residual (inverse:bool) := close(nlams expr_fields
  (napps(NClosed(transport inverse))observed))eq_refl.
Theorem residual_type_sorted inverse : Typed ε(residual_type inverse)(𝓤 7).
Proof. destruct inverse;RkCheck.certify_with 4096. Qed.
Theorem residual_typed inverse : Typed ε(residual inverse)(residual_type inverse).
Proof. destruct inverse;RkCheck.certify_with 4096. Qed.

Definition generation_type (inverse:bool) := close(npis expr_fields
  (E.Gen(expression(if inverse then source else target))))
  (ltac:(destruct inverse;reflexivity)).
Definition generation (inverse:bool) := close(nlams expr_fields
  (generated(if inverse then source else target)))
  (ltac:(destruct inverse;reflexivity)).
Theorem generation_type_sorted inverse : Typed ε(generation_type inverse)(𝓤 7).
Proof. destruct inverse;RkCheck.certify_with 4096. Qed.
Theorem generation_typed inverse : Typed ε(generation inverse)(generation_type inverse).
Proof. destruct inverse;RkCheck.certify_with 4096. Qed.
Definition reentry_type (inverse:bool) := close(npis expr_fields
  (V.Can(E.Eval(expression(if inverse then source else target)))))
  (ltac:(destruct inverse;reflexivity)).
Definition reentry (inverse:bool) := close(nlams expr_fields
  (napps(NClosed E.guard)[expression(if inverse then source else target);
    napps(NClosed(generation inverse))(map(fun f=>NVar(fst f))expr_fields)]))
  (ltac:(destruct inverse;reflexivity)).
Theorem reentry_type_sorted inverse : Typed ε(reentry_type inverse)(𝓤 7).
Proof. destruct inverse;RkCheck.certify_with 4096. Qed.
Theorem reentry_typed inverse : Typed ε(reentry inverse)(reentry_type inverse).
Proof. destruct inverse;RkCheck.certify_with 4096. Qed.

(** Empty resource domain: the residual evaluator never inspects the erased
    argument. The raw argument belongs to the independent occurrence trace. *)
Definition erase_type (inverse:bool) := close(NPi 0 E.E
  (if inverse then nArrow(E.Valid(NVar 0))(E.Valid(E.Both(NVar 0)E.True))
    else nArrow(E.Valid(E.Both(NVar 0)E.True))(E.Valid(NVar 0))))
  (ltac:(destruct inverse;reflexivity)).
Definition erase (inverse:bool) := close(nlams[(0,E.E);
  (1,if inverse then E.Valid(NVar 0) else E.Valid(E.Both(NVar 0)E.True))](NVar 1))
  (ltac:(destruct inverse;reflexivity)).
Theorem erase_type_sorted inverse : Typed ε(erase_type inverse)(𝓤 4).
Proof. destruct inverse;RkCheck.certify_with 512. Qed.
Theorem erase_typed inverse : Typed ε(erase inverse)(erase_type inverse).
Proof. destruct inverse;RkCheck.certify_with 512. Qed.
End ResourceResidualTransport.
Print Assumptions ResourceResidualTransport.residual_typed.
Print Assumptions ResourceResidualTransport.generation_typed.
Print Assumptions ResourceResidualTransport.reentry_typed.
