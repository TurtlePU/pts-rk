(** The column dictionary and the wiring of the fixed EA certificate determine
    the direct interpretation. The observation routine uses its public local
    rule inventory. The closed PTS term supplies the derivation. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From PTSrk.SelfConsistency Require ArithmeticCutCheckerTrace.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Matrix Sheet Use Fixed.
From ManuscriptStepTwo Require Endpoint.
Import DirectRKernel.Core DirectRCommonCodes.CommonCodes ListNotations.
Definition A := Observation.Published.A.
Definition data : sheet([],negative A) := compile _ _ Endpoint.consistency.
Definition K : Term nat 0 := Kdir A data.
Definition t : Term nat 0 := tdir A data.
Theorem formed : Typed ε K(𝓤 3).
Proof. exact(DirectWindow.Fixed.formed A data). Qed.
Theorem typed : Typed ε t K.
Proof. exact(DirectWindow.Fixed.typing A data). Qed.
Definition scoped : Scope.formula_scope 0(negative A) :=
 ArithmeticCutCheckerTrace.ArithmeticCutCheckerTrace.consistency_closed.
Definition at_pair em := DirectWindow.Fixed.specialize A data scoped em.
Definition u em p w accepts := proj1_sig(DirectWindow.Fixed.attacker A data scoped em p w accepts).
Theorem refuter em p w accepts : Typed ε (u em p w accepts)(Arrow K Bottom).
Proof. exact(proj2_sig(DirectWindow.Fixed.attacker A data scoped em p w accepts)). Qed.
Theorem application em p w (accepts:Observation.accepts A p w=true) :
 Typed ε (app(u em p w accepts)t) Bottom.
Proof. exact(DirectWindow.Fixed.application A data scoped em p w accepts). Qed.
Print Assumptions formed.
Print Assumptions typed.
Print Assumptions at_pair.
Print Assumptions refuter.
Print Assumptions application.
