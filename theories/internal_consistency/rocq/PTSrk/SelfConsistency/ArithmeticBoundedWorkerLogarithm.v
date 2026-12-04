(** The actual recursive data logarithm is an exponent-free polynomial of
    degree 64. This classification concerns its literal term syntax. *)
From Stdlib Require Import Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticEnvironmentLiftBudget ArithmeticSourceDepthExport ArithmeticIdentityLogarithmicBounds ArithmeticBetaRootResources ArithmeticWorkerRootReset ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerDataEnvelope.
Module ArithmeticBoundedWorkerLogarithm.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Fixpoint degree t:=match t with
 |Var _=>Some 1|Zero=>Some 0|Succ t=>degree t
 |Add s t=>match degree s,degree t with Some a,Some b=>Some (Nat.max a b)|_,_=>None end
 |Mul s t=>match degree s,degree t with Some a,Some b=>Some (a+b)|_,_=>None end
 |Exp _=>None end.
Lemma next_degree t : degree (next t)=degree t.
Proof. unfold next;cbn [degree];destruct (degree t);[rewrite Nat.max_id|];reflexivity. Qed.
Lemma level_degree n t : degree (level n t)=degree t.
Proof. induction n;cbn [level];[reflexivity|rewrite next_degree;exact IHn]. Qed.
Lemma numeral_degree n : degree (numeral n)=Some 0.
Proof. induction n;cbn [numeral degree];assumption||reflexivity. Qed.
Lemma power_degree n t d (H:degree t=Some d) : degree (ArithmeticEnvironmentLiftBudget.power t n)=Some (n*d).
Proof. induction n;cbn [ArithmeticEnvironmentLiftBudget.power degree Nat.mul];rewrite ?H,?IHn;f_equal;apply Nat.add_comm||reflexivity. Qed.
Lemma identity_degree : degree (ArithmeticIdentityLogarithmicBounds.logarithm (Var 0))=Some 32.
Proof.
 unfold ArithmeticIdentityLogarithmicBounds.logarithm,ArithmeticIdentityLogarithmicBounds.exponent,ArithmeticIdentityLogarithmicBounds.base.
 rewrite level_degree;erewrite power_degree with (d:=2);reflexivity.
Qed.
Lemma beta_degree : degree (ArithmeticBetaRootResources.exponent (next (Var 0)) (Var 0))=Some 32.
Proof. unfold ArithmeticBetaRootResources.exponent,ArithmeticBetaRootResources.pad;cbn [degree];rewrite identity_degree,next_degree;reflexivity. Qed.
Lemma root_degree : degree (ArithmeticBoundedWorkerLimits.root_exponent (Var 0))=Some 32.
Proof. unfold ArithmeticBoundedWorkerLimits.root_exponent,ArithmeticWorkerRootReset.root_exponent;rewrite level_degree;apply beta_degree. Qed.
Lemma budget_degree : degree (ArithmeticSourceDepthExport.budget (ArithmeticBoundedWorkerLimits.root_exponent (Var 0)) (Var 0))=Some 64.
Proof.
 unfold ArithmeticSourceDepthExport.budget,ArithmeticEnvironmentLiftBudget.polynomial.
 cbn [degree];rewrite root_degree;erewrite power_degree with (d:=2);reflexivity.
Qed.
Lemma logarithm_degree : degree (ArithmeticBoundedWorkerDataEnvelope.logarithm (Var 0))=Some 64.
Proof.
 unfold ArithmeticBoundedWorkerDataEnvelope.logarithm;rewrite level_degree.
 unfold ArithmeticBoundedWorkerDataEnvelope.common_log,ArithmeticBoundedWorkerDataEnvelope.lift_log,
 ArithmeticBoundedWorkerDataEnvelope.beta_log,ArithmeticBoundedWorkerDataEnvelope.initial_log,ArithmeticBetaRootResources.pad.
 cbn [degree];rewrite !level_degree,budget_degree,beta_degree,root_degree;reflexivity.
Qed.
End ArithmeticBoundedWorkerLogarithm.
Print Assumptions ArithmeticBoundedWorkerLogarithm.logarithm_degree.
