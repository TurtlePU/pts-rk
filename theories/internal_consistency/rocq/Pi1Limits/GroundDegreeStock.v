(** The actual functional R proof terms use the same observation and arithmetic
    constants at every recursion step. Check their annotated interiors once. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRProofs
 DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundDegree.
Import ListNotations Codes Foundations.

(* A fixed false universal sentence. Each refutation chooses its own numerical
   counterexample and supplies both the guard and an actual order derivation. *)
Definition rejected : FirstOrder.formula 0 :=
  FirstOrder.universal (FunctionalSyntax.neg
    (FirstOrder.less_equal FirstOrder.zero (FirstOrder.variable fzero))).
Definition target := FirstOrder.sentence_translation (FunctionalSyntax.neg rejected).
Definition reject_at : closed_term :=
  lam Domain (lam (GoodAt V0)
    (lam (LeAt (lift_closed zero) (var (fsucc fzero)))
      (lam (lift_closed (FirstOrder.sentence_translation rejected))
        (app (app (app V0 (var (fsucc (fsucc (fsucc fzero)))))
                    (var (fsucc (fsucc fzero)))) (var (fsucc fzero)))))).
Definition reject_type : closed_term :=
  Π Domain (Arrow (GoodAt V0) (Arrow (LeAt (lift_closed zero) V0) (lift_closed target))).
Lemma reject_at_typed : Typed ε reject_at reject_type.
Proof. RkCheck.certify_with 256. Qed.

Definition stock : list closed_term :=
  [zero; successor; addition; multiplication; g_zero_proof; g_succ_proof;
   g_add_proof; g_mul_proof; good_zero_proof; good_succ_proof;
   Law_eq_refl; Law_eq_trans; Law_succ_congr; Law_add_congr;
   Law_add_zero; Law_add_succ; Law_mul_zero; Law_mul_succ;
   Law_order_refl; Law_order_trans; Law_le_succ; reject_at].
Definition cap := 14.
Lemma checked_stock : forall t, In t stock -> check_atom 256 t cap = true.
Proof.
  assert (checked : forallb (fun t => check_atom 256 t cap) stock = true)
    by (vm_compute; reflexivity).
  exact (proj1 (forallb_forall _ _) checked).
Qed.

