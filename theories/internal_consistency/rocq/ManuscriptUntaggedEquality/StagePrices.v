(** Fixed tower heights for the application, abstraction and Church product
    constructors of original equality. The last raw table also serves the
    final two congruences. *)
From Stdlib Require Import Lia.
From ManuscriptSourceSix Require SignedApplication ChurchCongruence Receiver.
From AgreementIntegration Require AgreementApplicationBudget.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSignedShift Require Schedule.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticOrderDeductions ArithmeticFiniteSetActions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.

Inductive side := binder | church_prefix | variable.
Definition operand kind t := match kind with
 | binder => TypingProgram.dummy
 | church_prefix => ChurchCongruence.prefix (nc 3) (nc 3)
 | variable => t
 end.

Lemma operand_sub kind s t :
 subst_term s (operand kind t) = operand kind (subst_term s t).
Proof. destruct kind; reflexivity. Qed.

Lemma base_sub s x y : subst_term s (SignedApplication.base x y) =
 SignedApplication.base (subst_term s x) (subst_term s y).
Proof. unfold SignedApplication.base; rewrite AgreementApplicationBudget.priced_sub; reflexivity. Qed.

Lemma shell_sub s x y : subst_term s (ChurchCongruence.shell x y) =
 ChurchCongruence.shell (subst_term s x) (subst_term s y).
Proof. unfold ChurchCongruence.shell, SignedApplication.cap.
 rewrite AgreementApplicationBudget.receiver_sub, AgreementApplicationBudget.capacity_sub, base_sub.
 reflexivity. Qed.

Definition price full kind t := if full : bool
 then ChurchCongruence.shell t (operand kind t)
 else SignedApplication.base t (operand kind t).
Definition levels full := if full : bool then 1536 else 512.

Lemma local_price G full kind t : derives G (Le (price full kind t) (it (levels full) t)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (price full kind (Var 0))
   G (fun _ => t) t (fun _ => reflexive G t)) as bound.
 assert (E : subst_term (fun _ => t) (price full kind (Var 0)) = price full kind t).
 { destruct full; unfold price; rewrite ?shell_sub, ?base_sub, operand_sub; reflexivity. }
 rewrite E in bound. eapply transitive; [exact bound|].
 apply ArithmeticTermTowerBounds.height_monotone. destruct full, kind; abstract (vm_compute; lia).
Qed.

(** The offsets are measured from the previous source digit. *)
Definition abstraction := 1536.
Definition shifted := 2176.
Definition prefix := 3712.
Definition body := 5248.
Definition raw := 5760.
Definition result := 6784.
Definition storage := 6792.

Lemma advance G a b k t (room : k + a <= b) :
 derives G (Le (it k (it a t)) (it b t)).
Proof. rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone, room. Qed.

Lemma paid G full kind a b t (room : levels full + a <= b) :
 derives G (Le (price full kind (it a t)) (it b t)).
Proof. eapply transitive; [apply local_price|apply advance, room]. Qed.

Lemma shifted_fits G z : derives G (Le (Schedule.receiver (it abstraction z)) (it shifted z)).
Proof. exact (advance G abstraction shifted 576 z ltac:(vm_compute; lia)). Qed.

Lemma table_fits G z t (fits : derives G (Le t (it result z))) :
 derives G (Le (ArithmeticFiniteSetActions.capacity (Succ t)) (it storage z)).
Proof.
 pose (B := it result z).
 pose proof (ArithmeticTermTowerBounds.expression_bound (ArithmeticFiniteSetActions.capacity (Succ (Var 0)))
      G (fun _ => t) B (fun _ => fits)) as bill.
 exact (transitive _ _ _ _ bill (advance G result storage
   (ArithmeticTermTowerBounds.height (ArithmeticFiniteSetActions.capacity (Succ (Var 0)))) z ltac:(vm_compute; lia))).
Qed.
Print Assumptions local_price.
Print Assumptions table_fits.
