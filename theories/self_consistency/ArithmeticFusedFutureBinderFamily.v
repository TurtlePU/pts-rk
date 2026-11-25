(** Close the bounded family response for the literal product/lambda input
    lists. Source parameters are independent of the sixteen frame witnesses;
    every accepted frame is reconstructed before execution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticFormulaActions
 ArithmeticLogicalDeductions ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyActions
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilySetup ArithmeticFusedFutureBinderInputs
 ArithmeticFusedFutureBinderExecution ArithmeticFusedFutureBinderReadback.
Module ArithmeticFusedFutureBinderFamily.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderInputs.ArithmeticFusedFutureBinderInputs.
(** Only source/root coordinates of this record occur in the formulas below.
    It is never supplied as a valid physical frame. *)
Definition source_parameters k0 n0 e k C:=ArithmeticFusedFutureFamilyInstance.at_frame k0 n0 e (fun _=>Zero) k C.
Definition read s k0 n0 e k C p A d:=ArithmeticFusedFutureBinderReadback.read s (source_parameters k0 n0 e k C) p A d.
Definition raw s k0 n0 w e Z k C lam p A i:=ArithmeticFusedFutureBinderReadback.raw s (source_parameters k0 n0 e k C) w Z lam p A i.
Lemma read_ren s k0 n0 e k C p A d f:rename_formula f (read s k0 n0 e k C p A d)=
 read (move_setup f s) (rename_term f k0) (rename_term f n0) (rename_term f e) (rename_term f k) (rename_term f C)
 (pmap f p) (rename_term f A) (rename_term f d).
Proof. unfold read;rewrite ArithmeticFusedFutureBinderReadback.read_ren;reflexivity. Qed.
Lemma raw_ren s k0 n0 w e Z k C lam p A i f:rename_formula f (raw s k0 n0 w e Z k C lam p A i)=
 raw (move_setup f s) (rename_term f k0) (rename_term f n0) (rename_term f w) (rename_term f e) (rename_term f Z)
 (rename_term f k) (rename_term f C) lam (pmap f p) (rename_term f A) i.
Proof. unfold raw;rewrite ArithmeticFusedFutureBinderReadback.raw_ren;reflexivity. Qed.
Definition spec_of_clause G s k0 n0 w e Z k C lam p A d
 (M:ArithmeticFusedFutureFamilySetup.configured G s k0 n0 w e Z)
 (r:derives G (read s k0 n0 e k C p A d))
 (h:forall i,derives G (raw s k0 n0 w e Z k C lam p A i)):
 derives G (ArithmeticFusedFutureFrameFamily.spec (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z)
  k C (subject lam p) (ArithmeticFusedFutureBinderReadback.classifier lam p A)).
Proof.
 apply ArithmeticFusedFutureFamilyActions.introduce;intros J f move a bounds state normal.
 rewrite ArithmeticFusedFutureFamilyInstance.family_ren in state,normal|-*.
 rewrite subject_ren in normal|-*;rewrite ArithmeticFusedFutureBinderReadback.classifier_ren.
 rewrite ArithmeticFusedFutureFamilyInstance.same_result.
 pose (M0:=ArithmeticFusedFutureFamilySetup.transport G J f s k0 n0 w e Z move M).
 eapply (ArithmeticFusedFutureBinderReadback.within J
  (ArithmeticFusedFutureFamilyInstance.at_setup (move_setup f s) a)
  (ArithmeticFusedFutureFamilyInstance.at_frame (rename_term f k0) (rename_term f n0) (rename_term f e) a (rename_term f k) (rename_term f C))
  (rename_term f w) (rename_term f Z) lam (pmap f p) (rename_term f A) (rename_term f d)).
 - exact (ArithmeticFusedFutureFamilySetup.at_frame J _ _ _ _ _ _ a _ _ M0 bounds state).
 - exact normal.
 - pose proof (move _ r) as rr;rewrite read_ren in rr;exact rr.
 - intro i;pose proof (move _ (h i)) as hh;rewrite raw_ren in hh;exact hh.
Defined.
End ArithmeticFusedFutureBinderFamily.
Print Assumptions ArithmeticFusedFutureBinderFamily.spec_of_clause.
