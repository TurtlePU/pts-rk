(** Allocate the paired relation from the already constructed environment-map worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFusedZeroFrameWitnesses
 ArithmeticEnvironmentMapSetup ArithmeticFusedIndexedNestedRelation ArithmeticFusedIndexedNestedSetup.
Module ArithmeticFusedIndexedNestedModel.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Module A:=ArithmeticFusedIndexedNestedSetup.ArithmeticFusedIndexedNestedSetup.
Module R:=ArithmeticFusedIndexedNestedRelation.ArithmeticFusedIndexedNestedRelation.
Module M:=ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Definition choose G P w X (m:derives G (M.conditions P)) (size:derives G (Le w (M.worker_bound P)))
 (step:forall H f,ArithmeticFusedZeroFrameWitnesses.move G H f->forall T,
  derives H (A.conditions (A.Parameters (M.rename_parameters f P) T (rename_term f w)))->derives H (rename_formula f X)):
 derives G X.
Proof.
 pose (Q:=A.Parameters P Zero w). pose (L:=A.limit Q).
 pose proof (R.exists_model G L (M.completion_table P) (Succ (M.completion_bound P)) (Succ L)) as fresh.
 eapply ex_elim;[exact fresh|]. unfold shift_formula.
 eapply (step _ Datatypes.S ltac:(intros B hb;apply under;exact (renaming _ _ Datatypes.S hb)) (Var 0)).
 apply and_intro;[pose proof (renaming _ _ Datatypes.S m) as mm;rewrite M.conditions_rename in mm;apply under;exact mm|apply and_intro].
 - unfold A.graph. match goal with |- derives (?D::?H) _=>pose proof (and_right _ _ _ (here H D)) as row end.
   unfold shift_term,L in row;cbn [rename_term] in row;rewrite A.limit_ren in row;exact row.
 - eapply transitive;[apply under;exact (renaming _ _ Datatypes.S size)|apply ArithmeticAdditionCancellation.extend_right].
Defined.
End ArithmeticFusedIndexedNestedModel.
Print Assumptions ArithmeticFusedIndexedNestedModel.choose.
