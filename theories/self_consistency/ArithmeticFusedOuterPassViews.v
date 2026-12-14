(** Open a raw replacement node and the two greedy operand observations at
    their actual arithmetic witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticRawReplacementProgram ArithmeticRawReplacementNodeView
 ArithmeticBinaryConstructors ArithmeticFusedOuterPassSyntax ArithmeticParallelPassViewSyntax ArithmeticParallelPassObservation
 ArithmeticParallelPassNodeAgreement ArithmeticParallelPassNodeView ArithmeticFusedZeroFrameWitnesses ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.
Module ArithmeticFusedOuterPassViews.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedOuterPassSyntax.ArithmeticFusedOuterPassSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition raw_model S:=ArithmeticRawReplacementProgram.model (worker_bound (checker S)) (syntax_table (checker S)) (Succ (syntax_bound (checker S)))
 (raw_table S) (Succ (worker_bound (checker S))).
Definition ready S:=And (conditions (checker S)) (And (raw_model S) (ArithmeticParallelPassObservation.frame (pass S))).
Lemma ready_ren S f:rename_formula f (ready S)=ready (ren f S).
Proof. unfold ready,raw_model;cbn [rename_formula];rewrite conditions_rename,ArithmeticRawReplacementProgram.model_rename,ArithmeticParallelPassObservation.frame_rename;reflexivity. Qed.
Definition raw_point q S n E a b x l r d:=ArithmeticRawReplacementNodeView.point q (raw_table S) (Succ (worker_bound (checker S))) n E a b x l r d.
Definition raw G S q n E a b x X (m:derives G (raw_model S)) (r:derives G (ArithmeticFusedOuterPassSyntax.raw S n E (binary (tag q) a b) x))
 (use:forall J f,mv G J f->forall l v d,derives J (raw_point q (ren f S) (rn f n) (rn f E) (rn f a) (rn f b) (rn f x) l v d)->
 derives J (rename_formula f X)):derives G X.
Proof.
 pose (v:=ArithmeticRawReplacementNodeView.node_view G q _ _ _ _ n E a b x m r).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact v]. unfold ArithmeticQuantifierBlocks.raise.
 eapply (use _ (fun i=>3+i) (ArithmeticFusedZeroFrameWitnesses.raised 3 (worker_bound (checker S)) G _) (Var 2) (Var 1) (Var 0));apply here.
Defined.
Definition greedy G S q n x a b z X (mp:derives G (ArithmeticParallelPassObservation.frame (pass S)))
 (e:derives G (Eq x (binary (tag q) a b))) (o:derives G (obs S n x z))
 (use:forall J f,mv G J f->forall l r,derives J (ArithmeticParallelPassViewSyntax.details (pass (ren f S)) q (rn f n) (rn f a) (rn f b) (rn f z) l r)->
 derives J (rename_formula f X)):derives G X.
Proof.
 pose (node:=ArithmeticParallelPassNodeAgreement.input G (pass S) n x _ z e o).
 eapply ArithmeticParallelPassNodeAgreement.open_view;[exact (ArithmeticParallelPassNodeView.node G (pass S) q n a b z mp node)|].
 intros J f move l r d;eapply (use J f move l r).
 destruct q;exact d.
Defined.
End ArithmeticFusedOuterPassViews.
Print Assumptions ArithmeticFusedOuterPassViews.raw.
