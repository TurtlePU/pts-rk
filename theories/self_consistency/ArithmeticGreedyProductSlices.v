(** Build projected histories backward from an actual row. Each step
    prepends two genuine component passes and retains the fixed endpoint. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticWorkerBodyParallelProgram ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticSourceModelWitnesses ArithmeticGreedyProductProjection.
Module ArithmeticGreedyProductSlices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGreedyProductProjection.ArithmeticGreedyProductProjection.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation store:=ArithmeticNormalHistorySyntax.storage.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Module Binder.
Section Constructors.
Variable symbol:StructuralCodes.tag.
Definition zero G V Q n A B z (a:derives G (Le A V)) (b:derives G (Le B V)) (E:derives G (Eq z (binary symbol A B))):derives G ((ArithmeticGreedyProductProjection.Binder.projected symbol) V Q n A B z Zero).
Proof.
 pose proof (ArithmeticNormalHistoryConstructors.singleton G V Q n A a) as f;pose proof (ArithmeticNormalHistoryConstructors.singleton G V Q (Succ n) B b) as g.
 pose proof (ArithmeticNormalHistoryConstructors.table_storage _ _ _ _ _ _ _ _ f) as af;pose proof (ArithmeticNormalHistoryConstructors.table_storage _ _ _ _ _ _ _ _ g) as ag.
 eapply ((ArithmeticGreedyProductProjection.Binder.pack symbol) G V Q n A B z Zero A B A B af ag af ag);apply and_intro;[exact E|apply and_intro;assumption].
Defined.
Definition open_live G V Q n A B z l X (H:derives G ((ArithmeticGreedyProductProjection.Binder.projected symbol) V Q n A B z l)) (use:forall J f u v K L,ext G J f->derives J (Le u (store (rename_term f V)))->derives J (Le v (store (rename_term f V)))->derives J ((ArithmeticGreedyProductProjection.Binder.fields symbol) (rename_term f V) (rename_term f Q) (rename_term f n) (rename_term f A) (rename_term f B) (rename_term f z) (rename_term f l) u v K L)->derives J (rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact H];unfold raise;eapply (use _ (fun i=>4+i) (Var 3) (Var 2) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply under;apply (ArithmeticClauseAssignments.variable_bound 4 (store V) G 3);lia|apply under;apply (ArithmeticClauseAssignments.variable_bound 4 (store V) G 2);lia|apply here]. Defined.
Theorem prepend G V Q n A B a b z i (N:derives G (Le (Succ i) V)) (X:derives G (pass V Q n A a)) (Y:derives G (pass V Q (Succ n) B b)) (H:derives G ((ArithmeticGreedyProductProjection.Binder.projected symbol) V Q n a b z i)):derives G ((ArithmeticGreedyProductProjection.Binder.projected symbol) V Q n A B z (Succ i)).
Proof.
 eapply open_live;[exact H|]. intros J f u v K L m cu cv Z;rewrite (ArithmeticGreedyProductProjection.Binder.projected_rename symbol);pose proof (m _ X) as fx;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in fx;pose proof (m _ Y) as fy;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in fy;pose proof (m _ N) as ni.
 pose proof (ArithmeticNormalHistoryConstructors.extend J _ _ _ _ _ _ _ K (and_left _ _ _ (and_right _ _ _ Z)) ni fx) as c;pose proof (ArithmeticNormalHistoryConstructors.extend J _ _ _ _ _ _ _ L (and_right _ _ _ (and_right _ _ _ Z)) ni fy) as d.
 eapply ((ArithmeticGreedyProductProjection.Binder.pack symbol) J _ _ _ _ _ _ _ u v _ _);[exact cu|exact cv|eapply ArithmeticNormalHistoryConstructors.table_storage;exact c|eapply ArithmeticNormalHistoryConstructors.table_storage;exact d|].
 apply and_intro;[eapply and_left;exact Z|apply and_intro;[exact c|exact d]].
Qed.
End Constructors.
End Binder.
Definition zero:=Binder.zero TPi.
Definition open_live:=Binder.open_live TPi.
Definition prepend:=Binder.prepend TPi.
End ArithmeticGreedyProductSlices.
Print Assumptions ArithmeticGreedyProductSlices.prepend.
