(** Exact projections of a greedy product history into independent pass
    observers. Domain and codomain use their original binder depths. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticClauseAssignments ArithmeticContextInsertionSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticReadbackParallelDigits.
Module ArithmeticGreedyProductProjection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation store:=ArithmeticNormalHistorySyntax.storage.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition endpoint G p q s n A B y a b l L U V (P:derives G (frame p)) (Q:derives G (frame q)) (S0:derives G (frame s)) (H:derives G (hist (p 0) (p 5) n (Pi A B) y l L)) (F:derives G (hist (q 0) (q 5) n A a l U)) (K:derives G (hist (s 0) (s 5) (Succ n) B b l V)):derives G (Eq y (Pi a b)).
Proof.
 eapply (ArithmeticReadbackParallelDigits.aligned G p q s PiNode n l L U V Zero y a b y a b (Pi A B) A B);[exact P|exact Q|exact S0|exact H|exact F|exact K|apply zero|eapply ArithmeticNormalHistorySyntax.initial;exact H|eapply ArithmeticNormalHistorySyntax.initial;exact F|eapply ArithmeticNormalHistorySyntax.initial;exact K|apply eq_reflexivity|].
 unfold ArithmeticReadbackParallelDigits.guard;intros;apply eq_reflexivity.
Defined.
Definition trace V Q n t l:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (store V) (hist (up 2 V) (up 2 Q) (up 2 n) (up 2 t) (Var 1) (up 2 l) (Var 0)).
Lemma trace_rename V Q n t l g:rename_formula g (trace V Q n t l)=trace (rename_term g V) (rename_term g Q) (rename_term g n) (rename_term g t) (rename_term g l).
Proof. unfold trace;rewrite block_rename,ArithmeticNormalHistorySyntax.history_rename,!up_rename;reflexivity. Qed.
Definition open_trace G V Q n t l X (H:derives G (trace V Q n t l)) (use:forall J g y L,ext G J g->derives J (Le y (store (rename_term g V)))->derives J (Le L (store (rename_term g V)))->derives J (hist (rename_term g V) (rename_term g Q) (rename_term g n) (rename_term g t) y (rename_term g l) L)->derives J (rename_formula g X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;eapply (use _ (fun i=>2+i) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply under;apply (ArithmeticClauseAssignments.variable_bound 2 (store V) G 1);lia|apply under;apply (ArithmeticClauseAssignments.variable_bound 2 (store V) G 0);lia|apply here]. Defined.
Module Binder.
Section Constructors.
Variable symbol:StructuralCodes.tag.
Definition fields V Q n A B y l a b U K:=And (Eq y (binary symbol a b)) (And (hist V Q n A a l U) (hist V Q (Succ n) B b l K)).
Definition projected V Q n A B y l:=ArithmeticBoundedQuantifierBlocks.exists_block 4 (store V) (fields (up 4 V) (up 4 Q) (up 4 n) (up 4 A) (up 4 B) (up 4 y) (up 4 l) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma fields_rename V Q n A B y l a b U K f:rename_formula f (fields V Q n A B y l a b U K)=fields (rename_term f V) (rename_term f Q) (rename_term f n) (rename_term f A) (rename_term f B) (rename_term f y) (rename_term f l) (rename_term f a) (rename_term f b) (rename_term f U) (rename_term f K).
Proof. unfold fields;cbn [rename_formula];rewrite binary_rename,!ArithmeticNormalHistorySyntax.history_rename;reflexivity. Qed.
Lemma fields_subst V Q n A B y l a b U K f:subst_formula f (fields V Q n A B y l a b U K)=fields (subst_term f V) (subst_term f Q) (subst_term f n) (subst_term f A) (subst_term f B) (subst_term f y) (subst_term f l) (subst_term f a) (subst_term f b) (subst_term f U) (subst_term f K).
Proof. unfold fields;cbn [subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticNormalHistorySyntax.history_subst;reflexivity. Qed.
Lemma projected_rename V Q n A B y l f:rename_formula f (projected V Q n A B y l)=projected (rename_term f V) (rename_term f Q) (rename_term f n) (rename_term f A) (rename_term f B) (rename_term f y) (rename_term f l).
Proof. unfold projected;rewrite block_rename,fields_rename,!up_rename;reflexivity. Qed.
Definition pack G V Q n A B y l a b U K (ca:derives G (Le a (store V))) (cb:derives G (Le b (store V))) (cu:derives G (Le U (store V))) (ck:derives G (Le K (store V))) (F:derives G (fields V Q n A B y l a b U K)):derives G (projected V Q n A B y l).
Proof. unfold projected;eapply (ArithmeticWitnessAssignments.witnesses G 4 _ _ (fun i=>nth i [K;U;b;a] Zero));[intros [|[|[|[|i]]]] z;try lia;assumption|]. rewrite fields_subst,!assign_up;exact F. Defined.
Definition open_projected G V Q n A B y l X (H:derives G (projected V Q n A B y l))
 (use:forall J f a b U K,ext G J f->derives J (fields (rename_term f V) (rename_term f Q) (rename_term f n) (rename_term f A) (rename_term f B) (rename_term f y) (rename_term f l) a b U K)->derives J (rename_formula f X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;eapply (use _ (fun i=>4+i) (Var 3) (Var 2) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
End Constructors.
End Binder.
Definition fields:=Binder.fields TPi.
Definition projected:=Binder.projected TPi.
Definition fields_rename:=Binder.fields_rename TPi.
Definition fields_subst:=Binder.fields_subst TPi.
Definition projected_rename:=Binder.projected_rename TPi.
Definition pack:=Binder.pack TPi.
Definition open_projected:=Binder.open_projected TPi.
Theorem pair G p q n A B y l L (P:derives G (frame p)) (Q:derives G (frame q)) (H:derives G (hist (p 0) (p 5) n (Pi A B) y l L)) (F:derives G (trace (q 0) (q 5) n A l)) (K:derives G (trace (q 0) (q 5) (Succ n) B l)):derives G (projected (q 0) (q 5) n A B y l).
Proof.
 eapply (open_trace G (q 0) (q 5) n A l);[exact F|]. intros J f a U m ca cu fa;rewrite projected_rename.
 pose proof (m _ K) as kk;rewrite trace_rename in kk;pose proof (m _ P) as pp;rewrite frame_rename in pp;pose proof (m _ Q) as qq;rewrite frame_rename in qq;pose proof (m _ H) as hh;rewrite ArithmeticNormalHistorySyntax.history_rename,binary_rename in hh.
 eapply open_trace;[exact kk|]. intros K0 g b V m1 cb cv kb;rewrite projected_rename.
 pose proof (m1 _ fa) as fa0;rewrite ArithmeticNormalHistorySyntax.history_rename in fa0;pose proof (m1 _ hh) as h0;rewrite ArithmeticNormalHistorySyntax.history_rename,binary_rename in h0.
 pose proof (m1 _ pp) as p0;rewrite frame_rename in p0;pose proof (m1 _ qq) as q0;rewrite frame_rename in q0.
 eapply (pack _ _ _ _ _ _ _ _ (rename_term g a) b (rename_term g U) V);[exact (m1 _ ca)|exact cb|exact (m1 _ cu)|exact cv|]. apply and_intro;[|apply and_intro;[exact fa0|exact kb]].
 eapply (endpoint K0 (ren g (ren f p)) (ren g (ren f q)) (ren g (ren f q)));[exact p0|exact q0|exact q0|exact h0|exact fa0|exact kb].
Qed.
End ArithmeticGreedyProductProjection.
Print Assumptions ArithmeticGreedyProductProjection.pair.
