(** Bounded induction over the remaining rows of one supplied product
    history. Two quantified children suffice for every intermediate digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticClauseAssignments ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticCallSyntax ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticGreedyProductProjection ArithmeticGreedyProjectionObserver ArithmeticWorkerBodyParallelProgram ArithmeticSourceModelWitnesses.
Module ArithmeticGreedyProductSliceSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGreedyProductProjection.ArithmeticGreedyProductProjection.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation cap p:=(ArithmeticGreedyProjectionObserver.capacity p (p 8)).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition dig (p:nat->term) i u:=digitF (p 11) (Succ (p 0)) i u.
Module Binder.
Section Constructors.
Variable symbol:StructuralCodes.tag.
Definition output (p:nat->term) i a b:=(ArithmeticGreedyProductProjection.Binder.projected symbol) (cap p) (p 9) (p 10) a b (p 13) i.
Definition point (p:nat->term) i a b:=Imp (Le i (p 12)) (Imp (dig p i (binary symbol a b)) (output p i a b)).
Definition row p i:=alls 2 (cap p) (point (ren (fun j=>2+j) p) (up 2 i) (Var 1) (Var 0)).
Definition pred p:=row (ren S p) (Var 0).
Lemma projected_subst V Q n A B y l f:subst_formula f ((ArithmeticGreedyProductProjection.Binder.projected symbol) V Q n A B y l)=(ArithmeticGreedyProductProjection.Binder.projected symbol) (subst_term f V) (subst_term f Q) (subst_term f n) (subst_term f A) (subst_term f B) (subst_term f y) (subst_term f l).
Proof. unfold ArithmeticGreedyProductProjection.Binder.projected;rewrite ArithmeticGroundHornSyntax.block_subst,(ArithmeticGreedyProductProjection.Binder.fields_subst symbol),!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma projected_bounded V Q n A B y l:bounded ((ArithmeticGreedyProductProjection.Binder.projected symbol) V Q n A B y l).
Proof. apply exists_bounded;unfold ArithmeticGreedyProductProjection.Binder.fields;apply bounded_and;[constructor|apply bounded_and;apply ArithmeticNormalHistorySyntax.history_bounded]. Qed.
Lemma cap_subst p f:subst_term f (cap p)=cap (sub f p).
Proof. unfold ArithmeticGreedyProjectionObserver.capacity,ArithmeticWorkerBodyParallelProgram.query;cbn [subst_term];rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma output_rename p i a b f:rename_formula f (output p i a b)=output (ren f p) (rename_term f i) (rename_term f a) (rename_term f b).
Proof. unfold output;rewrite (ArithmeticGreedyProductProjection.Binder.projected_rename symbol),ArithmeticGreedyProjectionObserver.capacity_rename;reflexivity. Qed.
Lemma point_rename p i a b f:rename_formula f (point p i a b)=point (ren f p) (rename_term f i) (rename_term f a) (rename_term f b).
Proof. unfold point,dig;cbn [rename_formula];rewrite bounded_digit_rename,binary_rename,output_rename;reflexivity. Qed.
Lemma point_subst p i a b f:subst_formula f (point p i a b)=point (sub f p) (subst_term f i) (subst_term f a) (subst_term f b).
Proof. unfold point,dig,output;cbn [subst_formula];rewrite bounded_digit_subst,ArithmeticContextInsertionSyntax.binary_subst,projected_subst,cap_subst;reflexivity. Qed.
Lemma point_ext p q i a b (E:forall j,p j=q j):point p i a b=point q i a b.
Proof. unfold point,dig,output,ArithmeticGreedyProjectionObserver.capacity,ArithmeticParallelPassViewSyntax.radius;repeat rewrite E;reflexivity. Qed.
Lemma row_ext p q i (E:forall j,p j=q j):row p i=row q i.
Proof. unfold row,ArithmeticGreedyProjectionObserver.capacity,ArithmeticParallelPassViewSyntax.radius;rewrite (E 0),(E 4),(E 8);f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma row_rename p i f:rename_formula f (row p i)=row (ren f p) (rename_term f i).
Proof. unfold row;rewrite all_block_rename,point_rename,up_rename,ArithmeticGreedyProjectionObserver.capacity_rename;f_equal;apply point_ext;intro j;apply up_rename. Qed.
Lemma row_subst p i f:subst_formula f (row p i)=row (sub f p) (subst_term f i).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,ArithmeticGroundHornSyntax.lifted_up,cap_subst;f_equal;apply point_ext;intro j;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma inst_row p i:inst i (pred p)=row p i.
Proof. unfold pred,inst;rewrite row_subst;cbn [subst_term replace_zero];apply row_ext;intro j;apply instantiate_shift_term. Qed.
Lemma next_row p:subst_formula next_subst (pred p)=row (ren S p) (Succ (Var 0)).
Proof. unfold pred;rewrite row_subst;cbn [subst_term next_subst];apply row_ext;intro j;apply next_shift. Qed.
Lemma bounded_row p i:bounded (row p i).
Proof. apply alls_bounded;unfold point,dig;apply bounded_imp;[constructor|apply bounded_imp;[apply digit_bounded|apply projected_bounded]]. Qed.
Definition use G p i a b (H:derives G (row p i)) (ca:derives G (Le a (cap p))) (cb:derives G (Le b (cap p))) (I:derives G (Le i (p 12))) (D:derives G (dig p i (binary symbol a b))):derives G (output p i a b).
Proof.
 pose (s:=fun j=>nth j [b;a] Zero);assert (B:forall j,j<2->derives G (Le (s j) (cap p))) by (intros [|[|j]] e;try lia;assumption).
 pose proof (assigned 2 G (cap p) _ s B H) as J;rewrite point_subst,assign_up in J;rewrite (point_ext _ p _ _ _ (fun j=>assign_up 2 s (p j))) in J;exact (imp_elim _ _ _ (imp_elim _ _ _ J I) D).
Defined.
Definition introduce_row G p i (go:forall K f,ext G K f->forall a b,derives K (Le a (cap (ren f p)))->derives K (Le b (cap (ren f p)))->derives K (Le (rename_term f i) (ren f p 12))->derives K (dig (ren f p) (rename_term f i) (binary symbol a b))->derives K (output (ren f p) (rename_term f i) a b)):derives G (row p i).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro;set (f:=fun j=>2+j).
 match goal with |-derives ?K _=>assert (m:ext G K f) by (intros Z h;do 2 apply under;apply push;exact h) end.
 eapply (go _ f m (Var 1) (Var 0));[| |apply under,here|apply here].
 all:do 2 apply under.
 - change (derives (context 2 (cap p) G) (Le (Var 1) (ArithmeticGreedyProjectionObserver.capacity (ren f p) (rename_term f (p 8)))));rewrite <-ArithmeticGreedyProjectionObserver.capacity_rename;apply (ArithmeticClauseAssignments.variable_bound 2 (cap p) G 1);lia.
 - change (derives (context 2 (cap p) G) (Le (Var 0) (ArithmeticGreedyProjectionObserver.capacity (ren f p) (rename_term f (p 8)))));rewrite <-ArithmeticGreedyProjectionObserver.capacity_rename;apply (ArithmeticClauseAssignments.variable_bound 2 (cap p) G 0);lia.
Defined.
End Constructors.
End Binder.
Definition output:=Binder.output TPi.
Definition point:=Binder.point TPi.
Definition row:=Binder.row TPi.
Definition pred:=Binder.pred TPi.
Definition projected_subst:=Binder.projected_subst TPi.
Definition projected_bounded:=Binder.projected_bounded TPi.
Definition cap_subst:=Binder.cap_subst.
Definition output_rename:=Binder.output_rename TPi.
Definition point_rename:=Binder.point_rename TPi.
Definition point_subst:=Binder.point_subst TPi.
Definition point_ext:=Binder.point_ext TPi.
Definition row_ext:=Binder.row_ext TPi.
Definition row_rename:=Binder.row_rename TPi.
Definition row_subst:=Binder.row_subst TPi.
Definition inst_row:=Binder.inst_row TPi.
Definition next_row:=Binder.next_row TPi.
Definition bounded_row:=Binder.bounded_row TPi.
Definition use:=Binder.use TPi.
Definition introduce_row:=Binder.introduce_row TPi.
End ArithmeticGreedyProductSliceSyntax.
Print Assumptions ArithmeticGreedyProductSliceSyntax.introduce_row.
