(** Two bounded children of the exact copied decoration, independently of
    the raw-substitution observer used to decode both raw child outputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyProgram ArithmeticStampCopyViews ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax.
Module ArithmeticStampCopyChildWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage.
Local Abbreviation fs:=(nat->term).
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation rebuilt:=ArithmeticRankedSubstitutionNodeData.rebuilt.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Lemma rebuilt_rename b v s l r f:rn f (rebuilt b v s l r)=rebuilt b v (ren f s) (rn f l) (rn f r).
Proof. destruct b,v;unfold rebuilt,binder_stamp,app_stamp;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma rebuilt_subst b v s l r f:st f (rebuilt b v s l r)=rebuilt b v (sub f s) (st f l) (st f r).
Proof. destruct b,v;unfold rebuilt,binder_stamp,app_stamp;rewrite !ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Definition left p (s:fs) k l:=copied p k (s 2) (s 4) l.
Definition right p b v (s:fs) k r:=copied p (next (node(shape b v)) k) (s 3) (s 5) r.
Definition point p b v s k a l r:=And (Eq a (rebuilt b v s l r)) (And (left p s k l) (right p b v s k r)).
Definition result p b v s k a:=exists_block 2 (p 20) (point (ren (fun i=>2+i) p) b v (ren (fun i=>2+i) s) (up 2 k) (up 2 a) (Var 1) (Var 0)).
Lemma point_ext p q b v (s t:fs) k a l r (E:forall i,p i=q i) (F:forall i,s i=t i):point p b v s k a l r=point q b v t k a l r.
Proof. destruct b,v;unfold point,left,right,rebuilt,copied,grade;repeat rewrite E;repeat rewrite F;reflexivity. Qed.
Lemma point_rename p b v s k a l r f:rename_formula f (point p b v s k a l r)=point (ren f p) b v (ren f s) (rn f k) (rn f a) (rn f l) (rn f r).
Proof. unfold point,left,right,copied;cbn [rename_formula];rewrite rebuilt_rename,!ArithmeticStampCopyProgram.copied_rename,next_rename;reflexivity. Qed.
Lemma point_subst p b v s k a l r f:subst_formula f (point p b v s k a l r)=point (sub f p) b v (sub f s) (st f k) (st f a) (st f l) (st f r).
Proof. unfold point,left,right,copied;cbn [subst_formula];rewrite rebuilt_subst,!ArithmeticStampCopyProgram.copied_subst;destruct b,v;reflexivity. Qed.
Lemma result_rename p b v s k a f:rename_formula f (result p b v s k a)=result (ren f p) b v (ren f s) (rn f k) (rn f a).
Proof. unfold result;rewrite block_rename,point_rename,!up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Definition pack G p b v s k a l r (H:derives G (point p b v s k a l r)):derives G (result p b v s k a).
Proof.
 pose (slots:=fun i=>nth i [r;l] Zero);pose proof (and_left _ _ _ (and_right _ _ _ H)) as ll;pose proof (and_right _ _ _ (and_right _ _ _ H)) as rr.
 eapply (ArithmeticWitnessAssignments.witnesses G 2 (p 20) _ slots);[intros [|[|i]] e;try lia;first [exact (ArithmeticStampCopyLexicalSyntax.copy_bound _ _ _ _ _ _ rr 4)|exact (ArithmeticStampCopyLexicalSyntax.copy_bound _ _ _ _ _ _ ll 4)]|].
 rewrite point_subst,!assign_up,(point_ext _ p _ _ _ s _ _ _ _ (fun i=>assign_up 2 slots (p i)) (fun i=>assign_up 2 slots (s i)));exact H.
Defined.
Theorem observe G p b v s k a (T:tables G p) (O:derives G (copied p k (source (shape b v) s) (stamp (shape b v) s) a)):derives G (result p b v s k a).
Proof.
 destruct b.
 - eapply (ArithmeticStampCopyViews.binder G (p 20) (p 21) (p 34) (p 35) (p 18) k (s 2) (s 3) (s 4) (s 5) (grade (Binder v) s) (s 10) v a);[exact (copy_model T)|destruct v;exact O|].
   intros K f l r mv E L R;rewrite result_rename;apply (pack K _ _ _ _ _ _ l r);unfold point;apply and_intro;[destruct v;exact E|apply and_intro;[exact L|destruct v;exact R]].
 - eapply (ArithmeticStampCopyViews.application G (p 20) (p 21) (p 34) (p 35) (p 18) k (s 2) (s 3) (s 4) (s 5) (s 10) a);[exact (copy_model T)|destruct v;exact O|].
   intros K f l r mv E L R;rewrite result_rename;apply (pack K _ _ _ _ _ _ l r);unfold point;apply and_intro;[exact E|apply and_intro;[exact L|exact R]].
Qed.
End ArithmeticStampCopyChildWitnesses.
Print Assumptions ArithmeticStampCopyChildWitnesses.observe.
