(** Induct over the original marked occurrence, preserving its actual copied stamp. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOffsetShiftProgram ArithmeticSelectedStampProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionSyntax ArithmeticStampCopyResult ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyMotive.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyResult.ArithmeticStampCopyResult.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation input:=ArithmeticRankedSubstitutionSyntax.input.
Local Abbreviation shifted:=ArithmeticRankedSubstitutionSyntax.shifted.
Local Abbreviation replaced:=ArithmeticRankedSubstitutionSyntax.replaced.
Local Abbreviation scoped:=ArithmeticRankedSubstitutionSyntax.scoped.
Definition req p d n t l g h k j m x u:=Imp (input p d n t l k j m x u) (output p k t l m u g h).
Definition width (p:fs):=Add (p 7) (Add (p 13) (p 15)).
Definition action (p:fs) d n t l g h:=alls 5 (width p) (req (ren (fun i=>5+i) p) (up 5 d) (up 5 n) (up 5 t) (up 5 l) (up 5 g) (up 5 h) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma req_ext p q d n t l g h k j m x u (E:forall i,p i=q i):req p d n t l g h k j m x u=req q d n t l g h k j m x u.
Proof. unfold req;rewrite (ArithmeticRankedSubstitutionSyntax.input_ext _ q _ _ _ _ _ _ _ _ _ E),(output_ext _ q _ _ _ _ _ _ _ E);reflexivity. Qed.
Lemma req_rename p d n t l g h k j m x u f:rename_formula f (req p d n t l g h k j m x u)=req (ren f p) (rename_term f d) (rename_term f n) (rename_term f t) (rename_term f l) (rename_term f g) (rename_term f h) (rename_term f k) (rename_term f j) (rename_term f m) (rename_term f x) (rename_term f u).
Proof. unfold req;cbn [rename_formula];rewrite ArithmeticRankedSubstitutionSyntax.input_rename,output_rename;reflexivity. Qed.
Lemma req_subst p d n t l g h k j m x u f:subst_formula f (req p d n t l g h k j m x u)=req (sub f p) (subst_term f d) (subst_term f n) (subst_term f t) (subst_term f l) (subst_term f g) (subst_term f h) (subst_term f k) (subst_term f j) (subst_term f m) (subst_term f x) (subst_term f u).
Proof. unfold req;cbn [subst_formula];rewrite ArithmeticRankedSubstitutionSyntax.input_subst,output_subst;reflexivity. Qed.
Lemma action_ext p q d n t l g h (E:forall i,p i=q i):action p d n t l g h=action q d n t l g h.
Proof. unfold action,width;rewrite (E 7),(E 13),(E 15);f_equal;apply req_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma action_rename p d n t l g h f:rename_formula f (action p d n t l g h)=action (ren f p) (rename_term f d) (rename_term f n) (rename_term f t) (rename_term f l) (rename_term f g) (rename_term f h).
Proof. unfold action;rewrite all_block_rename,req_rename,!up_rename;f_equal;apply req_ext;intro i;apply up_rename. Qed.
Lemma action_subst p d n t l g h f:subst_formula f (action p d n t l g h)=action (sub f p) (subst_term f d) (subst_term f n) (subst_term f t) (subst_term f l) (subst_term f g) (subst_term f h).
Proof. unfold action;rewrite ArithmeticUniversalBlocks.block_subst,req_subst,!lifted_up;f_equal;apply req_ext;intro i;apply lifted_up. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply alls_bounded;unfold req,input,ArithmeticRankedSubstitutionSyntax.chosen,shifted,replaced,scoped,ArithmeticOffsetShiftProgram.fact,ArithmeticSelectedStampProgram.selected;repeat first [apply bounded_and|apply bounded_imp|apply output_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor])) action_ext action_rename action_subst.
Definition use G p d n t l g h k j m x u (A:derives G (action p d n t l g h)) (H:derives G (input p d n t l k j m x u)):derives G (output p k t l m u g h).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as ss;pose proof (and_left _ _ _ ss) as off;pose proof (and_left _ _ _ (and_right _ _ _ ss)) as rep;pose proof (and_right _ _ _ (and_right _ _ _ ss)) as sc.
 assert (br:forall i,derives G (Le (nth i [k;x;t;u] Zero) (width p))) by (intros i;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 13)) Substitute [k;x;t;u] i rep)|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]).
 assert (bj:derives G (Le j (width p))) by (eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 15)) Shift [Zero;j;p 17;x] 1 off)|eapply transitive;apply ArithmeticDigitBounds.extend_left]).
 assert (bm:derives G (Le m (width p))) by (eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 7)) Scope [m;u] 0 sc)|apply ArithmeticAdditionCancellation.extend_right]).
 pose (s:=fun i=>nth i [u;x;m;j;k] Zero);assert (b:forall i,i<5->derives G (Le (s i) (width p))) by (intros [|[|[|[|[|i]]]]] z;try lia;first [exact (br 3)|exact (br 1)|exact bm|exact bj|exact (br 0)]).
 pose proof (assigned 5 G _ _ s b A) as v;rewrite req_subst,!assign_up,(req_ext _ p _ _ _ _ _ _ _ _ _ _ _ (fun i=>assign_up 5 s (p i))) in v;exact (imp_elim _ _ _ v H).
Defined.
Definition introduce G p d n t l g h (go:forall K f,ext G K f->forall k j m x u,derives K (input (ren f p) (rename_term f d) (rename_term f n) (rename_term f t) (rename_term f l) k j m x u)->derives K (output (ren f p) k (rename_term f t) (rename_term f l) m u (rename_term f g) (rename_term f h))):derives G (action p d n t l g h).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ (fun i=>5+i) _ (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply here]. Unshelve. apply ArithmeticSourceModelWitnesses.under_block. Defined.
End ArithmeticStampCopyMotive.
Print Assumptions ArithmeticStampCopyMotive.use.
