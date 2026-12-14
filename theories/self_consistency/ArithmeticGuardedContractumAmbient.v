(** All free indices can be tested on one copied output label. No
    auxiliary observation is selected separately for an index or a grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticRankedSubstitutionSupply ArithmeticOffsetShiftCoherenceSetup ArithmeticStampCopySupply ArithmeticStampCopyProgram ArithmeticSelectedStampProgram ArithmeticStampCopyGuardedSource ArithmeticStampCopyGuardedSetup ArithmeticStampCopyLexicalWorkspace ArithmeticStampCopyAmbient ArithmeticStampCopyLexicalStorage ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticGuardedContractumAmbient.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyGuardedSource.ArithmeticStampCopyGuardedSource ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation fam:=ArithmeticRankedSubstitutionSupply.source.
Local Abbreviation cd:=ArithmeticOffsetShiftCoherenceSetup.conditions.
Local Abbreviation cfg:=ArithmeticStampCopyLexicalWorkspace.config.
Local Abbreviation pair:=ArithmeticStampCopyLexicalWorkspace.pair.
Local Abbreviation graph:=ArithmeticStampCopySupply.copy_graph.
Definition premise (s o:fs) i g:=And (Le (s 34) i) (And (Le i (s 26)) (And (Le g (s 0)) (And
 (sel (o 6) (o 5) (s 26) i (s 17) (s 11) g) (sel (o 1) (o 0) (s 29) (Succ i) (s 30) (s 31) g)))).
Definition point (s o:fs) V Q l i g:=Imp (premise s o i g) (sel Q V (s 26) i (s 36) l g).
Definition all (s o:fs) V Q l:=alls 2 (Add (s 26) (s 0)) (point (ren (fun z=>2+z) s) (ren (fun z=>2+z) o) (up 2 V) (up 2 Q) (up 2 l) (Var 1) (Var 0)).
Lemma point_ext s o ss oo V Q l i g (S:forall j,s j=ss j) (O:forall j,o j=oo j):point s o V Q l i g=point ss oo V Q l i g.
Proof. unfold point,premise;repeat rewrite S;repeat rewrite O;reflexivity. Qed.
Lemma point_ren s o V Q l i g f:rename_formula f (point s o V Q l i g)=point (ren f s) (ren f o) (rn f V) (rn f Q) (rn f l) (rn f i) (rn f g).
Proof. unfold point,premise;cbn [rename_formula];rewrite !ArithmeticSelectedStampProgram.selected_rename;reflexivity. Qed.
Lemma point_sub s o V Q l i g f:subst_formula f (point s o V Q l i g)=point (sub f s) (sub f o) (st f V) (st f Q) (st f l) (st f i) (st f g).
Proof. unfold point,premise;cbn [subst_formula];rewrite !ArithmeticSelectedStampProgram.selected_subst;reflexivity. Qed.
Lemma all_ren s o V Q l f:rename_formula f (all s o V Q l)=all (ren f s) (ren f o) (rn f V) (rn f Q) (rn f l).
Proof. unfold all;rewrite all_block_rename,point_ren,!up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma all_sub s o V Q l f:subst_formula f (all s o V Q l)=all (sub f s) (sub f o) (st f V) (st f Q) (st f l).
Proof. unfold all;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply point_ext;intro i;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma all_bounded s o V Q l:bounded (all s o V Q l).
Proof. apply alls_bounded;unfold point,premise;repeat first [apply bounded_and|apply bounded_imp|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition copy s C l:=ArithmeticStampCopyProgram.copied C (ArithmeticStampCopySupply.copy_cap s) (s 11) (s 34) (s 30) (s 31) l.
Lemma copy_ren s C l f:rename_formula f (copy s C l)=copy (ren f s) (rn f C) (rn f l).
Proof. unfold copy;rewrite ArithmeticStampCopyProgram.copied_rename,ArithmeticStampCopySupply.cap_rename;reflexivity. Qed.
Definition select G s o P B S0 C R O E Q H l i g (F:fam G s P) (SF:derives G (scoped s B S0)) (A:derives G (origins s o)) (MC:derives G (graph s C))
 (CO:derives G (cd (cfg (common_at s B) R O E))) (S:derives G (pair (common_at s B) R (size_at s B) Q H))
 (CP:derives G (copy s C l)) (VI:derives G (premise s o i g)):derives G (sel Q (size_at s B) (s 26) i (s 36) l g).
Proof.
 pose (p:=cells_at s o B C R O Q H);pose (T:=ArithmeticStampCopyGuardedSetup.setup_in G s o P B S0 C R O E Q H F SF A MC CO S).
 eapply (ArithmeticStampCopyAmbient.initial G p (s 28) (s 29) (s 30) (s 31) (s 32) (s 33) (s 34) (s 17) (s 36) l i g T
 (ArithmeticRankedSubstitutionSupply.body_stamp _ _ _ F) (ArithmeticStampCopyGuardedSetup.initial G s o P B S0 C R O E Q H l F SF CO CP)).
 all:first [exact (and_left _ _ _ VI)|exact (and_left _ _ _ (and_right _ _ _ VI))|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ VI)))|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ VI))))|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ VI))))].
Qed.
Theorem together G s o P B S0 C R O E Q H l (F:fam G s P) (SF:derives G (scoped s B S0)) (A:derives G (origins s o)) (MC:derives G (graph s C))
 (CO:derives G (cd (cfg (common_at s B) R O E))) (S:derives G (pair (common_at s B) R (size_at s B) Q H)) (CP:derives G (copy s C l)):
 derives G (all s o (size_at s B) Q l).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?D::?J) _=>pose (f:=fun z=>2+z);pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (Add (s 26) (s 0)) D) end.
 pose proof (m _ SF) as sf;rewrite scoped_ren in sf;pose proof (m _ A) as aa;rewrite origins_ren in aa;pose proof (m _ MC) as mc;rewrite ArithmeticStampCopySupply.graph_rename in mc.
 pose proof (m _ CO) as co;rewrite ArithmeticStampCopyLexicalWorkspace.cd_ren,common_at_ren in co;pose proof (m _ S) as ss;rewrite ArithmeticStampCopyLexicalWorkspace.pair_ren,common_at_ren,size_at_ren in ss;pose proof (m _ CP) as cp;rewrite copy_ren in cp.
 unfold up;rewrite size_at_ren;eapply (select _ (ren f s) (ren f o) _ _ _ _ _ _ _ _ _ (rn f l) (Var 1) (Var 0) (ArithmeticRankedSubstitutionSupply.lift G s P _ f m F) sf aa mc co ss cp);apply here.
Qed.
End ArithmeticGuardedContractumAmbient.
Print Assumptions ArithmeticGuardedContractumAmbient.together.
