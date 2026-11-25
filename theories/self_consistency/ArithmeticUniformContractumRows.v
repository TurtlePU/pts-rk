(** A single fixed-observer contractum row carries every jointly inherited
    outer declaration, together with the hereditary bound and binder guards. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticRankedRedexProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticRankedSubstitutionBudget ArithmeticRankedSubstitutionSupply ArithmeticStampCopyGuardedSource ArithmeticStampCopyGuardedSetup ArithmeticStampCopyGuardedSupply ArithmeticStampCopySupply ArithmeticStampCopyLexicalWorkspace ArithmeticStampGuardCompaction ArithmeticUniformStampObservers ArithmeticGuardedContractumCeiling ArithmeticGuardedContractumAmbient ArithmeticTypedContractumDeclarations ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticRankedLabelCeiling ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformContractumRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticStampCopyGuardedSource.ArithmeticStampCopyGuardedSource ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation size:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation guards:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation old:=ArithmeticStampGuardCompaction.old.
Local Abbreviation ambient:=ArithmeticGuardedContractumAmbient.all.
Local Abbreviation RG:=ArithmeticStampCopyGuardedSupply.rank_at.
Local Abbreviation fam:=ArithmeticRankedSubstitutionSupply.source.
Local Abbreviation cd:=ArithmeticOffsetShiftCoherenceSetup.conditions.
Local Abbreviation cfg:=ArithmeticStampCopyLexicalWorkspace.config.
Local Abbreviation pair:=ArithmeticStampCopyLexicalWorkspace.pair.
Local Abbreviation graph:=ArithmeticStampCopySupply.copy_graph.
Local Abbreviation cp:=ArithmeticGuardedContractumAmbient.copy.
Local Abbreviation limits:=ArithmeticGuardedContractumCeiling.limits.
Local Abbreviation cost:=ArithmeticGuardedContractumCeiling.size.
Local Abbreviation ceil:=ArithmeticRankedLabelCeiling.model.
Definition window (p s:fs):=And (models p) (And (Le (s 9) (p 2)) (And (Eq (s 35) (s 26)) (And (Le (s 0) (size p)) (ArithmeticCheckerFacts.fact (p 3) (Succ(p 1)) Scope [s 26;s 36])))).
Definition fixed (p s o:fs) l h:=And (row p (s 9) (s 26) (s 36) l (s 32) h) (ambient s o (guards p) (p 9) l).
Lemma window_ren p s f:rename_formula f (window p s)=window (ren f p) (ren f s).
Proof. unfold window;cbn [rename_formula];rewrite ArithmeticUniformStampObservers.models_ren,ArithmeticUniformStampObservers.rank_ren,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fixed_ren p s o l h f:rename_formula f (fixed p s o l h)=fixed (ren f p) (ren f s) (ren f o) (rn f l) (rn f h).
Proof. unfold fixed;cbn [rename_formula];rewrite ArithmeticUniformStampObservers.row_ren,ArithmeticGuardedContractumAmbient.all_ren,ArithmeticUniformStampObservers.guard_ren;reflexivity. Qed.
Lemma old_ren A Q W R H f:rename_formula f (old A Q W R H)=old (rn f A) (rn f Q) (rn f W) (rn f R) (rn f H).
Proof. unfold old;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticSelectedStampProgram.model_rename,ArithmeticGuardedStampProgram.model_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=fresh in pose proof (and_right _ _ _ H) as a;get a].
Theorem collect_outer G p s o B Q W R H l h (T:derives G (window p s)) (RK:derives G (row p (s 9) (s 26) (s 36) l (s 32) h))
 (M:derives G (old B Q W R H)) (L:derives G (ambient s o B Q l)):derives G (fixed p s o l h).
Proof.
 apply and_intro;[exact RK|];apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?D::?J) _=>pose (f:=fun z=>2+z);pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (Add (s 26) (s 0)) D);pose proof (here J D) as in0 end.
 pose proof (m _ T) as t;rewrite window_ren in t;pose proof (m _ RK) as r;rewrite ArithmeticUniformStampObservers.row_ren in r.
 pose proof (m _ M) as q;rewrite old_ren in q;pose proof (m _ L) as b;rewrite ArithmeticGuardedContractumAmbient.all_ren in b.
 unfold ArithmeticClauseFormula.up;rewrite ArithmeticUniformStampObservers.guard_ren.
 eapply (ArithmeticUniformStampObservers.select _ (ren f p) (rn f B) (rn f Q) (rn f W) (rn f R) (rn f H) _ _ _ _ _ _ (Var 1) (Var 0)).
 - get t.
 - exact r.
 - exact q.
 - eapply ArithmeticTypedContractumDeclarations.choose;[exact b|exact in0].
 - get t.
 - get in0.
 - eapply transitive;[eapply and_left;do 2 eapply and_right;exact in0|get t].
Qed.
Theorem collect G p s o P N S0 Z C R O E Q H l h A U D T V
 (F:fam G s P) (SF:derives G (scoped s N S0)) (OG:derives G (origins s o)) (MC:derives G (graph s C))
 (CO:derives G (cd (cfg (common_at s N) R O E))) (S:derives G (pair (common_at s N) R (size_at s N) Q H))
 (CP:derives G (cp s C l)) (L:derives G (limits s (p 0) A U D T)) (MCe:derives G (ceil (cost s N (p 0) D) V))
 (K:derives G (RG s Z l h)) (W:derives G (window p s)):derives G (fixed p s o l h).
Proof.
 pose proof (ArithmeticGuardedContractumCeiling.inherit G s o P N S0 C R O E Q H l (p 0) A U D T V F SF OG MC CO S CP L MCe) as ceiling.
 pose proof (ArithmeticStampCopyGuardedSetup.row_in G s o P N S0 C R O E Q H l F SF OG MC CO S CP) as guarded.
 pose proof (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ CO) as raw.
 assert (src:derives G (origin (size_at s N) Q (common_at s N) R H (s 26) (s 36) l)) by (apply and_intro;[exact raw|apply and_intro;[eapply and_left;exact S|apply and_intro;[eapply and_right;exact S|exact guarded]]]).
 eapply (collect_outer G p s o (size_at s N) Q (common_at s N) R H l h).
 - exact W.
 - eapply ArithmeticUniformStampObservers.collect;[get W|eapply and_left;exact K| |exact MCe|exact ceiling|exact src|get W|get W].
   eapply ArithmeticFactTransport.transport;[|eapply and_right;exact K];repeat split;first [apply eq_reflexivity|get W|exact tt].
 - apply and_intro;[exact raw|exact S].
 - exact (ArithmeticGuardedContractumAmbient.together G s o P N S0 C R O E Q H l F SF OG MC CO S CP).
Qed.
End ArithmeticUniformContractumRows.
Print Assumptions ArithmeticUniformContractumRows.collect.
