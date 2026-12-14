(** Allocate the intermediate graphs of a copied contraction in EA and
    deliver its single result stamp in the observers fixed for the history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticRankedRedexProgram ArithmeticOffsetSubstitutionSetup ArithmeticRankedLabelCeiling ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionBudget ArithmeticRankedSubstitutionSupply ArithmeticStampCopyGuardedSource ArithmeticStampCopyGuardedSetup ArithmeticStampCopyGuardedSupply ArithmeticStampCopySupply ArithmeticStampCopyProgram ArithmeticStampCopyResult ArithmeticStampCopyLexicalWorkspace ArithmeticUniformStampObservers ArithmeticUniformStampSupply ArithmeticUniformContractumRows ArithmeticGuardedContractumCeiling ArithmeticGuardedContractumAmbient ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformContractumSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticStampCopyGuardedSource.ArithmeticStampCopyGuardedSource ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation fixed:=ArithmeticUniformContractumRows.fixed.
Local Abbreviation window:=ArithmeticUniformContractumRows.window.
Local Abbreviation limits:=ArithmeticGuardedContractumCeiling.limits.
Local Abbreviation cost:=ArithmeticGuardedContractumCeiling.size.
Local Abbreviation fam:=ArithmeticRankedSubstitutionSupply.source.
Local Abbreviation sourceB:=ArithmeticOffsetSubstitutionSetup.source_bound.
Local Abbreviation sourceR:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation rank:=ArithmeticStampCopyGuardedSupply.rank_at.
Local Abbreviation copy:=ArithmeticGuardedContractumAmbient.copy.
Local Abbreviation graph:=ArithmeticStampCopySupply.copy_graph.
Local Abbreviation rg:=ArithmeticRankedSubstitutionBudget.graph.
Local Abbreviation rsize:=ArithmeticRankedSubstitutionBudget.cost.
Local Abbreviation joint:=ArithmeticStampCopySupply.joint.
Local Ltac moved m H L:=let v:=fresh in pose proof (m _ H) as v;rewrite L in v;exact v.
Definition lex G p s o P Z C l h A U D T V (F:fam G s P) (O:derives G (origins s o)) (L:derives G (limits s (p 0) A U D T)) (W:derives G (window p s))
 (Z0:derives G (rank s Z l h)) (CM:derives G (graph s C)) (CP:derives G (copy s C l))
 (MC:derives G (ArithmeticRankedLabelCeiling.model (cost s (sourceB P) (p 0) D) V)):derives G (fixed p s o l h).
Proof.
 eapply (ArithmeticStampCopyLexicalWorkspace.allocate G (common s P) (size s P));intros K f R E B Q H m co pair.
 rewrite common_ren in co,pair;rewrite size_ren in pair;rewrite ArithmeticUniformContractumRows.fixed_ren.
 pose proof (ArithmeticRankedSubstitutionSupply.lift G s P K f m F) as ff.
 eapply (ArithmeticUniformContractumRows.collect K (ren f p) (ren f s) (ren f o) (rp f P) (sourceB (rp f P)) (sourceR (rp f P)) (rn f Z) (rn f C) R E B Q H (rn f l) (rn f h) (rn f A) (rn f U) (rn f D) (rn f T) (rn f V)).
 - exact ff.
 - apply ArithmeticStampCopyGuardedSetup.from_family;exact ff.
 - moved m O origins_ren.
 - moved m CM ArithmeticStampCopySupply.graph_rename.
 - exact co.
 - exact pair.
 - moved m CP ArithmeticGuardedContractumAmbient.copy_ren.
 - moved m L ArithmeticGuardedContractumCeiling.limits_ren.
 - pose proof (m _ MC) as z;rewrite ArithmeticRankedLabelCeiling.model_rename,ArithmeticGuardedContractumCeiling.size_ren in z;exact z.
 - moved m Z0 ArithmeticStampCopyGuardedSupply.rank_ren.
 - moved m W ArithmeticUniformContractumRows.window_ren.
Qed.
Definition marked G p s o P Z C l h A U D T (F:fam G s P) (O:derives G (origins s o)) (L:derives G (limits s (p 0) A U D T)) (W:derives G (window p s))
 (Z0:derives G (rank s Z l h)) (CM:derives G (graph s C)) (CP:derives G (copy s C l)):derives G (fixed p s o l h).
Proof.
 eapply (ArithmeticUniformStampSupply.ceiling G (cost s (sourceB P) (p 0) D));intros K f V m mc;rewrite ArithmeticGuardedContractumCeiling.size_ren in mc;rewrite ArithmeticUniformContractumRows.fixed_ren.
 eapply (lex K (ren f p) (ren f s) (ren f o) (rp f P) (rn f Z) (rn f C) (rn f l) (rn f h) (rn f A) (rn f U) (rn f D) (rn f T) V).
 - exact (ArithmeticRankedSubstitutionSupply.lift G s P K f m F).
 - moved m O origins_ren.
 - moved m L ArithmeticGuardedContractumCeiling.limits_ren.
 - moved m W ArithmeticUniformContractumRows.window_ren.
 - moved m Z0 ArithmeticStampCopyGuardedSupply.rank_ren.
 - moved m CM ArithmeticStampCopySupply.graph_rename.
 - moved m CP ArithmeticGuardedContractumAmbient.copy_ren.
 - exact mc.
Qed.
Definition certified (s:fs) C l h:=And (graph s C) (And (copy s C l) (ArithmeticRankedSubstitutionResult.bounds (s 9) (s 32) (s 33) h)).
Lemma certified_comp s C l h z f:certified (ren z (ren f s)) C l h=certified (ren (fun i=>z(f i)) s) C l h.
Proof. unfold certified,graph,copy,ArithmeticStampCopySupply.copy_graph,ArithmeticGuardedContractumAmbient.copy;rewrite <-!ArithmeticStampCopySupply.cap_rename;unfold ren;rewrite !rename_term_comp;reflexivity. Qed.
Definition result G (p s o:fs) X:=forall K f C l h,ext G K f->derives K (certified (ren f s) C l h)->derives K (fixed (ren f p) (ren f s) (ren f o) l h)->derives K (rename_formula f X).
Definition lift_result G p s o X K f (m:ext G K f) (go:result G p s o X):result K (ren f p) (ren f s) (ren f o) (rename_formula f X).
Proof.
 intros J z C l h b cc F;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (go J _ C l h (ArithmeticRankedOccurrenceInduction.compose G K J f z m b));[rewrite certified_comp in cc;exact cc|].
 unfold fixed in *;apply and_intro.
 - pose proof (and_left _ _ _ F) as r;unfold ArithmeticUniformStampObservers.row,ArithmeticUniformStampObservers.ceiling_size,ArithmeticUniformStampObservers.guard_size,ArithmeticUniformStampObservers.rank_size,ren in r|-*;cbn beta in r|-*;rewrite !rename_term_comp in r;exact r.
 - pose proof (and_right _ _ _ F) as a.
   replace (ArithmeticGuardedContractumAmbient.all (ren (fun i=>z(f i)) s) (ren (fun i=>z(f i)) o) (ArithmeticUniformStampObservers.guard_size (ren (fun i=>z(f i)) p)) (ren (fun i=>z(f i)) p 9) l) with (ArithmeticGuardedContractumAmbient.all (ren z (ren f s)) (ren z (ren f o)) (ArithmeticUniformStampObservers.guard_size (ren z (ren f p))) (ren z (ren f p) 9) l);[exact a|].
   assert (sizes:ArithmeticUniformStampObservers.guard_size (ren z (ren f p))=ArithmeticUniformStampObservers.guard_size (ren (fun i=>z(f i)) p)) by (unfold ArithmeticUniformStampObservers.guard_size,ArithmeticUniformStampObservers.rank_size,ren;rewrite !rename_term_comp;reflexivity).
   assert (qi:ren z (ren f p) 9=ren (fun i=>z(f i)) p 9) by apply rename_term_comp.
   rewrite sizes,qi;unfold ArithmeticGuardedContractumAmbient.all;f_equal.
   + unfold ren;rewrite !rename_term_comp;reflexivity.
   + apply ArithmeticGuardedContractumAmbient.point_ext;intros i;unfold ren;rewrite !rename_term_comp;reflexivity.
Qed.
Definition open_joint G p s o P Z C A U D T X (F:fam G s P) (O:derives G (origins s o)) (L:derives G (limits s (p 0) A U D T)) (W:derives G (window p s)) (M:derives G (rg s (s 22) Z)) (CM:derives G (graph s C)) (J:derives G (joint s Z C)) (go:result G p s o X):derives G X.
Proof.
 eapply ArithmeticStampCopyResult.open_output;[exact J|];intros K f l h b d;apply (go K f (rn f C) l h b).
 { apply and_intro;[moved b CM ArithmeticStampCopySupply.graph_rename|apply and_intro;[|exact (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ d)))]]. pose proof (and_right _ _ _ d) as r;change (derives K (ArithmeticStampCopyProgram.copied (rn f C) (rn f (ArithmeticStampCopySupply.copy_cap s)) (rn f (s 11)) (rn f (s 34)) (rn f (s 30)) (rn f (s 31)) l)) in r;rewrite ArithmeticStampCopySupply.cap_rename in r;exact r. }
 eapply (marked K (ren f p) (ren f s) (ren f o) (rp f P) (rn f Z) (rn f C) l h (rn f A) (rn f U) (rn f D) (rn f T)).
 - exact (ArithmeticRankedSubstitutionSupply.lift G s P K f b F).
 - moved b O origins_ren.
 - moved b L ArithmeticGuardedContractumCeiling.limits_ren.
 - moved b W ArithmeticUniformContractumRows.window_ren.
 - apply and_intro;[moved b M ArithmeticRankedSubstitutionBudget.graph_rename|]. pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ d))) as rk.
   change (derives K (ArithmeticRankedRedexProgram.fact (rn f Z) (rn f (rsize s (s 22))) (rn f (s 9)) (rn f (s 35)) (rn f (s 36)) l (rn f (s 32)) h)) in rk;rewrite ArithmeticRankedSubstitutionBudget.cost_rename in rk;exact rk.
 - moved b CM ArithmeticStampCopySupply.graph_rename.
 - pose proof (and_right _ _ _ d) as r;change (derives K (ArithmeticStampCopyProgram.copied (rn f C) (rn f (ArithmeticStampCopySupply.copy_cap s)) (rn f (s 11)) (rn f (s 34)) (rn f (s 30)) (rn f (s 31)) l)) in r;rewrite ArithmeticStampCopySupply.cap_rename in r;exact r.
Qed.
Definition with_rank G p s o P Z A U D T X (F:fam G s P) (O:derives G (origins s o)) (L:derives G (limits s (p 0) A U D T)) (W:derives G (window p s)) (M:derives G (rg s (s 22) Z)) (go:result G p s o X):derives G X.
Proof.
 eapply (ArithmeticStampCopySupply.both G s P Z X F M);intros K f C m rk cm j;eapply (open_joint K (ren f p) (ren f s) (ren f o) (rp f P) (rn f Z) C (rn f A) (rn f U) (rn f D) (rn f T));[exact (ArithmeticRankedSubstitutionSupply.lift G s P K f m F)|moved m O origins_ren|moved m L ArithmeticGuardedContractumCeiling.limits_ren|moved m W ArithmeticUniformContractumRows.window_ren|exact rk|exact cm|exact j|exact (lift_result G p s o X K f m go)].
Qed.
Theorem fresh G p s o P A U D T X (F:fam G s P) (O:derives G (origins s o)) (L:derives G (limits s (p 0) A U D T)) (W:derives G (window p s)) (go:result G p s o X):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (rsize s (s 22)) (s 6) (Succ(s 7)))|].
 match goal with |-derives (?D0::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D0);pose proof (and_right _ _ _ (here J D0)) as z end.
 unfold shift_term in z;rewrite ArithmeticRankedSubstitutionBudget.cost_rename in z.
 eapply (with_rank _ (ren S p) (ren S s) (ren S o) (rp S P) (Var 0) (rn S A) (rn S U) (rn S D) (rn S T));[exact (ArithmeticRankedSubstitutionSupply.lift G s P _ S m F)|moved m O origins_ren|moved m L ArithmeticGuardedContractumCeiling.limits_ren|moved m W ArithmeticUniformContractumRows.window_ren|exact z|exact (lift_result G p s o X _ S m go)].
Qed.
End ArithmeticUniformContractumSupply.
Print Assumptions ArithmeticUniformContractumSupply.fresh.
