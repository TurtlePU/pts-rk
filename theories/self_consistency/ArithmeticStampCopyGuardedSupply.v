(** Produce a bounded rank-and-guard witness from a genuine raw substitution
    and its two guarded source labels. All auxiliary models are constructed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedSubstitutionBudget ArithmeticRankedSubstitutionSupply ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticGuardedContractumStore ArithmeticContractumStampStore ArithmeticStampCopyGuardedAllocation ArithmeticStampCopyGuardedSetup ArithmeticStampCopyGuardedSource ArithmeticStampCopyLexicalWorkspace ArithmeticStampCopyProgram ArithmeticStampCopyResult ArithmeticStampCopySupply ArithmeticRankedSubstitutionResult ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyGuardedSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyGuardedSource.ArithmeticStampCopyGuardedSource.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation Zcost:=ArithmeticRankedSubstitutionBudget.cost.
Local Abbreviation RG:=ArithmeticRankedSubstitutionBudget.graph.
Local Abbreviation CG:=ArithmeticStampCopySupply.copy_graph.
Local Abbreviation joint:=ArithmeticStampCopySupply.joint.
Local Abbreviation price:=ArithmeticGuardedContractumStore.cost.
Local Abbreviation small:=ArithmeticStampCopyGuardedAllocation.small.
Local Abbreviation fam:=ArithmeticRankedSubstitutionSupply.source.
Definition budget_at (s:fs) N:=price (Zcost s (s 22)) (common_at s N) (size_at s N).
Definition budget (s:fs) P:=budget_at s (ArithmeticOffsetSubstitutionSetup.source_bound P).
Definition output (s:fs) B:=ArithmeticGuardedContractumStore.stored B (s 7) (s 6) (s 9) (s 35) (s 26) (s 36) (s 32).
Lemma budget_at_ren s N f:rn f (budget_at s N)=budget_at (ren f s) (rn f N).
Proof. unfold budget_at;change (rn f (price (Zcost s (s 22)) (common_at s N) (size_at s N))) with (price (rn f (Zcost s (s 22))) (rn f (common_at s N)) (rn f (size_at s N)));rewrite ArithmeticRankedSubstitutionBudget.cost_rename,common_at_ren,size_at_ren;reflexivity. Qed.
Lemma budget_ren s P f:rn f (budget s P)=budget (ren f s) (ArithmeticOffsetSubstitutionSetup.rename_parameters f P).
Proof. apply budget_at_ren. Qed.
Lemma output_ren s B f:rename_formula f (output s B)=output (ren f s) (rn f B).
Proof. unfold output;rewrite ArithmeticGuardedContractumStore.stored_ren;reflexivity. Qed.
Definition copy_at (s:fs) C l:=ArithmeticStampCopyProgram.copied C (ArithmeticStampCopySupply.copy_cap s) (s 11) (s 34) (s 30) (s 31) l.
Lemma copy_ren s C l f:rename_formula f (copy_at s C l)=copy_at (ren f s) (rn f C) (rn f l).
Proof. unfold copy_at;rewrite ArithmeticStampCopyProgram.copied_rename,ArithmeticStampCopySupply.cap_rename;reflexivity. Qed.
Definition rank_at (s:fs) Z l h:=ArithmeticContractumStampStore.row (s 7) (s 6) (s 9) (s 35) (s 36) (s 32) (Zcost s (s 22)) Z l h.
Lemma rank_ren s Z l h f:rename_formula f (rank_at s Z l h)=rank_at (ren f s) (rn f Z) (rn f l) (rn f h).
Proof. unfold rank_at;rewrite ArithmeticContractumStampStore.row_ren,ArithmeticRankedSubstitutionBudget.cost_rename;reflexivity. Qed.
Local Ltac move_with v H L:=let e:=fresh in pose proof (v _ H) as e;rewrite L in e;exact e.
Definition marked_in G s o P N R0 B Z C l h (F:fam G s P) (SF:derives G (scoped s N R0)) (A:derives G (origins s o)) (U:derives G (Le (budget_at s N) B))
 (Zb:derives G (small (Zcost s (s 22)) Z)) (M:derives G (rank_at s Z l h))
 (CM:derives G (CG s C)) (CP:derives G (copy_at s C l)):derives G (output s B).
Proof.
 eapply (ArithmeticStampCopyGuardedAllocation.supply G (common_at s N) (size_at s N));intros K f R O E Q H v rb paid co models.
 rewrite output_ren;rewrite common_at_ren in rb,co,models;rewrite size_at_ren in paid,models.
 pose (p:=ren f s);pose (T:=ArithmeticOffsetSubstitutionSetup.rename_parameters f P).
 assert (guard:=ArithmeticStampCopyGuardedSetup.row_in K p (ren f o) T (rn f N) (rn f R0) (rn f C) R O E Q H (rn f l) (ArithmeticRankedSubstitutionSupply.lift G s P K f v F)).
 assert (sf:derives K (scoped p (rn f N) (rn f R0))) by (move_with v SF scoped_ren).
 assert (A':derives K (origins p (ren f o))) by (move_with v A origins_ren).
 assert (CM':derives K (CG p (rn f C))) by (move_with v CM ArithmeticStampCopySupply.graph_rename).
 assert (CP':derives K (copy_at p (rn f C) (rn f l))) by (move_with v CP copy_ren).
 eapply (ArithmeticGuardedContractumStore.pack K (rn f B) (p 7) (p 6) (p 9) (p 35) (p 26) (p 36) (p 32) (Zcost p (p 22)) (rn f Z) (rn f l) (rn f h) (common_at p (rn f N)) R (size_at p (rn f N)) Q H).
 - pose proof (v _ U) as u;cbn [rename_formula] in u;rewrite budget_at_ren in u;exact u.
 - pose proof (v _ Zb) as z;rewrite ArithmeticStampCopyGuardedAllocation.small_ren,ArithmeticRankedSubstitutionBudget.cost_rename in z;exact z.
 - exact rb.
 - exact paid.
 - move_with v M rank_ren.
 - apply and_intro;[exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ co)|apply and_intro;[exact (and_left _ _ _ models)|apply and_intro;[exact (and_right _ _ _ models)|exact (guard sf A' CM' co models CP')]]].
Qed.
Theorem at_joint_in G s o P N R0 B Z C (F:fam G s P) (SF:derives G (scoped s N R0)) (A:derives G (origins s o)) (U:derives G (Le (budget_at s N) B))
 (Zb:derives G (small (Zcost s (s 22)) Z)) (M:derives G (RG s (s 22) Z)) (CM:derives G (CG s C)) (J:derives G (joint s Z C)):derives G (output s B).
Proof.
 eapply ArithmeticStampCopyResult.open_output;[exact J|];intros K f l h v d;rewrite output_ren.
 eapply (marked_in K (ren f s) (ren f o) (ArithmeticOffsetSubstitutionSetup.rename_parameters f P) (rn f N) (rn f R0) (rn f B) (rn f Z) (rn f C) l h).
 - exact (ArithmeticRankedSubstitutionSupply.lift _ _ _ K f v F).
 - move_with v SF scoped_ren.
 - move_with v A origins_ren.
 - pose proof (v _ U) as u;cbn [rename_formula] in u;rewrite budget_at_ren in u;exact u.
 - pose proof (v _ Zb) as z;rewrite ArithmeticStampCopyGuardedAllocation.small_ren,ArithmeticRankedSubstitutionBudget.cost_rename in z;exact z.
 - apply and_intro;[move_with v M ArithmeticRankedSubstitutionBudget.graph_rename|].
   pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ d))) as rk.
   change (derives K (ArithmeticRankedRedexProgram.fact (rn f Z) (rn f (Zcost s (s 22))) (rn f (s 9)) (rn f (s 35)) (rn f (s 36)) l (rn f (s 32)) h)) in rk;rewrite ArithmeticRankedSubstitutionBudget.cost_rename in rk;exact rk.
 - move_with v CM ArithmeticStampCopySupply.graph_rename.
 - pose proof (and_right _ _ _ d) as r;change (derives K (ArithmeticStampCopyProgram.copied (rn f C) (rn f (ArithmeticStampCopySupply.copy_cap s)) (rn f (s 11)) (rn f (s 34)) (rn f (s 30)) (rn f (s 31)) l)) in r;rewrite ArithmeticStampCopySupply.cap_rename in r;exact r.
Qed.
Theorem fresh_in G s o P N R0 B (F:fam G s P) (SF:derives G (scoped s N R0)) (A:derives G (origins s o)) (U:derives G (Le (budget_at s N) B)):derives G (output s B).
Proof.
 eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (Zcost s (s 22)) (s 6) (Succ(s 7)))|].
 match goal with |-derives (?D::?J) _=>pose (v:=ArithmeticSourceModelWitnesses.under_binder G D);pose proof (and_left _ _ _ (here J D)) as zb;pose proof (and_right _ _ _ (here J D)) as zm end.
 pose (p:=ren S s);pose (T:=ArithmeticOffsetSubstitutionSetup.rename_parameters S P).
 unfold shift_formula;rewrite output_ren;unfold shift_term in zm;rewrite ArithmeticRankedSubstitutionBudget.cost_rename in zm.
 match type of zb with derives ?J _=>change (derives J (small (rn S (Zcost s (s 22))) (Var 0))) in zb end;rewrite ArithmeticRankedSubstitutionBudget.cost_rename in zb.
 pose proof (ArithmeticRankedSubstitutionSupply.lift _ _ _ _ S v F) as ff;pose proof (v _ SF) as sf;rewrite scoped_ren in sf;pose proof (v _ A) as aa;rewrite origins_ren in aa;pose proof (v _ U) as uu;cbn [rename_formula] in uu;rewrite budget_at_ren in uu.
 eapply (ArithmeticStampCopySupply.both _ p T (Var 0) _ ff zm);intros K f C w m c j;rewrite output_ren.
 eapply (at_joint_in K (ren f p) (ren f (ren S o)) (ArithmeticOffsetSubstitutionSetup.rename_parameters f T) (rn f (rn S N)) (rn f (rn S R0)) _ (rn f (Var 0)) C);[exact (ArithmeticRankedSubstitutionSupply.lift _ _ _ K f w ff)|move_with w sf scoped_ren|move_with w aa origins_ren| | |exact m|exact c|exact j].
 - pose proof (w _ uu) as u;cbn [rename_formula] in u;rewrite budget_at_ren in u;exact u.
 - pose proof (w _ zb) as z;rewrite ArithmeticStampCopyGuardedAllocation.small_ren,ArithmeticRankedSubstitutionBudget.cost_rename in z;exact z.
Qed.
Theorem fresh G s o P B (F:fam G s P) (A:derives G (origins s o)) (U:derives G (Le (budget s P) B)):derives G (output s B).
Proof. exact (fresh_in G s o P (ArithmeticOffsetSubstitutionSetup.source_bound P) (ArithmeticOffsetSubstitutionSetup.source_table P) B F (ArithmeticStampCopyGuardedSetup.from_family G s P F) A U). Qed.
End ArithmeticStampCopyGuardedSupply.
Print Assumptions ArithmeticStampCopyGuardedSupply.fresh_in.
Print Assumptions ArithmeticStampCopyGuardedSupply.fresh.
