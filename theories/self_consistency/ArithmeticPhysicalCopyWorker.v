(** Reopen the concrete source of a contraction with the actual decoration
    copy graph. All resources for inspecting a retained subterm are supplied
    by the same finite allocation as the ordinary substitution proof. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCapWidening
 ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionModels ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionBudget ArithmeticRankedSubstitutionSupply
 ArithmeticStampCopyStorage ArithmeticStampCopySupply ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftBridge ArithmeticRankStampShiftSupply
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticPhysicalCopyWorker.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionBudget.ArithmeticRankedSubstitutionBudget ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation fam:=ArithmeticRankedSubstitutionSupply.source.
Local Abbreviation wide:=ArithmeticRankedSubstitutionSupply.wide.
Local Abbreviation copy_graph:=ArithmeticStampCopySupply.copy_graph.
Local Abbreviation tbl:=ArithmeticStampCopySupply.extended.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation cap:=ArithmeticRankedCapWidening.cap.
Local Abbreviation input:=ArithmeticRankedSubstitutionSyntax.input.
Definition work p P Z C:=ArithmeticRankedSubstitutionModels.coupled (tbl p Z C) P.
Record actual G (p:fs) P Z C:=Actual {
 resources:ArithmeticRankedSubstitutionFrame.resources G (work p P Z C);
 tables:ArithmeticStampCopyStorage.tables G (work p P Z C);
 body_model:derives G (model_at (work p P Z C));
 body_row:derives G (entry (work p P Z C)(p 28)(p 29)(p 30)(p 31)(p 32)(p 33));
 request:derives G (input (work p P Z C)(p 28)(p 29)(p 30)(p 31)(p 34) Zero (p 35)(p 17)(p 36))}.
Definition at_tables G p P Z C T (F:fam G p P)(ZM:derives G (graph p (p 22) Z))(CM:derives G (copy_graph p C))(TM:derives G (wide p T)):actual G p P Z C.
Proof.
 destruct F as [c b sc orig0 arg acap flag sm ss sb sel sel0 hsel rm op qm dest];pose (q:=tbl p Z C).
 assert (fixed:ArithmeticRankedSubstitutionModels.fixed G q).
 { constructor;[exact ZM|exact qm|exact rm|exact sel|exact sel0|apply numbers|apply ArithmeticAdditionCancellation.extend_right|].
   apply and_intro;[exact (flag_cases G (ArithmeticRankedSubstitutionSupply.arg p) _ _ _ _ _ _ orig0 arg)|exact flag]. }
 pose proof (ArithmeticRankedCapWidening.widen G (p 22)(p 23)(p 24)(p 25)(cap (p 22)(p 9)) T (p 27)(p 9)(p 26)(p 17)(p 11)(p 10)(p 12) orig0 TM arg acap (reflexive G _)) as widearg.
 constructor.
 - eapply (ArithmeticRankedSubstitutionModels.realize G q P (cap (p 22)(p 9)) T (p 24)(p 25)(p 26));[exact fixed|exact c|exact b|exact sc|exact TM|exact widearg|apply ArithmeticDigitBounds.extend_left].
 - constructor;[exact CM|apply reflexive].
 - exact sm.
 - exact ss.
 - apply and_intro;[exact sb|apply and_intro;[apply zero|apply and_intro;[exact hsel|apply and_intro;[|apply and_intro;[exact op|exact dest]]]]].
   exact (ArithmeticOffsetShiftBridge.zero_fact G (ArithmeticOffsetSubstitutionSetup.coherence P) _ _ (p 26) Zero (p 17)
    (ArithmeticOffsetSubstitutionSetup.coherence_conditions G P c)(ArithmeticOffsetSubstitutionSetup.source_model G P c)(ArithmeticOffsetSubstitutionSetup.offset_capacity G P c)(zero G _ ) sc).
Qed.
Theorem supply G p P C X (F:fam G p P)(CM:derives G (copy_graph p C))
 (go:forall J f Z,ext G J f->actual J (ren f p)(rp f P) Z (rn f C)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (exists_model G (cost p (p 22))(p 6)(Succ(p 7)))|].
 match goal with |-derives (?H::?D) _=>pose (J:=H::D);pose (mv:=ArithmeticSourceModelWitnesses.under_binder G H);pose proof (and_right J _ _ (here D H)) as zm end.
 pose (q:=ren S p);eapply ex_elim;[exact (exists_model J (cap (q 22)(q 9))(q 24)(q 25))|].
 match goal with |-derives (?H::?D) _=>pose (K:=H::D);pose (m:=ArithmeticSourceModelWitnesses.under_binder J H);pose proof (and_right K _ _ (here D H)) as tm end.
 pose (f:=fun i=>S(S i));pose (w:=ArithmeticSourceStageSelection.compose G J K S S mv m).
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (go K f (shift_term (Var 0)) w).
 eapply (at_tables K (ren f p)(rp f P)(shift_term(Var 0))(rn f C)(Var 0)).
 - exact (ArithmeticRankedSubstitutionSupply.lift G p P K f w F).
 - unfold shift_term in zm;rewrite cost_rename in zm.
   change (derives J (graph q (q 22)(Var 0))) in zm;pose proof (m _ zm) as gm;rewrite graph_rename in gm.
   unfold graph,cost,scalar,q,ren in gm;repeat rewrite rename_term_comp in gm;exact gm.
 - pose proof (w _ CM) as cm;rewrite ArithmeticStampCopySupply.graph_rename in cm;exact cm.
 - unfold shift_term in tm;rewrite ArithmeticRankedCapWidening.cap_rename in tm;unfold q,ren in tm;repeat rewrite rename_term_comp in tm;exact tm.
Qed.
End ArithmeticPhysicalCopyWorker.
Print Assumptions ArithmeticPhysicalCopyWorker.supply.
