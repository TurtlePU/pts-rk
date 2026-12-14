(** Realization of both substitution argument operations in fixed finite
    models. No recursively transformed or shifted stamp is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftSupply ArithmeticRankStampBudget ArithmeticRankedOffset ArithmeticRankedOffsetSyntax ArithmeticRankedSubstitutionOffset ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionSyntax ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRankedSubstitutionModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size.
Definition coupled (p:fs) P i:=match i with 15=>ArithmeticOffsetSubstitutionSetup.offset_bound P|16=>ArithmeticOffsetSubstitutionSetup.offset_table P|_=>p i end.
Definition oslots (V S E w W R N Z O U Y amount:term) i:=match i with 0=>V|1=>S|2=>E|3=>w|4=>N|5=>Z|6=>R|7=>W|8=>O|9=>U|10=>Y|_=>amount end.
Theorem offset G V S E w W R N Z O U Y d n t l g h k amount m u (SM:derives G (model V E w S)) (M:derives G (fact S V d n t l g h))
 (RM:derives G (raw W R (Succ W))) (ZM:derives G (model N R (Succ W) Z)) (Budget:derives G (Le (size V W) N))
 (OM:derives G (ArithmeticOffsetShiftProgram.model O Y (Succ O) U (Succ O)))
 (H:derives G (ArithmeticOffsetShiftProgram.fact U (Succ O) k amount t u)) (C:derives G (check R (Succ W) Scope [m;u])):derives G (fact Z N d m u l g h).
Proof. eapply (ArithmeticRankedOffset.offset G (oslots V S E w W R N Z O U Y amount));[repeat split;first [exact SM|exact ZM|exact RM|exact OM|exact Budget]|exact M|exact H|exact C]. Qed.
Record fixed G (p:fs):=Fixed {
 new_model:derives G (model_at (dst p));syntax_model:derives G (raw (p 7) (p 6) (Succ (p 7)));
 sub_model:derives G (raw (p 13) (p 14) (Succ(p 13)));
 sel_model:derives G (ArithmeticSelectedStampProgram.model (p 18) (p 21) (Succ(p 20)) (p 19));
 sel_original:derives G (raw (p 20) (p 21) (Succ(p 20)));
 input_sizes:derives G (sizes p);stamp_capacity:derives G (Le (ArithmeticRankStampBudget.carrier (p 8) (p 7)) (p 4));
 lambda_cap:derives G (allowed p)}.
Arguments new_model {G p} _.
Arguments syntax_model {G p} _.
Arguments sub_model {G p} _.
Theorem realize G p P V S E w n (F:fixed G p) (C:derives G (ArithmeticOffsetSubstitutionSetup.conditions P))
 (B:derives G (Le (p 0) (ArithmeticOffsetSubstitutionSetup.source_bound P))) (SC:derives G (check (ArithmeticOffsetSubstitutionSetup.source_table P) (Succ (ArithmeticOffsetSubstitutionSetup.source_bound P)) Scope [n;p 17]))
 (M:derives G (model V E w S)) (A:derives G (fact S V (p 9) n (p 17) (p 11) (p 10) (p 12)))
 (Bound:derives G (Le (size V (p 7)) (p 4))):resources G (coupled p P).
Proof.
 destruct F as [nm sm rm sel orig sz cap safe];constructor;try assumption.
 - intros K f mv j m x sh sc;pose proof (mv _ C) as cc;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename in cc;pose proof (mv _ M) as mm;rewrite model_rename in mm;pose proof (mv _ A) as aa;rewrite fact_rename in aa.
   pose proof (mv _ nm) as nn;unfold model_at in nn;rewrite model_rename in nn;pose proof (mv _ sm) as oo;rewrite ArithmeticCheckerFacts.model_rename in oo;pose proof (mv _ Bound) as bb;cbn [rename_formula] in bb;rewrite ArithmeticRankStampShiftSupply.size_rename in bb.
   pose proof (ArithmeticOffsetShiftCoherenceSetup.offset_model K _ (ArithmeticOffsetSubstitutionSetup.coherence_conditions K _ cc)) as om.
   eapply offset;[exact mm|exact aa|exact oo|exact nn|exact bb|exact om|exact sh|exact sc].
 - intros K f mv j x y depth image edge;pose proof (mv _ C) as cc;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename in cc;pose proof (mv _ rm) as rr;rewrite ArithmeticCheckerFacts.model_rename in rr;pose proof (mv _ SC) as sc;rewrite ArithmeticCheckerFacts.fact_rename in sc.
   eapply (ArithmeticRankedSubstitutionOffset.step K (ArithmeticOffsetSubstitutionSetup.rename_parameters f P));[exact cc|exact rr|eapply transitive;[exact depth|exact (mv _ B)]|exact sc|exact image|exact edge].
Qed.
End ArithmeticRankedSubstitutionModels.
Print Assumptions ArithmeticRankedSubstitutionModels.realize.
