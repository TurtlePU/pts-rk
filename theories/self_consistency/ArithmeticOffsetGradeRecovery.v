(** A lifted term with the original stamp has exactly its original grade
    in any observer, at every cutoff and with any number of added binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftSupply
 ArithmeticRankedSubstitutionModels ArithmeticRankedGradeFunctionality ArithmeticOffsetShiftProgram ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOffsetGradeRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation rank:=ArithmeticRankedRedexProgram.model.
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation subm:=ArithmeticOffsetShiftProgram.model.
Local Abbreviation offset:=ArithmeticOffsetShiftProgram.fact.
Definition table (V Z U m:term)(i:nat):=match i with 0=>V|1=>Z|2=>U|_=>m end.
Theorem offset_grade G p q W R O U Y d n t l g h k amount m u e v z
 (P:derives G (model_at p))(A:derives G (entry p d n t l g h))
 (Q:derives G (model_at q))(B:derives G (entry q e m u l v z))
 (RM:derives G (raw W R (Succ W)))(OM:derives G (subm O Y (Succ O) U (Succ O)))
 (H:derives G (offset U (Succ O) k amount t u))(C:derives G (ArithmeticCheckerFacts.fact R (Succ W) Scope [m;u])):derives G (Eq g v).
Proof.
 eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (size (p 0) W) R (Succ W))|].
 match goal with |-derives (?F::?D) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_binder G F);pose (J:=F::D) end.
 pose proof (mv _ P) as pp;unfold model_at in pp;rewrite ArithmeticRankedRedexProgram.model_rename in pp.
 pose proof (mv _ Q) as qq;unfold model_at in qq;rewrite ArithmeticRankedRedexProgram.model_rename in qq.
 pose proof (mv _ A) as aa;unfold entry in aa;rewrite ArithmeticRankedRedexProgram.fact_rename in aa.
 pose proof (mv _ B) as bb;unfold entry in bb;rewrite ArithmeticRankedRedexProgram.fact_rename in bb.
 pose proof (mv _ RM) as rr;rewrite ArithmeticCheckerFacts.model_rename in rr.
 pose proof (mv _ OM) as oo;rewrite ArithmeticOffsetShiftProgram.model_rename in oo.
 pose proof (mv _ H) as hh;rewrite ArithmeticOffsetShiftProgram.fact_rename in hh.
 pose proof (mv _ C) as cc;rewrite ArithmeticCheckerFacts.fact_rename in cc.
 set (V:=size (shift_term (p 0))(shift_term W)).
 assert (cm:derives J (rank V (shift_term R)(Succ(shift_term W))(Var 0))) by (unfold V,shift_term;rewrite <-ArithmeticRankStampShiftSupply.size_rename;eapply and_right;apply here).
 eapply (ArithmeticRankedGradeFunctionality.unique J (table V (Var 0)(shift_term R)(Succ(shift_term W)))(ren S q) (shift_term d)(shift_term m)(shift_term e)(shift_term m)(shift_term u)(shift_term l)(shift_term g)(shift_term h)(shift_term v)(shift_term z));[exact cm|exact qq| |exact bb].
 eapply (ArithmeticRankedSubstitutionModels.offset J);[exact pp|exact aa|exact rr|exact cm|apply reflexive|exact oo|exact hh|exact cc].
Qed.
End ArithmeticOffsetGradeRecovery.
Print Assumptions ArithmeticOffsetGradeRecovery.offset_grade.
