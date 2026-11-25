(** All binder lifts of an argument can use the same rank table. The offset
    checker chooses the shifted raw term and proves its new original scope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticRankedRedexProgram ArithmeticRankStampShiftSupply ArithmeticOffsetShiftProgram ArithmeticOffsetShiftTotality ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticRankedOffsetSyntax ArithmeticRankedOffset.
Module ArithmeticRankedOffsetSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ranked:=ArithmeticRankedRedexProgram.model.
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size.
Local Abbreviation off P:=(ArithmeticOffsetShiftCoherenceSetup.renamed (coherence P)).
Definition slots V S E w W R Z O U Y amount j:=match j with 0=>V|1=>S|2=>E|3=>w|4=>size V W|5=>Z|6=>R|7=>W|8=>O|9=>U|10=>Y|_=>amount end.
Theorem observed G V S E w W R Z O U Y d n t l g h k amount m u
 (SM:derives G (ranked V E w S)) (M:derives G (mark S V d n t l g h))
 (RM:derives G (raw W R (Succ W))) (ZM:derives G (ranked (size V W) R (Succ W) Z))
 (OM:derives G (ArithmeticOffsetShiftProgram.model O Y (Succ O) U (Succ O)))
 (H:derives G (ArithmeticOffsetShiftProgram.fact U (Succ O) k amount t u)) (C:derives G (fact R (Succ W) Scope [m;u])):derives G (mark Z (size V W) d m u l g h).
Proof. eapply (ArithmeticRankedOffset.offset G (slots V S E w W R Z O U Y amount));[repeat split;first [exact SM|exact ZM|exact RM|exact OM|apply reflexive]|exact M|exact H|exact C]. Qed.
Theorem term G P V S E w Z d n t l g h k amount u (F:derives G (conditions P)) (SM:derives G (ranked V E w S)) (M:derives G (mark S V d n t l g h))
 (ZM:derives G (ranked (size V (raw_source_bound P)) (raw_source_table P) (Succ (raw_source_bound P)) Z))
 (A:derives G (Le amount (source_bound P))) (K:derives G (Le k n)) (C:derives G (fact (source_table P) (Succ(source_bound P)) Scope [n;t]))
 (H:derives G (off P k amount t u)):
 derives G (And (fact (raw_source_table P) (Succ(raw_source_bound P)) Scope [Add n amount;u]) (mark Z (size V (raw_source_bound P)) d (Add n amount) u l g h)).
Proof.
 pose proof (ArithmeticOffsetSubstitutionCarrier.offset_scope G P n k amount t u F A K C H) as sc. apply and_intro;[exact sc|].
 eapply observed;[exact SM|exact M|exact (raw_source_model G P F)|exact ZM|exact (ArithmeticOffsetShiftCoherenceSetup.offset_model _ (coherence P) (coherence_conditions _ P F))|exact H|exact sc].
Qed.
Theorem construct G P V S E w Z d n t l g h k amount X
 (F:derives G (conditions P)) (SM:derives G (ranked V E w S)) (M:derives G (mark S V d n t l g h))
 (ZM:derives G (ranked (size V (raw_source_bound P)) (raw_source_table P) (Succ (raw_source_bound P)) Z))
 (A:derives G (Le amount (source_bound P))) (K:derives G (Le k n)) (C:derives G (fact (source_table P) (Succ(source_bound P)) Scope [n;t]))
 (use:forall J f u,ext G J f->derives J (ArithmeticOffsetShiftCoherenceSetup.renamed (coherence (rename_parameters f P)) (rename_term f k) (rename_term f amount) (rename_term f t) u)->
 derives J (fact (rename_term f (raw_source_table P)) (Succ(rename_term f (raw_source_bound P))) Scope [Add (rename_term f n) (rename_term f amount);u])->
 derives J (mark (rename_term f Z) (size (rename_term f V) (rename_term f (raw_source_bound P))) (rename_term f d) (Add (rename_term f n) (rename_term f amount)) u (rename_term f l) (rename_term f g) (rename_term f h))->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (coherence_conditions G P F) as cf.
 eapply ex_elim;[eapply (ArithmeticOffsetShiftTotality.shift_total G (source_bound P) (source_table P) (offset_bound P) _ _ amount n k t);[exact (source_model G P F)|exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ cf)|exact (ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ cf)|exact (offset_capacity _ _ F)|exact A|exact K|exact C]|].
 match goal with |-derives (?Y::?J) _=>pose (f:=Datatypes.S);pose (m:=ArithmeticSourceModelWitnesses.under_binder G Y);pose proof (and_right _ _ _ (and_right _ _ _ (here J Y))) as raw_offset end.
 pose proof (m _ F) as ff;rewrite conditions_rename in ff;pose proof (m _ SM) as sm;rewrite ArithmeticRankedRedexProgram.model_rename in sm;pose proof (m _ M) as smark;rewrite ArithmeticRankedRedexProgram.fact_rename in smark;pose proof (m _ ZM) as zm;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankStampShiftSupply.size_rename in zm;pose proof (m _ C) as cc;rewrite ArithmeticCheckerFacts.fact_rename in cc.
 pose proof (term _ (rename_parameters f P) (shift_term V) (shift_term S) (shift_term E) (shift_term w) (shift_term Z) (shift_term d) (shift_term n) (shift_term t) (shift_term l) (shift_term g) (shift_term h) (shift_term k) (shift_term amount) (Var 0) ff sm smark zm (m _ A) (m _ K) cc raw_offset) as res.
 eapply (use _ f (Var 0) m raw_offset);[eapply and_left;exact res|eapply and_right;exact res].
Qed.
Theorem observer G P V X (use:forall J f Z,ext G J f->derives J (ranked (size (rename_term f V) (rename_term f (raw_source_bound P))) (rename_term f (raw_source_table P)) (Succ (rename_term f (raw_source_bound P))) Z)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (size V (raw_source_bound P)) (raw_source_table P) (Succ(raw_source_bound P)))|].
 eapply (use _ Datatypes.S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|rewrite <-ArithmeticRankStampShiftSupply.size_rename;eapply and_right;apply here].
Qed.
End ArithmeticRankedOffsetSupply.
Print Assumptions ArithmeticRankedOffsetSupply.construct.
Print Assumptions ArithmeticRankedOffsetSupply.observer.
